module inductive

import strategy

import kernel
import universe
import table

pub struct entry
  name : int
  info : decl

pub struct constructor-spec
  data : entry
  arity : int

pub struct recursor-spec
  data : entry
  rules : list<rule>
  k-like : bool

alias binder = (int,expr)

fun ensure(ok : bool, message : string) : exn ()
  if !ok then throw(message)

fun variable(id : int) { Const(id,[]) }
fun variables(bs : list<binder>) { bs.map(fn(b){ variable(b.fst) }) }
fun apps(f : expr, xs : list<expr>) { xs.foldl(f,fn(h,x){App(h,x)}) }

fun rewrite(e : expr, depth : int, on-var : (int,int) -> exn expr, on-name : (int,list<level>,int) -> exn expr) : <div,exn> expr
  fun at(t,d){ rewrite(t,d,on-var,on-name) }
  match e
    Bound(i) -> on-var(i,depth)
    Const(n,us) -> on-name(n,us,depth)
    NatLit(_,_,_) -> e
    Sort(_) -> e
    App(f,x,_,_) -> App(at(f,depth),at(x,depth))
    Pi(a,b,_) -> Pi(at(a,depth),at(b,depth+1))
    Lam(a,b,_) -> Lam(at(a,depth),at(b,depth+1))
    Let(a,x,b) -> Let(at(a,depth),at(x,depth),at(b,depth+1))
    Proj(n,i,r) -> Proj(n,i,at(r,depth))

// Fresh negative names exist only while assembling closed recursor syntax.
fun opened(e : expr, scope : list<int>)
  rewrite(e,0,fn(i,d){
    if i < d then Bound(i) else match scope[i - d]
      Just(id) -> variable(id)
      Nothing -> throw("loose variable in inductive signature")
  },fn(n,us,_){ Const(n,us) })

fun telescope(e : expr, scope : list<int> = [], next : int = -1) : <div,exn> (list<binder>,expr)
  match e
    Pi(a,b,_) ->
      val (rest,end) = telescope(b,Cons(next,scope),next - 1)
      (Cons((next,opened(a,scope)),rest),end)
    _ -> ([],opened(e,scope))

fun bind(bs : list<binder>, body : expr, lambda : bool = False) : <div,exn> expr
  bs.foldr(body,fn((id,dom),b){
    val result = rewrite(b,0,fn(i,_){ Bound(i) },fn(n,us,d){ if n == id then Bound(d) else Const(n,us) })
    if lambda then Lam(dom,result) else Pi(dom,result)
  })

fun equal-expr(^a : expr, ^b : expr) : <div,exn,search> bool
  match (a,b)
    (NatLit(i,z,k),NatLit(j,w,h)) -> i==j && z==w && k==h
    (Sort(u),Sort(v)) -> equivalent(u,v)
    (Bound(i),Bound(j)) -> i==j
    (Const(n,us),Const(m,vs)) -> n==m && us.length==vs.length && us.zip(vs).all(fn((u,v)){ equivalent(u,v) })
    (App(f,x,_,_),App(g,y,_,_)) -> equal-expr(f,g) && equal-expr(x,y)
    (Pi(d,x,_),Pi(e,y,_)) -> equal-expr(d,e) && equal-expr(x,y)
    (Lam(d,x,_),Lam(e,y,_)) -> equal-expr(d,e) && equal-expr(x,y)
    (Let(d,x,b1),Let(e,y,b2)) -> equal-expr(d,e) && equal-expr(x,y) && equal-expr(b1,b2)
    (Proj(n,i,x),Proj(m,j,y)) -> n==m && i==j && equal-expr(x,y)
    _ -> False

fun agrees(^g : globals, params : list<int>, l : expr, r : expr) : <div,exn,search> bool
  with proven { equal-expr(l,r) }
  checked-equivalent(g,params,l,r)

fun occurs(^e : expr, n : int) : bool
  match e
    Const(m,_) -> n == m
    App(f,x,_,_) -> occurs(f,n) || occurs(x,n)
    Lam(a,b,_) -> occurs(a,n) || occurs(b,n)
    Pi(a,b,_) -> occurs(a,n) || occurs(b,n)
    Let(a,x,b) -> occurs(a,n) || occurs(x,n) || occurs(b,n)
    Proj(m,_,r) -> m==n || occurs(r,n)
    _ -> False

fun arguments(e : expr, xs : list<expr> = []) : (expr,list<expr>)
  match e
    App(f,x,_,_) -> arguments(f,Cons(x,xs))
    _ -> (e,xs)

struct shape
  ctor : constructor-spec
  fields : list<binder>
  field-sorts : list<level>
  indices : list<expr>
  self-fields : list<(expr,list<binder>,list<expr>)>

pub fun check-family(g : globals, ind : entry, np : int, ni : int, cs : list<constructor-spec>, recursor : recursor-spec) : <div,exn,search> globals
  val names = cs.map(fn(c){c.data.name})
  val d = ind.info
  val family = Decl(d.params,d.signature,Nothing,Family(np,names,ni))
  val base = declare(g,ind.name,family,Nothing)
  val (bs,end) = telescope(d.signature)
  ensure(bs.length == np+ni,"inductive binder count")
  val u = match end
    Sort(v) -> v
    _ -> telescope-level(g,d)
  val ps = bs.take(np)
  val index-binders = bs.drop(np)
  val us = d.params.map(Param)
  val type-head = Const(ind.name,us)
  val family-app = apps(type-head,variables(bs))
  fun result-indices(e : expr)
    val (h,xs) = arguments(e)
    ensure(equal-expr(h,type-head) && xs.length==np+ni,"invalid inductive occurrence")
    ensure(xs.take(np).zip(variables(ps)).all(fn((a,b)){equal-expr(a,b)}),"nonuniform parameter")
    val is = xs.drop(np)
    ensure(!is.any(fn(x){occurs(x,ind.name)}),"inductive occurrence in index")
    is
  val fresh = 0 - (np+ni+cs.map(fn(c){c.arity}).maximum+2)
  val inner = fresh - cs.length - cs.map(fn(c){c.arity}).maximum - 3
  val shapes = cs.map fn(c)
    val cd = c.data.info
    val _ = declare(base,c.data.name,cd,Nothing)
    val sorts = binder-sorts(base,cd).drop(np)
    val (args,ret) = telescope(cd.signature)
    ensure(args.length == np+c.arity,"constructor field count")
    ensure(args.take(np).zip(ps).all(fn((a,b)){equal-expr(a.snd,b.snd)}),"constructor parameter type")
    val fs = args.drop(np)
    ensure(equivalent(u,Zero) || sorts.all(fn(v){ equivalent(Max(u,v),u) }),"constructor field universe too large")
    val self-fields = fs.filter(fn(f){ occurs(f.snd,ind.name) }).map fn(f)
      val (arguments,ret-type) = telescope(f.snd,[],inner)
      ensure(!arguments.any(fn(b){occurs(b.snd,ind.name)}),"negative inductive occurrence")
      (apps(variable(f.fst),variables(arguments)),arguments,result-indices(ret-type))
    Shape(c,fs,sorts,result-indices(ret),self-fields)
  val structure = ni==0 && cs.length==1 && shapes.all(fn(s){s.self-fields.is-empty})
  val with-ctors = cs.foldl(base,fn(env,c){
    val cd = c.data.info
    val tag = if structure then Structure-ctor(ind.name,c.arity) else Constructor(ind.name)
    env.put(c.data.name,Decl(cd.params,cd.signature,Nothing,tag))
  })
  val zeros = d.params.map(fn(n){(n,Zero)})
  val singleton-elim = match shapes
    [] -> True
    [s] -> s.fields.zip(s.field-sorts).all(fn((f,v)){
      equivalent(v,Zero) || s.indices.any(fn(i){ equal-expr(i,variable(f.fst)) })
    })
    _ -> False
  val large = !equivalent(instantiate(u,zeros),Zero) || singleton-elim
  val nullary = match shapes
    [s] -> s.fields.is-empty
    _ -> False
  val k = equivalent(u,Zero) && nullary
  ensure(k == recursor.k-like,"invalid K rule")
  val rd = recursor.data.info
  val allowed = if large then rd.params.drop(1) else rd.params
  ensure(rd.params.length == d.params.length+(if large then 1 else 0) && allowed.zip(d.params).all(fn((x,y)){x==y}),"elimination universes")
  val target = if large then Param(rd.params.head.unjust) else Zero
  val major = (fresh,family-app)
  val motive = (fresh - 1,bind(index-binders ++ [major],Sort(target)))
  val m = variable(motive.fst)
  val minors = shapes.map-indexed fn(i,s)
    val ctor = apps(Const(s.ctor.data.name,us),variables(ps ++ s.fields))
    val ihs = s.self-fields.map-indexed(fn(j,(x,args,is)){ (fresh - 2 - cs.length - j,bind(args,apps(m,is ++ [x]))) })
    (fresh - 2 - i,bind(s.fields ++ ihs,apps(m,s.indices ++ [ctor])))
  val common = ps ++ [motive] ++ minors
  val expected = bind(common ++ index-binders ++ [major],apps(m,variables(index-binders ++ [major])))
  ensure(agrees(with-ctors,rd.params,expected,rd.signature),"invalid recursor type")
  val rec = Const(recursor.data.name,rd.params.map(Param))
  val derived = shapes.zip(minors).map fn((s,minor))
    val ihs = s.self-fields.map(fn((x,args,is)){ bind(args,apps(rec,variables(common) ++ is ++ [x]),True) })
    val rhs = bind(common ++ s.fields,apps(variable(minor.fst),variables(s.fields) ++ ihs),True)
    Rule(s.ctor.data.name,s.fields.length,rhs)
  val complete = declare(with-ctors,recursor.data.name,Decl(rd.params,expected,Nothing,Eliminator(common.length,ni,derived,k,structure)),Nothing)
  ensure(derived.length == recursor.rules.length && derived.zip(recursor.rules).all(fn((x,y)){
    x.constructor==y.constructor && x.fields==y.fields && (agrees(complete,rd.params,x.rhs,y.rhs))
  }),"invalid recursor computation rule")
  complete

pub fun check-quotient(g : globals, e : entry, kind : string, builtin : list<string> -> <div,exn> int) : <div,exn,search> globals
  val d = e.info
  ensure(d.params.length == (if kind=="lift" then 2 else 1),"quotient universe parameters")
  val u = Param(d.params.head.unjust)
  val a = variable(-1)
  val r = variable(-2)
  val b = variable(-3)
  val f = variable(-4)
  val x = variable(-5)
  val y = variable(-6)
  val q = variable(-7)
  val base = [(-1,Sort(u)),(-2,bind([(-5,a),(-6,a)],Sort(Zero)))]
  val quot-id = builtin(["Quot"])
  val qt = apps(Const(quot-id,[u]),[a,r])
  if kind!="type" then match g.fetch(quot-id).role
    Quotient -> ()
    _ -> throw("invalid Quot prerequisite")
  val (suffix,ty,tag) = match kind
    "type" -> ([],bind(base,Sort(u)),Quotient)
    "ctor" -> (["mk"],bind(base ++ [(-5,a)],qt),Quotient-mk)
    "lift" ->
      val v = Param(d.params[1].unjust)
      val eq = Const(builtin(["Eq"]),[v])
      val respects = bind([(-5,a),(-6,a),(-8,apps(r,[x,y]))],apps(eq,[b,App(f,x),App(f,y)]))
      val ty = bind(base ++ [(-3,Sort(v)),(-4,bind([(-5,a)],b)),(-8,respects),(-7,qt)],b)
      (["lift"],ty,Quotient-elim(builtin(["Quot","mk"]),5))
    "ind" ->
      val ctor = builtin(["Quot","mk"])
      val minor = bind([(-5,a)],App(b,apps(Const(ctor,[u]),[a,r,x])))
      val ty = bind(base ++ [(-3,bind([(-7,qt)],Sort(Zero))),(-4,minor),(-7,qt)],App(b,q))
      (["ind"],ty,Quotient-elim(ctor,4))
    _ -> throw("invalid quotient kind")
  match tag
    Quotient-elim(c,_) -> match g.fetch(c).role
      Quotient-mk -> ()
      _ -> throw("invalid Quot.mk prerequisite")
    _ -> ()
  ensure(e.name==builtin(Cons("Quot",suffix)),"invalid quotient name")
  ensure(checked-equivalent(g,d.params,ty,d.signature) ||
    (kind=="type" && checked-equivalent(g,d.params,bind(base,Sort(Max(Succ(Zero),u))),d.signature)),"invalid quotient type")
  declare(g,e.name,Decl(d.params,d.signature,Nothing,tag),Nothing)

struct specialized
  motive-index : int
  constructor : int
  applied-ctor : expr
  fields : list<binder>

// For a closed nested family, each extra motive ranges over a specialized
// container. Opening the container's actual constructors exposes its recursive
// positions, including any negative use of the parameter inside a field.
pub fun check-nested(g : globals, ind : entry, cs : list<constructor-spec>, recs : list<recursor-spec>) : <div,exn,search> globals
  val d = ind.info
  val root = Const(ind.name,d.params.map(Param))
  val u = match d.signature
    Sort(l) -> l
    _ -> throw("nested family with indices or parameters")
  val zeros = d.params.map(fn(n){ (n,Zero) })
  ensure(!equivalent(instantiate(u,zeros),Zero),"nested family in Prop")
  val base = declare(g,ind.name,Decl(d.params,d.signature,Nothing,Family(0,cs.map(fn(c){c.data.name}),0)),Nothing)
  val with-ctors = cs.foldl(base,fn(env,c){
    val cd = c.data.info
    val _ = declare(base,c.data.name,cd,Nothing)
    val (fs,ret) = telescope(cd.signature)
    ensure(fs.length == c.arity && equal-expr(ret,root),"invalid nested constructor")
    ensure(binder-sorts(base,cd).all(fn(v){equivalent(Max(v,u),u)}),"constructor universe too large")
    env.put(c.data.name,cd)
  })
  val first = recs.head.unjust.data.info
  ensure(first.params.length==d.params.length+1 && first.params.drop(1).zip(d.params).all(fn((x,y)){x==y}),"nested elimination universes")
  val level = Param(first.params.head.unjust)
  val (prefixes,_) = telescope(first.signature)
  val motives = prefixes.take(recs.length)
  ensure(motives.length==recs.length,"missing nested motives")
  val domains = motives.map fn(m)
    match m.snd
      Pi(dom,Sort(v),_) -> { ensure(equivalent(v,level),"nested motive universe"); dom }
      _ -> throw("invalid nested motive")
  ensure(equal-expr(domains.head.unjust,root),"invalid nested root motive")
  val shapes = domains.map-indexed(fn(i,dom){
    ensure(domains.take(i).all(fn(prev){!equal-expr(prev,dom)}),"duplicate nested motive")
    ensure(occurs(dom,ind.name),"unrelated nested motive")
    val sort = inferred-expression(with-ctors,dom,d.params)
    match sort
      Sort(v) -> ensure(!equivalent(instantiate(v,zeros),Zero),"nested elimination from Prop")
      _ -> throw("invalid nested motive domain")
    val (h,actuals) = arguments(dom)
    match h
      Const(n,us) -> match with-ctors.fetch(n).role
        Family(np,ctors,0) | actuals.length==np ->
          ctors.map fn(c)
            val ctor = apps(Const(c,us),actuals)
            val ct = inferred-expression(with-ctors,ctor,d.params)
            // Use a disjoint range of negative names for each telescope.
            val (fs,ret) = telescope(ct,[],0 - motives.length - 1)
            ensure(equal-expr(ret,dom),"nested constructor result")
            Specialized(i,c,ctor,fs)
        _ -> throw("expected fully applied unindexed container")
      _ -> throw("invalid nested container")
  }).concat
  val start = 0 - motives.length - shapes.map(fn(s){s.fields.length}).maximum - 2
  fun ihs(s : specialized)
    s.fields.filter(fn(f){occurs(f.snd,ind.name)}).map fn(f)
      val i = domains.index-of(fn(dom){equal-expr(dom,f.snd)})
      ensure(i>=0,"negative or missing nested recursive position")
      (variable(f.fst),i)
  val minors = shapes.map-indexed fn(j,s)
    val hyps = ihs(s).map-indexed(fn(k,(x,i)){ (start - shapes.length - k,App(variable(motives[i].unjust.fst),x)) })
    val end = App(variable(motives[s.motive-index].unjust.fst),apps(s.applied-ctor,variables(s.fields)))
    (start - j,bind(s.fields ++ hyps,end))
  val common = motives ++ minors
  val major = start - shapes.length - 1
  val generated = recs.map-indexed fn(i,r)
    val rd = r.data.info
    ensure(rd.params.length==first.params.length && rd.params.zip(first.params).all(fn((x,y)){x==y}) && !r.k-like,"nested recursor metadata")
    val ty = bind(common ++ [(major,domains[i].unjust)],App(variable(motives[i].unjust.fst),variable(major)))
    ensure(agrees(with-ctors,rd.params,ty,rd.signature),"invalid nested recursor type")
    val rules = shapes.zip(minors).filter(fn((s,_)){s.motive-index==i}).map fn((s,minor))
      val calls = ihs(s).map(fn((x,j)){apps(Const(recs[j].unjust.data.name,rd.params.map(Param)),variables(common) ++ [x])})
      val rhs = bind(common ++ s.fields,apps(variable(minor.fst),variables(s.fields) ++ calls),True)
      Rule(s.constructor,s.fields.length,rhs)
    Entry(r.data.name,Decl(rd.params,ty,Nothing,Eliminator(common.length,0,rules,False,False)))
  val complete = generated.foldl(with-ctors,fn(env,e){declare(env,e.name,e.info,Nothing)})
  generated.zip(recs).foreach fn((e,r))
    match e.info.role
      Eliminator(_,_,derived,_,_) ->
        ensure(derived.length==r.rules.length && derived.zip(r.rules).all(fn((x,y)){
          x.constructor==y.constructor && x.fields==y.fields && (agrees(complete,e.info.params,x.rhs,y.rhs))
        }),"invalid nested recursor computation rule")
      _ -> throw("expected recursor")
  complete
