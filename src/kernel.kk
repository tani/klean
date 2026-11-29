module kernel

pub import syntax
import nbe
import shortcuts
import strategy
import universe
import table
import std/num/int64

fun premises()
  Judgments(product-of,neutral-type,identical-head,same-at)

fun unfold(g : globals, v : value, depth : int) : <div,exn,search> maybe<value>
  checkpoint()
  val (h,args) = spine(v)
  match h
    Global(n,us) ->
      val d = g.fetch(n)
      fun applied(f,xs){ xs.foldl(f,fn(y,x){apply-value(y,x)}) }
      fun delta()
        with implementation { d.definition.map(fn(body){ beta-spine(body,args,instance-of(d,us)) }) }
        d.definition.map(fn(body){ applied(evaluate(body,[],instance-of(d,us)),args) })
      with first-step { head-step(g,n,us,d,args,fn(x){whnf(g,x,depth)}) }
      match d.role
        Quotient-elim(ctor,idx) -> match args[idx]
          Nothing -> Nothing
          Just(major) ->
            val (c,xs) = spine(whnf(g,major.force-value,depth))
            match (c,xs,args[3])
              (Global(cname,_),[_,_,rep],Just(f)) | cname==ctor -> Just(applied(f.force-value,Cons(rep,args.drop(idx+1))))
              _ -> Nothing
        Eliminator(preamble,indices,rules,k,structure) ->
          match args[preamble+indices]
            Nothing -> Nothing
            Just(major) ->
              fun reduce(rule : rule, fields : list<suspension>)
                val actuals = args.take(preamble) ++ fields ++ args.drop(preamble+indices+1)
                val sub = instance-of(d,us)
                with implementation { Just(beta-spine(rule.rhs,actuals,sub)) }
                Just(applied(evaluate(rule.rhs,[],sub),actuals))
              val parameters = preamble - 1 - rules.length
              val candidate = match rules
                [rule] | k ->
                  val cd = g.fetch(rule.constructor)
                  val cls = cd.params.map(fn(i){ instantiate(Param(i),instance-of(d,us)) })
                  val ctor = applied(Global(rule.constructor,cls),args.take(parameters))
                  val (_,xs) = spine(whnf(g,neutral-type(g,ctor,depth),depth))
                  val left = xs.drop(parameters)
                  val right = args.drop(preamble).take(indices)
                  if left.length==right.length && left.zip(right).all(fn((x,y)){convert(g,x.force-value,y.force-value,depth)}) then Just(rule) else Nothing
                _ -> Nothing
              match candidate
                Just(rule) -> reduce(rule,[])
                Nothing ->
                  val vmajor = whnf(g,major.force-value,depth)
                  val (c,cargs) = spine(vmajor)
                  val hit = match c
                    Global(ctor,_) -> rules.find(fn(r){r.constructor==ctor})
                    _ -> Nothing
                  match hit
                    Just(rule) -> reduce(rule,cargs.drop(cargs.length - rule.fields))
                    Nothing -> match rules
                      [rule] | structure ->
                        val ty = neutral-type(g,vmajor,depth)
                        if is-proposition(g,ty,depth) then Nothing else
                          match g.fetch(rule.constructor).role
                            Structure-ctor(owner,_) ->
                              fun project-fields(i : int) : div list<suspension>
                                if i==rule.fields then [] else Cons(Ready(Projected(owner,i,vmajor)),project-fields(i+1))
                              reduce(rule,project-fields(0))
                            _ -> Nothing
                      _ -> Nothing
        _ -> delta()
    Projected(n,i,r) ->
      with first-step { field-from-body(g,n,i,r,args) }
      val (head,fields) = spine(whnf(g,r,depth))
      match (g.fetch(n).role,head)
        (Family(p,[ctor],0),Global(c,_)) | c==ctor ->
          fields[p+i].map(fn(x){ args.foldl(x.force-value,fn(f,y){apply-value(f,y)}) })
        _ -> Nothing
    _ -> Nothing

fun whnf(g : globals, v : value, depth : int) : <div,exn,search> value
  with known { in-whnf(v) }
  match unfold(g,v,depth)
    Nothing -> v
    Just(w) -> whnf(g,w,depth)

fun sort-of(g : globals, v : value, depth : int) : <div,exn,search> level
  match whnf(g,v,depth)
    VSort(u) -> u
    _ -> throw("expected a sort")

fun product-of(g : globals, v : value, depth : int) : <div,exn,search> (value,closure)
  match whnf(g,v,depth)
    Product(a,b) -> (a.force-value,b)
    _ -> throw("expected a dependent function type")

// Neutrals retain enough information to recover the domain of each argument.
// This lets conversion compare proofs at their known proposition.
fun neutral-type(g : globals, v : value, depth : int) : <div,exn,search> value
  match v
    Natural(_,z,_) -> neutral-type(g,Global(z,[]),depth)
    Successors(_,z,_,_,_) -> neutral-type(g,Global(z,[]),depth)
    Projected(n,i,r) -> projection-type(g,n,i,r,neutral-type(g,r,depth),depth,False)
    Local(_,a) -> a
    Global(n,us) ->
      val d = g.fetch(n)
      evaluate(d.signature,[],instance-of(d,us))
    Applied(f,x) ->
      val (_,b) = product-of(g,neutral-type(g,f,depth),depth)
      open-body(b,x)
    _ -> throw("expected neutral term")

fun reads-binder(e : expr, i : int) : bool
  match e
    Bound(j) -> i==j
    App(f,x,_,_) -> reads-binder(f,i) || reads-binder(x,i)
    Lam(a,b,_) -> reads-binder(a,i) || reads-binder(b,i+1)
    Pi(a,b,_) -> reads-binder(a,i) || reads-binder(b,i+1)
    Let(a,x,b) -> reads-binder(a,i) || reads-binder(x,i) || reads-binder(b,i+1)
    Proj(_,_,r) -> reads-binder(r,i)
    _ -> False

fun projection-type(g : globals, n : int, field : int, r : value, ty : value, depth : int, checking : bool) : <div,exn,search> value
  val (h,args) = spine(whnf(g,ty,depth))
  match (h,g.fetch(n).role)
    (Global(owner,us),Family(p,[ctor],0)) | owner == n && args.length == p ->
      val from-prop = checking && is-proposition(g,ty,depth)
      with known { field-parameter(g,ctor,p,field,args,from-prop) }
      val start = args.foldl(neutral-type(g,Global(ctor,us),depth),fn(f,x){
        val (_,b) = product-of(g,f,depth)
        open-body(b,x)
      })
      fun walk(v : value, i : int) : <div,exn,search> value
        val (a,b) = product-of(g,v,depth)
        if i == field then
          if from-prop && !is-proposition(g,a,depth) then throw("projection out of Prop") else a
        else
          if from-prop && reads-binder(b.term,0) && !is-proposition(g,a,depth) then throw("dependent projection out of Prop")
          walk(open-body(b,Ready(Projected(n,i,r))),i+1)
      walk(start,0)
    _ -> throw("invalid structure projection")

fun is-proposition(g : globals, a : value, depth : int) : <div,exn,search> bool
  with known { proposition-sort(g,a) }
  match a
    VSort(_) -> False
    Product(dom,b) -> is-proposition(g,open-body(b,Ready(Local(depth,dom.force-value))),depth+1)
    Lambda(_,_) -> False
    _ -> match whnf(g,neutral-type(g,a,depth),depth)
      VSort(u) -> equivalent(u,Zero)
      _ -> False

fun peel(i : int,z : int,k : int)
  if i==0 then Global(z,[]) else Applied(Global(k,[]),Ready(Natural(i - 1,z,k)))

fun identical-head(g : globals, l : value, r : value, depth : int) : <div,exn,search> bool
  match (l,r)
    (Successors(n,z,k,base,add),_) -> identical-head(g,Applied(Global(k,[]),successor-argument(n,z,k,base,add)),r,depth)
    (_,Successors(n,z,k,base,add)) -> identical-head(g,l,Applied(Global(k,[]),successor-argument(n,z,k,base,add)),depth)
    (Natural(i,z,k),Natural(j,w,h)) -> z==w && k==h && i==j
    (Natural(i,z,k),_) -> identical-head(g,peel(i,z,k),r,depth)
    (_,Natural(i,z,k)) -> identical-head(g,l,peel(i,z,k),depth)
    (Projected(n,i,x),Projected(m,j,y)) -> n == m && i == j && convert(g,x,y,depth)
    (VSort(a),VSort(b)) -> equivalent(a,b)
    (Local(a,_),Local(b,_)) -> a == b
    (Global(a,us),Global(b,vs)) ->
      with implementation { a==b && equivalent-levels(us,vs) }
      a == b && us.length == vs.length && us.zip(vs).all(fn((u,v)){ equivalent(u,v) })
    (Applied(f,x),Applied(h,y)) ->
      with implementation { same-spine(premises(),g,l,r,depth) }
      if !identical-head(g,f,h,depth) then return False
      val (dom,_) = product-of(g,neutral-type(g,f,depth),depth)
      same-at(g,dom,x,y,depth)
    (Product(a,b),Product(c,d)) ->
      val x = Ready(Local(depth,a.force-value))
      convert(g,a.force-value,c.force-value,depth) && convert(g,open-body(b,x),open-body(d,x),depth+1)
    (Lambda(a,b),Lambda(_,d)) ->
      val x = Ready(Local(depth,a.force-value))
      convert(g,open-body(b,x),open-body(d,x),depth+1)
    _ -> False

fun same-at(g : globals, ty : value, x : suspension, y : suspension, depth : int) : <div,exn,search> bool
  with proven { ready-arguments-agree(x,y) }
  if is-proposition(g,ty,depth) then return True
  with proven { equal-constructor-fields(premises(),g,ty,x,y,depth) }
  with proven { arguments-agree(g,x.force-value,y.force-value) }
  if convert(g,x.force-value,y.force-value,depth) then True else
    val reduced = whnf(g,ty,depth)
    match reduced
      Product(dom,cod) ->
        val fresh = Ready(Local(depth,dom.force-value))
        return same-at(g,open-body(cod,fresh),defer{apply-value(x.force-value,fresh)},defer{apply-value(y.force-value,fresh)},depth+1)
      _ -> ()
    val (h,params) = spine(reduced)
    match h
      Global(n,us) -> match g.fetch(n).role
        Family(_,[ctor],0) -> match g.fetch(ctor).role
          Structure-ctor(_,arity) ->
            fun is-ctor(v)
              val (head,_) = spine(v)
              match head
                Global(c,_) -> c==ctor
                _ -> False
            fun expand(v)
              fun fields(f : value,i : int) : div value
                if i==arity then f else fields(Applied(f,Ready(Projected(n,i,v))),i+1)
              fields(params.foldl(Global(ctor,us),Applied),0)
            val l = whnf(g,x.force-value,depth)
            val r = whnf(g,y.force-value,depth)
            if arity==0 then True
            elif is-ctor(l) then identical-head(g,l,expand(r),depth)
            elif is-ctor(r) then identical-head(g,expand(l),r,depth)
            else False
          _ -> False
        _ -> False
      _ -> False

fun eta-at-head(g : globals, l : value, r : value, depth : int) : <div,exn,search> bool
  match (l,r)
    (Lambda(a,b),_) ->
      val x = Ready(Local(depth,a.force-value))
      convert(g,open-body(b,x),apply-value(r,x),depth+1)
    (_,Lambda(a,b)) ->
      val x = Ready(Local(depth,a.force-value))
      convert(g,apply-value(l,x),open-body(b,x),depth+1)
    _ -> False

fun convert(g : globals, l : value, r : value, depth : int) : <div,exn,search> bool
  with implementation {
    fun agree(a,b)
      match cancel-successors(a,b)
        Just((x,y)) -> Just(convert(g,x,y,depth))
        Nothing -> if align-head(premises(),g,a,b,depth) then Just(True) else Nothing
    compare-reductions(l,r,agree,fn(v,p){priority(g,v,p)},
      fn(v){unfold(g,v,depth)},fn(a,b){eta-at-head(g,a,b,depth)})
  }
  checkpoint()
  if identical-head(g,l,r,depth) then return True
  match unfold-pair(l,r,fn(v,p){priority(g,v,p)},fn(v){unfold(g,v,depth)})
    Just((x,y)) -> convert(g,x,y,depth)
    Nothing -> eta-at-head(g,l,r,depth)

fun equate(g : globals, l : value, r : value, depth : int) : <div,exn,search> bool
  with proven { shallow-match(l,r,depth) }
  with proven { meet-definitions(g,l,r,depth) }
  with conversion
  convert(g,l,r,depth)

// Checking a lambda against a known product avoids quoting its inferred
// codomain, and makes the scope of its fresh neutral explicit.
fun check(g : globals, e : expr, expected : value, env : list<suspension>, types : list<value>, depth : int, s : substitution) : <closed-typing,div,exn,search> ()
  with typing-scope
  check-here(g,e,expected,env,types,depth,s)

fun check-here(g : globals, e : expr, expected : value, env : list<suspension>, types : list<value>, depth : int, s : substitution) : <typing,closed-typing,div,exn,search> ()
  match e
    Lam(a,b,id) ->
      with shared-check(id,expected,depth)
      val (dom,cod) = product-of(g,expected,depth)
      val _ = sort-of(g,infer-here(g,a,env,types,depth,s),depth)
      if !equate(g,dom,evaluate(a,env,s),depth) then throw("lambda domain mismatch")
      val x = Ready(Local(depth,dom))
      check(g,b,open-body(cod,x),Cons(x,env),Cons(dom,types),depth+1,s)
    Let(a,x,b) ->
      val _ = sort-of(g,infer-here(g,a,env,types,depth,s),depth)
      val dom = evaluate(a,env,s)
      check-here(g,x,dom,env,types,depth,s)
      check(g,b,expected,Cons(suspend(x,env,s),env),Cons(dom,types),depth+1,s)
    _ ->
      val actual = infer-here(g,e,env,types,depth,s)
      if !equate(g,expected,actual,depth) then throw("type mismatch, expected " ++ describe(g,expected,6,depth) ++ ", inferred " ++ describe(g,actual,6,depth))

fun infer(g : globals, e : expr, env : list<suspension>, types : list<value>, depth : int, s : substitution) : <closed-typing,div,exn,search> value
  with typing-scope
  infer-here(g,e,env,types,depth,s)

fun infer-here(g : globals, e : expr, env : list<suspension>, types : list<value>, depth : int, s : substitution) : <typing,closed-typing,div,exn,search> value
  fun local-eval(t){ evaluate(t,env,s) }
  fun local-infer(t){ infer-here(g,t,env,types,depth,s) }
  match e
    NatLit(_,z,_) -> neutral-type(g,Global(z,[]),depth)
    Proj(n,i,r) -> projection-type(g,n,i,local-eval(r),local-infer(r),depth,True)
    Bound(i) -> match types[i]
      Just(a) -> a
      Nothing -> throw("unbound variable " ++ i.show)
    Sort(u) -> VSort(Succ(instantiate(u,s)))
    Const(n,us) -> neutral-type(g,local-eval(Const(n,us)),depth)
    App(f,x,id,slots) ->
      with shared-type(id,slots==0.int64)
      with implementation { infer-application(premises(),g,e,env,depth,s,local-infer,fn(t,a){check-here(g,t,a,env,types,depth,s)}) }
      val (dom,cod) = product-of(g,local-infer(f),depth)
      check-here(g,x,dom,env,types,depth,s)
      open-body(cod,suspend(x,env,s))
    Pi(a,b,id) ->
      with shared-type(id,False)
      val u = sort-of(g,local-infer(a),depth)
      val dom = local-eval(a)
      val cod = infer(g,b,Cons(Ready(Local(depth,dom)),env),Cons(dom,types),depth+1,s)
      VSort(Imax(u,sort-of(g,cod,depth+1)))
    Lam(a,b,id) ->
      with shared-type(id,False)
      val _ = sort-of(g,local-infer(a),depth)
      val dom = local-eval(a)
      val cod = infer(g,b,Cons(Ready(Local(depth,dom)),env),Cons(dom,types),depth+1,s)
      Product(Ready(dom),Closure(quote(g,cod,depth+1),env,s))
    Let(a,x,b) ->
      val _ = sort-of(g,local-infer(a),depth)
      val dom = local-eval(a)
      check-here(g,x,dom,env,types,depth,s)
      infer(g,b,Cons(suspend(x,env,s),env),Cons(dom,types),depth+1,s)

fun quote(g : globals, v : value, depth : int) : <div,exn,search> expr
  match v
    Natural(i,z,k) -> NatLit(i,z,k)
    Successors(n,z,k,base,add) -> App(App(Const(add,[]),quote(g,base.force-value,depth)),NatLit(n,z,k))
    Projected(n,i,r) -> Proj(n,i,quote(g,r,depth))
    Local(i,_) -> Bound(depth - i - 1)
    Global(n,us) -> Const(n,us)
    Applied(f,x) -> App(quote(g,f,depth),quote(g,x.force-value,depth))
    VSort(u) -> Sort(u)
    Lambda(a,b) -> Lam(quote(g,a.force-value,depth),quote(g,open-body(b,Ready(Local(depth,a.force-value))),depth+1))
    Product(a,b) -> Pi(quote(g,a.force-value,depth),quote(g,open-body(b,Ready(Local(depth,a.force-value))),depth+1))

pub fun declare(g : globals, n : int, d : decl, rhs : maybe<expr>, theorem : bool = False) : <div,exn,search> globals
  with closed-typing-scope
  val s = d.params.map(fn(i){ (i,Param(i)) })
  val universe = sort-of(g,infer(g,d.signature,[],[],0,s),0)
  if theorem && !equivalent(universe,Zero) then throw("theorem type must be a proposition")
  match rhs
    Just(e) ->
      check(g,e,evaluate(d.signature,[],s),[],[],0,s)
    Nothing -> ()
  with implementation { g.put(n,note-field-selector(forwarding(g,d))) }
  g.put(n,d)

pub fun natural-family(g : globals, n : int, z : int, k : int) : <div,exn,search> bool
  val d = g.fetch(n)
  match (d.role,d.signature,g.fetch(z).signature,g.fetch(k).signature)
    (Family(0,[c,s],0),Sort(u),Const(t,[]),Pi(Const(t1,[]),Const(t2,[]),_)) ->
      d.params.is-empty && c==z && s==k && t==n && t1==n && t2==n && equivalent(u,Succ(Zero))
    _ -> False

// Universe of each binder domain in its own dependent context.
pub fun binder-sorts(g : globals, d : decl) : <div,exn,search> list<level>
  with closed-typing-scope
  val s = d.params.map(fn(n){ (n,Param(n)) })
  fun go(e : expr, env : list<suspension>, types : list<value>, depth : int) : <closed-typing,div,exn,search> list<level>
    match e
      Pi(a,b,_) ->
        val u = sort-of(g,infer(g,a,env,types,depth,s),depth)
        val dom = evaluate(a,env,s)
        Cons(u,go(b,Cons(Ready(Local(depth,dom)),env),Cons(dom,types),depth+1))
      _ -> []
  go(d.signature,[],[],0)

pub fun checked-equivalent(g : globals, params : list<int>, l : expr, r : expr) : <div,exn,search> bool
  with closed-typing-scope
  val s = params.map(fn(n){ (n,Param(n)) })
  equate(g,infer(g,l,[],[],0,s),infer(g,r,[],[],0,s),0) &&
    equate(g,evaluate(l,[],s),evaluate(r,[],s),0)

fun describe(g : globals,v : value, fuel : int,depth : int) : <div,exn,search> string
  if fuel<=0 then "…" else match v
    VSort(_) -> "Sort"
    Local(i,_) -> "#" ++ i.show
    Natural(n,_,_) -> n.show
    Successors(n,_,_,base,_) -> "succ^" ++ n.show ++ "(" ++ describe(g,base.force-value,fuel - 1,depth) ++ ")"
    Global(n,_) -> "@" ++ n.show
    Applied(f,x) -> "(" ++ describe(g,f,fuel - 1,depth) ++ " " ++ describe(g,x.force-value,fuel - 1,depth) ++ ")"
    Product(a,b) -> "(Pi " ++ describe(g,a.force-value,fuel - 1,depth) ++ " " ++ describe(g,open-body(b,Ready(Local(depth,a.force-value))),fuel - 1,depth+1) ++ ")"
    Lambda(_,_) -> "lambda"
    Projected(n,i,r) -> describe(g,r,fuel - 1,depth) ++ "." ++ n.show ++ "[" ++ i.show ++ "]"

pub fun inferred-expression(g : globals, e : expr, params : list<int>) : <div,exn,search> expr
  with closed-typing-scope
  val s = params.map(fn(n){ (n,Param(n)) })
  quote(g,infer(g,e,[],[],0,s),0)

pub fun telescope-level(g : globals, d : decl) : <div,exn,search> level
  val s = d.params.map(fn(i){(i,Param(i))})
  fun go(v : value, depth : int) : <div,exn,search> level
    match whnf(g,v,depth)
      Product(a,b) -> go(open-body(b,Ready(Local(depth,a.force-value))),depth+1)
      VSort(u) -> u
      _ -> throw("inductive result must be a sort")
  go(evaluate(d.signature,[],s),0)
