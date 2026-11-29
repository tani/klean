module kernel

import std/core/unsafe
import universe
import table

pub type expr
  NatLit(number : int, zero : int, successor : int)
  Proj(owner : int, field : int, record : expr)
  Bound(index : int)
  Sort(u : level)
  Const(name : int, us : list<level>)
  App(f : expr, x : expr)
  Lam(domain : expr, body : expr)
  Pi(domain : expr, body : expr)
  Let(annotation : expr, rhs : expr, body : expr)

pub struct rule
  constructor : int
  fields : int
  rhs : expr

pub type role
  Ordinary
  Definition(height : int)
  Arithmetic(op : string, zero : int, successor : int, yes : int, no : int)
  Quotient
  Quotient-mk
  Quotient-elim(ctor : int, major-index : int)
  Family(parameters : int, constructors : list<int>, indices : int)
  Constructor(owner : int)
  Structure-ctor(owner : int, field-count : int)
  Eliminator(preamble : int, indices : int, rules : list<rule>, k-like : bool, structure : bool)

pub struct decl
  params : list<int>
  signature : expr
  definition : maybe<expr>
  role : role

pub alias globals = table<decl>
alias substitution = list<(int,level)>

type value
  Natural(number : int, zero : int, successor : int)
  Projected(owner : int, field : int, record : value)
  VSort(u : level)
  Local(depth : int, annotation : value)
  Global(name : int, us : list<level>)
  Applied(f : value, x : delayed<<div,exn,effort>,value>)
  Lambda(domain : delayed<<div,exn,effort>,value>, body : closure)
  Product(domain : delayed<<div,exn,effort>,value>, body : closure)

struct closure
  term : expr
  locals : list<delayed<<div,exn,effort>,value>>
  universes : substitution

alias suspension = delayed<<div,exn,effort>,value>

fun instance-of(d : decl, us : list<level>) : exn substitution
  if d.params.length != us.length then throw("wrong number of universe arguments")
  d.params.zip(us)

// Passing a variable preserves its original suspension. Wrapping it in a new
// delayed lookup at every beta step creates a chain of redundant thunks.
fun suspend(g : globals, e : expr, env : list<suspension>, s : substitution) : <div,exn,effort> suspension
  match e
    Bound(i) -> env[i].unjust
    _ -> delay{evaluate(g,e,env,s)}

fun evaluate(g : globals, e : expr, env : list<suspension>, s : substitution) : <div,exn,effort> value
  match e
    NatLit(i,z,k) -> Natural(i,z,k)
    Proj(n,i,r) -> Projected(n,i,evaluate(g,r,env,s))
    Bound(i) -> match env[i]
      Just(x) -> x.force
      Nothing -> throw("unbound variable " ++ i.show)
    Sort(u) -> VSort(instantiate(u,s))
    Const(n,us) -> Global(n,us.map(fn(u){ instantiate(u,s) }))
    App(f,x) -> apply-value(g,evaluate(g,f,env,s),suspend(g,x,env,s))
    Pi(a,b) -> Product(suspend(g,a,env,s),Closure(b,env,s))
    Lam(a,b) -> Lambda(suspend(g,a,env,s),Closure(b,env,s))
    Let(_,x,b) -> evaluate(g,b,Cons(suspend(g,x,env,s),env),s)

fun open-body(g : globals, c : closure, arg : suspension) : <div,exn,effort> value
  evaluate(g,c.term,Cons(arg,c.locals),c.universes)

fun apply-value(g : globals, f : value, x : suspension) : <div,exn,effort> value
  match f
    Lambda(_,b) -> open-body(g,b,x)
    _ -> Applied(f,x)

fun spine(v : value, args : list<suspension> = [])
  match v
    Applied(f,x) -> spine(f,Cons(x,args))
    Natural(i,z,k) -> if i==0 then (Global(z,[]),args) else (Global(k,[]),Cons(memo(Natural(i - 1,z,k)),args))
    _ -> (v,args)

type unfolding
  By-height
  Projection-first
  Right-first
  Left-first

effect effort
  fun step() : unfolding

fun unlimited(action : () -> <effort|e> a) : e a
  with fun step() By-height
  action()

// Either side of a conversion can hide a short path to a common term.
// A local budget lets us try another unfolding order before a large recursive
// computation finishes. Each successful comparison uses the same kernel rules.
fun attempt(order : unfolding, budget : int, action : () -> <div,exn,effort> bool) : <div,exn> maybe<bool>
  var left := budget
  with try fn(err)
    match err.info
      ExnInternal("conversion budget") -> Nothing
      _ -> throw-exn(err)
  with fun step()
    left := left - 1
    if left<=0 then throw("conversion budget",ExnInternal("conversion budget")) else order
  Just(action())

fun equate(g : globals, l : value, r : value, depth : int) : <div,exn> bool
  fun go(budget : int) : <div,exn> bool
    fun orders(modes : list<unfolding>) : <div,exn> bool
      match modes
        Nil -> go(budget*2)
        Cons(order,rest) -> match attempt(order,budget,fn(){convert(g,l,r,depth)})
          Just(ok) -> ok
          Nothing -> orders(rest)
    orders([By-height,Projection-first,Right-first,Left-first])
  go(512)

fun unfold(g : globals, v : value, depth : int) : <div,exn,effort> maybe<value>
  val _ = step()
  val (h,args) = spine(v)
  match h
    Global(n,us) ->
      val d = g.fetch(n)
      fun applied(f,xs){ xs.foldl(f,fn(y,x){apply-value(g,y,x)}) }
      match d.role
        Arithmetic(op,z,k,yes,no) ->
          fun fallback(){ d.definition.map(fn(body){ applied(evaluate(g,body,[],instance-of(d,us)),args) }) }
          match args
            [x,y] -> match (as-natural(g,x.force,z,k,depth),as-natural(g,y.force,z,k,depth))
              (Just(i),Just(j)) -> match op
                "add" -> Just(Natural(i+j,z,k))
                "shiftLeft" -> Just(Natural(if i==0 then 0 else i*pow(2,j),z,k))
                "shiftRight" -> Just(Natural(shift-right(i,j),z,k))
                "gcd" -> Just(Natural(gcd-of(i,j),z,k))
                "land" -> Just(Natural(bits(op,i,j),z,k))
                "lor" -> Just(Natural(bits(op,i,j),z,k))
                "xor" -> Just(Natural(bits(op,i,j),z,k))
                "div" -> Just(Natural(if j==0 then 0 else i / j,z,k))
                "mod" -> Just(Natural(if j==0 then i else i % j,z,k))
                "sub" -> Just(Natural(max(0,i - j),z,k))
                "mul" -> Just(Natural(i*j,z,k))
                "pow" -> Just(Natural(pow(i,j),z,k))
                "beq" -> Just(Global(if i==j then yes else no,[]))
                "ble" -> Just(Global(if i<=j then yes else no,[]))
                _ -> fallback()
              _ -> fallback()
            _ -> fallback()
        Quotient-elim(ctor,idx) -> match args[idx]
          Nothing -> Nothing
          Just(major) ->
            val (c,xs) = spine(whnf(g,major.force,depth))
            match (c,xs,args[3])
              (Global(cname,_),[_,_,rep],Just(f)) | cname==ctor -> Just(applied(f.force,Cons(rep,args.drop(idx+1))))
              _ -> Nothing
        Eliminator(preamble,indices,rules,k,structure) ->
          match args[preamble+indices]
            Nothing -> Nothing
            Just(major) ->
              fun reduce(rule : rule, fields : list<suspension>)
                val body = evaluate(g,rule.rhs,[],instance-of(d,us))
                Just(applied(body,args.take(preamble) ++ fields ++ args.drop(preamble+indices+1)))
              val parameters = preamble - 1 - rules.length
              val candidate = match rules
                [rule] | k ->
                  val cd = g.fetch(rule.constructor)
                  val cls = cd.params.map(fn(i){ instantiate(Param(i),instance-of(d,us)) })
                  val ctor = applied(Global(rule.constructor,cls),args.take(parameters))
                  val (_,xs) = spine(whnf(g,neutral-type(g,ctor,depth),depth))
                  val left = xs.drop(parameters)
                  val right = args.drop(preamble).take(indices)
                  if left.length==right.length && left.zip(right).all(fn((x,y)){convert(g,x.force,y.force,depth)}) then Just(rule) else Nothing
                _ -> Nothing
              match candidate
                Just(rule) -> reduce(rule,[])
                Nothing ->
                  val vmajor = whnf(g,major.force,depth)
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
                                if i==rule.fields then [] else Cons(memo(Projected(owner,i,vmajor)),project-fields(i+1))
                              reduce(rule,project-fields(0))
                            _ -> Nothing
                      _ -> Nothing
        _ -> d.definition.map(fn(body){ applied(evaluate(g,body,[],instance-of(d,us)),args) })
    Projected(n,i,r) ->
      val (head,fields) = spine(whnf(g,r,depth))
      match (g.fetch(n).role,head)
        (Family(p,[ctor],0),Global(c,_)) | c==ctor ->
          fields[p+i].map(fn(x){ args.foldl(x.force,fn(f,y){apply-value(g,f,y)}) })
        _ -> Nothing
    _ -> Nothing

fun bits(op : string, x : int, y : int) : div int
  if x==0 then (if op=="land" then 0 else y)
  elif y==0 then (if op=="land" then 0 else x)
  else
    val bit = match op
      "land" -> x.is-odd && y.is-odd
      "lor" -> x.is-odd || y.is-odd
      _ -> x.is-odd != y.is-odd
    2 * bits(op,x / 2,y / 2) + (if bit then 1 else 0)

fun gcd-of(x : int, y : int) : div int
  if y==0 then x else gcd-of(y,x % y)

fun shift-right(x : int, n : int) : div int
  if x==0 || n==0 then x else shift-right(x / 2,n - 1)

fun as-natural(g : globals, v : value,z : int,k : int,depth : int) : <div,exn,effort> maybe<int>
  fun go(x : value, acc : int) : <div,exn,effort> maybe<int>
    val w = whnf(g,x,depth)
    match w
      Natural(i,c,d) | c==z && d==k -> Just(i+acc)
      Global(c,[]) | c==z -> Just(acc)
      Applied(Global(c,[]),a) | c==k -> go(a.force,acc+1)
      _ -> Nothing
  go(v,0)

fun whnf(g : globals, v : value, depth : int) : <div,exn,effort> value
  match unfold(g,v,depth)
    Nothing -> v
    Just(w) -> whnf(g,w,depth)

fun sort-of(g : globals, v : value, depth : int) : <div,exn,effort> level
  match whnf(g,v,depth)
    VSort(u) -> u
    _ -> throw("expected a sort")

fun product-of(g : globals, v : value, depth : int) : <div,exn,effort> (value,closure)
  match whnf(g,v,depth)
    Product(a,b) -> (a.force,b)
    _ -> throw("expected a dependent function type")

// Neutrals retain enough information to recover the domain of each argument.
// This lets conversion compare proofs at their known proposition.
fun neutral-type(g : globals, v : value, depth : int) : <div,exn,effort> value
  match v
    Natural(_,z,_) -> neutral-type(g,Global(z,[]),depth)
    Projected(n,i,r) -> projection-type(g,n,i,r,neutral-type(g,r,depth),depth,False)
    Local(_,a) -> a
    Global(n,us) ->
      val d = g.fetch(n)
      evaluate(g,d.signature,[],instance-of(d,us))
    Applied(f,x) ->
      val (_,b) = product-of(g,neutral-type(g,f,depth),depth)
      open-body(g,b,x)
    _ -> throw("expected neutral term")

fun reads-binder(e : expr, i : int) : bool
  match e
    Bound(j) -> i==j
    App(f,x) -> reads-binder(f,i) || reads-binder(x,i)
    Lam(a,b) -> reads-binder(a,i) || reads-binder(b,i+1)
    Pi(a,b) -> reads-binder(a,i) || reads-binder(b,i+1)
    Let(a,x,b) -> reads-binder(a,i) || reads-binder(x,i) || reads-binder(b,i+1)
    Proj(_,_,r) -> reads-binder(r,i)
    _ -> False

fun projection-type(g : globals, n : int, field : int, r : value, ty : value, depth : int, checking : bool) : <div,exn,effort> value
  val (h,args) = spine(whnf(g,ty,depth))
  match (h,g.fetch(n).role)
    (Global(owner,us),Family(p,[ctor],0)) | owner == n && args.length == p ->
      val from-prop = checking && is-proposition(g,ty,depth)
      val start = args.foldl(neutral-type(g,Global(ctor,us),depth),fn(f,x){
        val (_,b) = product-of(g,f,depth)
        open-body(g,b,x)
      })
      fun walk(v : value, i : int) : <div,exn,effort> value
        val (a,b) = product-of(g,v,depth)
        if i == field then
          if from-prop && !is-proposition(g,a,depth) then throw("projection out of Prop") else a
        else
          if from-prop && reads-binder(b.term,0) && !is-proposition(g,a,depth) then throw("dependent projection out of Prop")
          walk(open-body(g,b,memo(Projected(n,i,r))),i+1)
      walk(start,0)
    _ -> throw("invalid structure projection")

fun is-proposition(g : globals, a : value, depth : int) : <div,exn,effort> bool
  match a
    VSort(_) -> False
    Product(dom,b) -> is-proposition(g,open-body(g,b,memo(Local(depth,dom.force))),depth+1)
    Lambda(_,_) -> False
    _ -> match whnf(g,neutral-type(g,a,depth),depth)
      VSort(u) -> equivalent(u,Zero)
      _ -> False

fun peel(i : int,z : int,k : int)
  if i==0 then Global(z,[]) else Applied(Global(k,[]),memo(Natural(i - 1,z,k)))

// A shallow structural comparison avoids computing dependent argument types
// when two applications already have the same arguments.
fun same-value(l : value, r : value, fuel : int) : <div,exn,effort> bool
  if unsafe-ptr-eq(l,r) then return True
  if fuel<=0 then return False
  match (l,r)
    (Local(a,_),Local(b,_)) -> a==b
    (Natural(i,z,k),Natural(j,w,h)) -> z==w && k==h && i==j
    (VSort(a),VSort(b)) -> equivalent(a,b)
    (Global(a,us),Global(b,vs)) -> a==b && us.length==vs.length && us.zip(vs).all(fn((u,v)){equivalent(u,v)})
    (Projected(n,i,x),Projected(m,j,y)) -> n==m && i==j && same-value(x,y,fuel - 1)
    (Applied(f,x),Applied(h,y)) -> same-value(f,h,fuel - 1) && (unsafe-ptr-eq(x,y) || same-value(x.force,y.force,fuel - 1))
    _ -> False

fun identical-head(g : globals, l : value, r : value, depth : int) : <div,exn,effort> bool
  if unsafe-ptr-eq(l,r) then return True
  match (l,r)
    (Natural(i,z,k),Natural(j,w,h)) -> z==w && k==h && i==j
    (Natural(i,z,k),_) -> identical-head(g,peel(i,z,k),r,depth)
    (_,Natural(i,z,k)) -> identical-head(g,l,peel(i,z,k),depth)
    (Projected(n,i,x),Projected(m,j,y)) -> n == m && i == j && convert(g,x,y,depth)
    (VSort(a),VSort(b)) -> equivalent(a,b)
    (Local(a,_),Local(b,_)) -> a == b
    (Global(a,us),Global(b,vs)) ->
      a == b && us.length == vs.length && us.zip(vs).all(fn((u,v)){ equivalent(u,v) })
    (Applied(f,x),Applied(h,y)) ->
      if !identical-head(g,f,h,depth) then False else
        val (dom,_) = product-of(g,neutral-type(g,f,depth),depth)
        same-at(g,dom,x,y,depth)
    (Product(a,b),Product(c,d)) ->
      val x = memo(Local(depth,a.force))
      convert(g,a.force,c.force,depth) && convert(g,open-body(g,b,x),open-body(g,d,x),depth+1)
    (Lambda(a,b),Lambda(_,d)) ->
      val x = memo(Local(depth,a.force))
      convert(g,open-body(g,b,x),open-body(g,d,x),depth+1)
    _ -> False

fun same-at(g : globals, ty : value, x : suspension, y : suspension, depth : int) : <div,exn,effort> bool
  if unsafe-ptr-eq(x,y) || is-proposition(g,ty,depth) then True
  elif convert(g,x.force,y.force,depth) then True
  else
    val reduced = whnf(g,ty,depth)
    match reduced
      Product(dom,cod) ->
        val fresh = memo(Local(depth,dom.force))
        return same-at(g,open-body(g,cod,fresh),delay{apply-value(g,x.force,fresh)},delay{apply-value(g,y.force,fresh)},depth+1)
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
                if i==arity then f else fields(Applied(f,memo(Projected(n,i,v))),i+1)
              fields(params.foldl(Global(ctor,us),Applied),0)
            val l = whnf(g,x.force,depth)
            val r = whnf(g,y.force,depth)
            if arity==0 then True
            elif is-ctor(l) then identical-head(g,l,expand(r),depth)
            elif is-ctor(r) then identical-head(g,expand(l),r,depth)
            else False
          _ -> False
        _ -> False
      _ -> False

fun priority(g : globals, v : value, order : unfolding) : <div,exn,effort> int
  val (h,_) = spine(v)
  match h
    Global(n,_) -> match g.fetch(n).role
      Definition(rank) -> rank
      _ -> 0
    Projected(_,_,_) -> match order
      Projection-first -> 4294967297
      _ -> 0
    _ -> 0

fun convert(g : globals, l : value, r : value, depth : int) : <div,exn,effort> bool
  val order = step()
  if same-value(l,r,8) || identical-head(g,l,r,depth) then True else
    val right-first = match order
      Right-first -> True
      Left-first -> False
      _ -> priority(g,r,order)>priority(g,l,order)
    if right-first then
      match unfold(g,r,depth)
        Just(w) -> return convert(g,l,w,depth)
        Nothing -> ()
    match unfold(g,l,depth)
      Just(v) -> convert(g,v,r,depth)
      Nothing -> match unfold(g,r,depth)
        Just(v) -> convert(g,l,v,depth)
        Nothing -> match (l,r)
          (Lambda(a,b),_) ->
            val x = memo(Local(depth,a.force))
            convert(g,open-body(g,b,x),apply-value(g,r,x),depth+1)
          (_,Lambda(a,b)) ->
            val x = memo(Local(depth,a.force))
            convert(g,apply-value(g,l,x),open-body(g,b,x),depth+1)
          _ -> False

// Checking a lambda against a known product avoids quoting its inferred
// codomain, and makes the scope of its fresh neutral explicit.
fun check(g : globals, e : expr, expected : value, env : list<suspension>, types : list<value>, depth : int, s : substitution) : <div,exn,effort> ()
  match e
    Lam(a,b) ->
      val (dom,cod) = product-of(g,expected,depth)
      val _ = sort-of(g,infer(g,a,env,types,depth,s),depth)
      if !equate(g,dom,evaluate(g,a,env,s),depth) then throw("lambda domain mismatch")
      val x = memo(Local(depth,dom))
      check(g,b,open-body(g,cod,x),Cons(x,env),Cons(dom,types),depth+1,s)
    Let(a,x,b) ->
      val _ = sort-of(g,infer(g,a,env,types,depth,s),depth)
      val dom = evaluate(g,a,env,s)
      check(g,x,dom,env,types,depth,s)
      check(g,b,expected,Cons(suspend(g,x,env,s),env),Cons(dom,types),depth+1,s)
    _ ->
      val actual = infer(g,e,env,types,depth,s)
      if !equate(g,expected,actual,depth) then throw("type mismatch, expected " ++ describe(g,expected,6,depth) ++ ", inferred " ++ describe(g,actual,6,depth))

fun infer(g : globals, e : expr, env : list<suspension>, types : list<value>, depth : int, s : substitution) : <div,exn,effort> value
  fun local-eval(t){ evaluate(g,t,env,s) }
  fun local-infer(t){ infer(g,t,env,types,depth,s) }
  match e
    NatLit(_,z,_) -> neutral-type(g,Global(z,[]),depth)
    Proj(n,i,r) -> projection-type(g,n,i,local-eval(r),local-infer(r),depth,True)
    Bound(i) -> match types[i]
      Just(a) -> a
      Nothing -> throw("unbound variable " ++ i.show)
    Sort(u) -> VSort(Succ(instantiate(u,s)))
    Const(n,us) -> neutral-type(g,local-eval(Const(n,us)),depth)
    App(f,x) ->
      val (dom,cod) = product-of(g,local-infer(f),depth)
      check(g,x,dom,env,types,depth,s)
      open-body(g,cod,suspend(g,x,env,s))
    Pi(a,b) ->
      val u = sort-of(g,local-infer(a),depth)
      val dom = local-eval(a)
      val cod = infer(g,b,Cons(memo(Local(depth,dom)),env),Cons(dom,types),depth+1,s)
      VSort(Imax(u,sort-of(g,cod,depth+1)))
    Lam(a,b) ->
      val _ = sort-of(g,local-infer(a),depth)
      val dom = local-eval(a)
      val cod = infer(g,b,Cons(memo(Local(depth,dom)),env),Cons(dom,types),depth+1,s)
      Product(memo(dom),Closure(quote(g,cod,depth+1),env,s))
    Let(a,x,b) ->
      val _ = sort-of(g,local-infer(a),depth)
      val dom = local-eval(a)
      check(g,x,dom,env,types,depth,s)
      infer(g,b,Cons(suspend(g,x,env,s),env),Cons(dom,types),depth+1,s)

fun quote(g : globals, v : value, depth : int) : <div,exn,effort> expr
  match v
    Natural(i,z,k) -> NatLit(i,z,k)
    Projected(n,i,r) -> Proj(n,i,quote(g,r,depth))
    Local(i,_) -> Bound(depth - i - 1)
    Global(n,us) -> Const(n,us)
    Applied(f,x) -> App(quote(g,f,depth),quote(g,x.force,depth))
    VSort(u) -> Sort(u)
    Lambda(a,b) -> Lam(quote(g,a.force,depth),quote(g,open-body(g,b,memo(Local(depth,a.force))),depth+1))
    Product(a,b) -> Pi(quote(g,a.force,depth),quote(g,open-body(g,b,memo(Local(depth,a.force))),depth+1))

pub fun declare(g : globals, n : int, d : decl, rhs : maybe<expr>, theorem : bool = False) : <div,exn> globals
  with unlimited
  val s = d.params.map(fn(i){ (i,Param(i)) })
  val universe = sort-of(g,infer(g,d.signature,[],[],0,s),0)
  if theorem && !equivalent(universe,Zero) then throw("theorem type must be a proposition")
  match rhs
    Just(e) ->
      check(g,e,evaluate(g,d.signature,[],s),[],[],0,s)
    Nothing -> ()
  g.put(n,d)

pub fun natural-family(g : globals, n : int, z : int, k : int) : <div,exn> bool
  val d = g.fetch(n)
  match (d.role,d.signature,g.fetch(z).signature,g.fetch(k).signature)
    (Family(0,[c,s],0),Sort(u),Const(t,[]),Pi(Const(t1,[]),Const(t2,[]))) ->
      d.params.is-empty && c==z && s==k && t==n && t1==n && t2==n && equivalent(u,Succ(Zero))
    _ -> False

// Universe of each binder domain in its own dependent context.
pub fun binder-sorts(g : globals, d : decl) : <div,exn> list<level>
  with unlimited
  val s = d.params.map(fn(n){ (n,Param(n)) })
  fun go(e : expr, env : list<suspension>, types : list<value>, depth : int) : <div,exn,effort> list<level>
    match e
      Pi(a,b) ->
        val u = sort-of(g,infer(g,a,env,types,depth,s),depth)
        val dom = evaluate(g,a,env,s)
        Cons(u,go(b,Cons(memo(Local(depth,dom)),env),Cons(dom,types),depth+1))
      _ -> []
  go(d.signature,[],[],0)

pub fun checked-equivalent(g : globals, params : list<int>, l : expr, r : expr) : <div,exn> bool
  with unlimited
  val s = params.map(fn(n){ (n,Param(n)) })
  equate(g,infer(g,l,[],[],0,s),infer(g,r,[],[],0,s),0) &&
    equate(g,evaluate(g,l,[],s),evaluate(g,r,[],s),0)

fun describe(g : globals,v : value, fuel : int,depth : int) : <div,exn,effort> string
  if fuel<=0 then "…" else match v
    VSort(_) -> "Sort"
    Local(i,_) -> "#" ++ i.show
    Natural(n,_,_) -> n.show
    Global(n,_) -> "@" ++ n.show
    Applied(f,x) -> "(" ++ describe(g,f,fuel - 1,depth) ++ " " ++ describe(g,x.force,fuel - 1,depth) ++ ")"
    Product(a,b) -> "(Pi " ++ describe(g,a.force,fuel - 1,depth) ++ " " ++ describe(g,open-body(g,b,memo(Local(depth,a.force))),fuel - 1,depth+1) ++ ")"
    Lambda(_,_) -> "lambda"
    Projected(n,i,r) -> describe(g,r,fuel - 1,depth) ++ "." ++ n.show ++ "[" ++ i.show ++ "]"

pub fun inferred-expression(g : globals, e : expr, params : list<int>) : <div,exn> expr
  with unlimited
  val s = params.map(fn(n){ (n,Param(n)) })
  quote(g,infer(g,e,[],[],0,s),0)

pub fun telescope-level(g : globals, d : decl) : <div,exn> level
  with unlimited
  val s = d.params.map(fn(i){(i,Param(i))})
  fun go(v : value, depth : int) : <div,exn,effort> level
    match whnf(g,v,depth)
      Product(a,b) -> go(open-body(g,b,memo(Local(depth,a.force))),depth+1)
      VSort(u) -> u
      _ -> throw("inductive result must be a sort")
  go(evaluate(g,d.signature,[],s),0)
