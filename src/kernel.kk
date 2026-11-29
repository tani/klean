module kernel

import strategy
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
  Forward(height : int, target : int)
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
  Applied(f : value, x : delayed<<div,exn,search>,value>)
  Lambda(domain : delayed<<div,exn,search>,value>, body : closure)
  Product(domain : delayed<<div,exn,search>,value>, body : closure)

struct closure
  term : expr
  locals : list<delayed<<div,exn,search>,value>>
  universes : substitution

alias suspension = delayed<<div,exn,search>,value>

fun instance-of(d : decl, us : list<level>) : exn substitution
  if d.params.length != us.length then throw("wrong number of universe arguments")
  d.params.zip(us)

// Passing a variable preserves its original suspension. Wrapping it in a new
// delayed lookup at every beta step creates a chain of redundant thunks.
fun suspend(g : globals, e : expr, env : list<suspension>, s : substitution) : <div,exn,search> suspension
  match e
    Bound(i) -> env[i].unjust
    _ -> delay{evaluate(g,e,env,s)}

fun evaluate(g : globals, e : expr, env : list<suspension>, s : substitution) : <div,exn,search> value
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

fun open-body(g : globals, c : closure, arg : suspension) : <div,exn,search> value
  evaluate(g,c.term,Cons(arg,c.locals),c.universes)

fun apply-value(g : globals, f : value, x : suspension) : <div,exn,search> value
  match f
    Lambda(_,b) -> open-body(g,b,x)
    _ -> Applied(f,x)

fun spine(v : value, args : list<suspension> = [])
  match v
    Applied(f,x) -> spine(f,Cons(x,args))
    Natural(i,z,k) -> if i==0 then (Global(z,[]),args) else (Global(k,[]),Cons(memo(Natural(i - 1,z,k)),args))
    _ -> (v,args)

fun head-of(v : value) : value
  match v
    Applied(f,_) -> head-of(f)
    _ -> v

fun unfold(g : globals, v : value, depth : int) : <div,exn,search> maybe<value>
  checkpoint()
  val (h,args) = spine(v)
  match h
    Global(n,us) ->
      val d = g.fetch(n)
      fun applied(f,xs){ xs.foldl(f,fn(y,x){apply-value(g,y,x)}) }
      fun delta(){ d.definition.map(fn(body){ applied(evaluate(g,body,[],instance-of(d,us)),args) }) }
      match d.role
        Forward(_,target) | !args.is-empty ->
          implementation(delta,fn(){Just(applied(Global(target,[]),args))})
        Arithmetic(op,z,k,yes,no) ->
          fun fast()
            match native-arithmetic(g,op,z,k,yes,no,args,depth)
              Nothing -> delta()
              result -> result
          implementation(delta,fast)
        Quotient-elim(ctor,idx) -> match args[idx]
          Nothing -> Nothing
          Just(major) ->
            val (c,xs) = spine(whnf(g,major.force,depth))
            match (c,xs,args[3])
              (Global(cname,_),[_,_,rep],Just(f)) | cname==ctor -> Just(applied(f.force,Cons(rep,args.drop(idx+1))))
              _ -> Nothing
        Eliminator(preamble,indices,rules,k,structure) ->
          val folded = implementation(fn(){Nothing},fn(){literal-fold(g,preamble,indices,rules,args,depth)})
          match folded
            Just(result) -> return Just(result)
            Nothing -> ()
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
        _ -> delta()
    Projected(n,i,r) ->
      val (head,fields) = spine(whnf(g,r,depth))
      match (g.fetch(n).role,head)
        (Family(p,[ctor],0),Global(c,_)) | c==ctor ->
          fields[p+i].map(fn(x){ args.foldl(x.force,fn(f,y){apply-value(g,f,y)}) })
        _ -> Nothing
    _ -> Nothing

// rec base (λ k ih. succ ih) n = succ^n(base). The checked recursor
// supplies the two computation rules. Literal identities tie both integers
// and the step constructor to that same inductive family.
fun literal-fold(g : globals, preamble : int, indices : int, rules : list<rule>,
                 args : list<suspension>, depth : int) : <div,exn,search> maybe<value>
  match (rules,args)
    ([zero,succ],[_,base,step,major]) | preamble==3 && indices==0 && zero.fields==0 && succ.fields==1 ->
      val z = zero.constructor
      val k = succ.constructor
      val count = match major.force
        Natural(n,c,d) | c==z && d==k -> n
        Applied(Global(c,[]),x) | c==k -> match x.force
          Natural(n,a,b) | a==z && b==k -> n+1
          _ -> return Nothing
        _ -> return Nothing
      if count==0 then return Just(base.force)
      match step.force
        Lambda(_,cl) -> match cl.term
          Lam(_,App(Const(c,[]),Bound(0))) | c==k ->
            as-natural(g,base.force,z,k,depth).map(fn(b){Natural(b+count,z,k)})
          _ -> Nothing
        _ -> Nothing
    _ -> Nothing

// Balanced multiplication lets the bigint backend use Karatsuba for large
// squares as well as for products. Small powers use the runtime primitive.
fun natural-power(base : int, n : int) : div int
  if base<=1 || n<=128 then pow(base,n) else
    val half = natural-power(base,n / 2)
    val square = half*half
    if n.is-even then square else base*square

fun native-arithmetic(g : globals, op : string, z : int, k : int, yes : int, no : int,
                      args : list<suspension>, depth : int) : <div,exn,search> maybe<value>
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
        "pow" -> Just(Natural(natural-power(i,j),z,k))
        "beq" -> Just(Global(if i==j then yes else no,[]))
        "ble" -> Just(Global(if i<=j then yes else no,[]))
        _ -> Nothing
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

fun as-natural(g : globals, v : value,z : int,k : int,depth : int) : <div,exn,search> maybe<int>
  fun go(x : value, acc : int) : <div,exn,search> maybe<int>
    val w = whnf(g,x,depth)
    match w
      Natural(i,c,d) | c==z && d==k -> Just(i+acc)
      Global(c,[]) | c==z -> Just(acc)
      Applied(Global(c,[]),a) | c==k -> go(a.force,acc+1)
      _ -> Nothing
  go(v,0)

fun whnf(g : globals, v : value, depth : int) : <div,exn,search> value
  fun already-whnf()
    match v
      VSort(_) -> True
      Product(_,_) -> True
      Lambda(_,_) -> True
      Natural(_,_,_) -> True
      Local(_,_) -> True
      _ -> False
  if shortcut(already-whnf) then return v
  match unfold(g,v,depth)
    Nothing -> v
    Just(w) -> whnf(g,w,depth)

fun sort-of(g : globals, v : value, depth : int) : <div,exn,search> level
  match whnf(g,v,depth)
    VSort(u) -> u
    _ -> throw("expected a sort")

fun product-of(g : globals, v : value, depth : int) : <div,exn,search> (value,closure)
  match whnf(g,v,depth)
    Product(a,b) -> (a.force,b)
    _ -> throw("expected a dependent function type")

// Neutrals retain enough information to recover the domain of each argument.
// This lets conversion compare proofs at their known proposition.
fun neutral-type(g : globals, v : value, depth : int) : <div,exn,search> value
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

fun projection-type(g : globals, n : int, field : int, r : value, ty : value, depth : int, checking : bool) : <div,exn,search> value
  val (h,args) = spine(whnf(g,ty,depth))
  match (h,g.fetch(n).role)
    (Global(owner,us),Family(p,[ctor],0)) | owner == n && args.length == p ->
      val from-prop = checking && is-proposition(g,ty,depth)
      // A field whose domain is a parameter needs no reconstruction of the
      // preceding fields. Prop elimination still goes through the full check.
      fun parameter() : <div,exn,search> maybe<value>
        if from-prop then return Nothing
        fun at(t : expr, remaining : int) : <div,exn,search> maybe<value>
          match t
            Pi(Bound(j),_) | remaining==0 && j>=field && j<field+p ->
              args[p+field - 1 - j].map(fn(x){x.force})
            Pi(_,b) | remaining>0 -> at(b,remaining - 1)
            _ -> Nothing
        at(g.fetch(ctor).signature,p+field)
      match implementation(fn(){Nothing},parameter)
        Just(domain) -> return domain
        Nothing -> ()
      val start = args.foldl(neutral-type(g,Global(ctor,us),depth),fn(f,x){
        val (_,b) = product-of(g,f,depth)
        open-body(g,b,x)
      })
      fun walk(v : value, i : int) : <div,exn,search> value
        val (a,b) = product-of(g,v,depth)
        if i == field then
          if from-prop && !is-proposition(g,a,depth) then throw("projection out of Prop") else a
        else
          if from-prop && reads-binder(b.term,0) && !is-proposition(g,a,depth) then throw("dependent projection out of Prop")
          walk(open-body(g,b,memo(Projected(n,i,r))),i+1)
      walk(start,0)
    _ -> throw("invalid structure projection")

fun is-proposition(g : globals, a : value, depth : int) : <div,exn,search> bool
  fun by-rule()
    match a
      VSort(_) -> False
      Product(dom,b) -> is-proposition(g,open-body(g,b,memo(Local(depth,dom.force))),depth+1)
      Lambda(_,_) -> False
      _ -> match whnf(g,neutral-type(g,a,depth),depth)
        VSort(u) -> equivalent(u,Zero)
        _ -> False
  fun fast()
    // A telescope ending in Sort u has that universe after saturation,
    // independently of the values used to instantiate its term binders.
    fun result-sort(e : expr, args : list<suspension>) : div maybe<level>
      match (e,args)
        (Pi(_,body),Cons(_,rest)) -> result-sort(body,rest)
        (Sort(u),Nil) -> Just(u)
        _ -> Nothing
    val (h,args) = spine(a)
    match h
      Global(n,us) ->
        val d = g.fetch(n)
        match result-sort(d.signature,args)
          Just(u) -> equivalent(instantiate(u,instance-of(d,us)),Zero)
          Nothing -> by-rule()
      _ -> by-rule()
  implementation(by-rule,fast)

fun peel(i : int,z : int,k : int)
  if i==0 then Global(z,[]) else Applied(Global(k,[]),memo(Natural(i - 1,z,k)))

// A shallow structural comparison avoids computing dependent argument types
// when two applications already have the same arguments.
fun same-value(l : value, r : value, fuel : int) : <div,exn,search> bool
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

fun identical-head(g : globals, l : value, r : value, depth : int) : <div,exn,search> bool
  if shared(l,r) then return True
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
      fun by-rule()
        if !identical-head(g,f,h,depth) then False else
          val (dom,_) = product-of(g,neutral-type(g,f,depth),depth)
          same-at(g,dom,x,y,depth)
      implementation(by-rule,fn(){same-spine(g,l,r,depth)})
    (Product(a,b),Product(c,d)) ->
      val x = memo(Local(depth,a.force))
      convert(g,a.force,c.force,depth) && convert(g,open-body(g,b,x),open-body(g,d,x),depth+1)
    (Lambda(a,b),Lambda(_,d)) ->
      val x = memo(Local(depth,a.force))
      convert(g,open-body(g,b,x),open-body(g,d,x),depth+1)
    _ -> False

// Walk the dependent telescope once. After each successful argument comparison
// the left argument instantiates the domain of the next one.
fun same-spine(g : globals, l : value, r : value, depth : int) : <div,exn,search> bool
  val (f,xs) = spine(l)
  val (h,ys) = spine(r)
  if xs.length != ys.length || !identical-head(g,f,h,depth) then return False
  fun walk(ty : value, left : list<suspension>, right : list<suspension>) : <div,exn,search> bool
    match (left,right)
      (Cons(x,xt),Cons(y,yt)) ->
        val (dom,cod) = product-of(g,ty,depth)
        same-at(g,dom,x,y,depth) && (xt.is-empty || walk(open-body(g,cod,x),xt,yt))
      _ -> True
  walk(neutral-type(g,f,depth),xs,ys)

// A sufficient beta-delta equality test for higher-order applications.
// Times(n,f) denotes λx. f^n x, Run(n,f,x) denotes f^n x. Unknown cannot
// establish equality. All thunks created by the probe are local to it.
type iteration
  Atom(v : value)
  Function(body : expr, env : list<iter-arg>, s : substitution)
  Times(n : int, f : iteration)
  Run(n : int, f : iteration, x : iter-arg)
  Unknown

alias iter-arg = delayed<<div,exn,search>,iteration>

fun times(n : int, f : iteration) : iteration
  match f
    Times(m,h) -> if n*m > 1000000000 then Unknown else Times(n*m,h)
    _ -> if n==1 then f else Times(n,f)

fun repeat-apply(g : globals, n : int, f : iteration, x : iter-arg) : <div,exn,search> iteration
  checkpoint()
  match f
    Times(m,h) -> repeat-apply(g,n*m,h,x)
    Function(body,env,s) ->
      if n>128 then return Unknown
      val arg = if n==1 then x else delay{repeat-apply(g,n - 1,f,x)}
      iter-eval(g,body,Cons(arg,env),s)
    Unknown -> Unknown
    _ -> Run(n,f,x)

fun iter-lambda(body : expr, env : list<iter-arg>, s : substitution) : <div,exn,search> iteration
  // λx. f (... (f x)) for a captured f. The indices are relative to x.
  fun count(e : expr, j : int, n : int) : div int
    match e
      App(Bound(i),rest) | i==j -> count(rest,j,n+1)
      Bound(0) -> n
      _ -> 0
  match body
    App(Bound(j),rest) | j>0 ->
      val n = count(rest,j,1)
      if n>0 then return times(n,env[j - 1].unjust.force)
    _ -> ()
  Function(body,env,s)

fun iter-global(g : globals, n : int, us : list<level>) : <div,exn,search> iteration
  val d = g.fetch(n)
  match (d.role,d.definition)
    (Definition(_),Just(body)) -> iter-eval(g,body,[],instance-of(d,us))
    _ -> Atom(Global(n,us))

fun iter-eval(g : globals, e : expr, env : list<iter-arg>, s : substitution) : <div,exn,search> iteration
  checkpoint()
  match e
    Bound(i) -> env[i].unjust.force
    Const(n,us) -> iter-global(g,n,us.map(fn(u){instantiate(u,s)}))
    App(f,x) -> repeat-apply(g,1,iter-eval(g,f,env,s),delay{iter-eval(g,x,env,s)})
    Lam(_,body) -> iter-lambda(body,env,s)
    Let(_,x,b) -> iter-eval(g,b,Cons(delay{iter-eval(g,x,env,s)},env),s)
    _ -> Unknown

fun iter-value(g : globals, v : value) : <div,exn,search> iteration
  checkpoint()
  match v
    Global(n,us) -> iter-global(g,n,us)
    Applied(f,x) -> repeat-apply(g,1,iter-value(g,f),delay{iter-value(g,x.force)})
    Lambda(_,b) -> iter-lambda(b.term,b.locals.map(fn(x){delay{iter-value(g,x.force)}}),b.universes)
    Local(_,_) -> Atom(v)
    _ -> Unknown

fun same-iteration(l : iteration, r : iteration) : <div,exn,search> bool
  checkpoint()
  match (l,r)
    (Atom(x),Atom(y)) -> same-value(x,y,1)
    (Run(n,f,x),Run(m,h,y)) ->
      if !same-iteration(f,h) then False
      elif n==m then same-iteration(x.force,y.force)
      elif n>m then same-iteration(Run(n - m,f,x),y.force)
      else same-iteration(x.force,Run(m - n,h,y))
    _ -> False

fun iterators-agree(g : globals, x : value, y : value) : <div,exn,search> bool
  // Saturated higher-order definitions are candidates. Ordinary first-order
  // delta towers and primitive recursors use the usual conversion path.
  fun higher-order(v : value) : <div,exn> bool
    match v
      Applied(Applied(_,_),_) -> match head-of(v)
        Global(n,_) -> match g.fetch(n).definition
          Just(Lam(Pi(_,_),Lam(_,_))) -> True
          Just(Lam(Const(t,_),Lam(_,_))) -> match g.fetch(t).definition
            Just(Pi(_,_)) -> True
            _ -> False
          _ -> False
        _ -> False
      _ -> False
  higher-order(x) && higher-order(y) &&
    probe(8192,fn(){same-iteration(iter-value(g,x),iter-value(g,y))})

// Recognize a (possibly nested) record rebuilt entirely from projections of
// the same neutral. Each constructor supplies the owner and arity of its fields.
fun rebuilt-record(g : globals, record : value, copy : value) : <div,exn,search> bool
  fun same-path(l : value, r : value) : div bool
    if unsafe-ptr-eq(l,r) then return True
    match (l,r)
      (Projected(n,i,x),Projected(m,j,y)) -> n==m && i==j && same-path(x,y)
      (Local(i,_),Local(j,_)) -> i==j
      _ -> False
  fun fields-match(r : value, v : value) : <div,exn,search> bool
    checkpoint()
    match (r,v)
      (Projected(_,_,_),Projected(_,_,_)) -> same-path(r,v)
      (Local(i,_),Local(j,_)) -> i==j
      _ ->
        val (h,args) = spine(v)
        match h
          Global(c,_) -> match g.fetch(c).role
            Structure-ctor(owner,k) | k>0 -> match g.fetch(owner).role
              Family(p,[ctor],0) | ctor==c && args.length==p+k ->
                fun walk(xs : list<suspension>, i : int) : <div,exn,search> bool
                  match xs
                    Nil -> True
                    Cons(x,rest) -> fields-match(Projected(owner,i,r),x.force) && walk(rest,i+1)
                walk(args.drop(p),0)
              _ -> False
            _ -> False
          _ -> False
  match (record,copy)
    (Local(_,_),Applied(_,_)) -> probe(8192,fn(){fields-match(record,copy)})
    (Projected(_,_,_),Applied(_,_)) -> probe(8192,fn(){fields-match(record,copy)})
    _ -> False

fun same-at(g : globals, ty : value, x : suspension, y : suspension, depth : int) : <div,exn,search> bool
  if shared(x,y) || is-proposition(g,ty,depth) then True
  elif shortcut(fn(){rebuilt-record(g,x.force,y.force) || rebuilt-record(g,y.force,x.force) ||
                      iterators-agree(g,x.force,y.force)}) then True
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

fun priority(g : globals, v : value, projections : bool) : <div,exn,search> int
  match head-of(v)
    Global(n,_) -> match g.fetch(n).role
      Definition(rank) -> rank
      Forward(rank,_) -> rank
      _ -> 0
    Projected(_,_,_) -> if projections then 4294967297 else 0
    _ -> 0

// Compare a constructor chain with a literal without recovering a function
// type at each succ. A neutral tail can still reduce in ordinary conversion.
fun literal-chain(l : value, r : value) : <div,exn,search> bool
  fun walk(n : int, z : int, k : int, v : value) : <div,exn,search> bool
    match v
      Applied(Global(c,[]),x) | c==k && n>0 -> walk(n - 1,z,k,x.force)
      Global(c,[]) -> c==z && n==0
      Natural(i,a,b) -> z==a && k==b && n==i
      _ -> False
  match (l,r)
    (Natural(n,z,k),Applied(Global(c,[]),x)) | c==k && n>0 -> walk(n - 1,z,k,x.force)
    (Applied(Global(c,[]),x),Natural(n,z,k)) | c==k && n>0 -> walk(n - 1,z,k,x.force)
    _ -> False

fun convert(g : globals, l : value, r : value, depth : int) : <div,exn,search> bool
  checkpoint()
  if shallow(fn(fuel){same-value(l,r,fuel)}) || shortcut(fn(){literal-chain(l,r)}) then return True
  if identical-head(g,l,r,depth) then return True
  match unfold-pair(l,r,fn(v,p){priority(g,v,p)},fn(v){unfold(g,v,depth)})
    Just((x,y)) -> convert(g,x,y,depth)
    Nothing -> match (l,r)
      (Lambda(a,b),_) ->
        val x = memo(Local(depth,a.force))
        convert(g,open-body(g,b,x),apply-value(g,r,x),depth+1)
      (_,Lambda(a,b)) ->
        val x = memo(Local(depth,a.force))
        convert(g,apply-value(g,l,x),open-body(g,b,x),depth+1)
      _ -> False

fun equate(g : globals, l : value, r : value, depth : int) : <div,exn,search> bool
  shallow(fn(fuel){same-value(l,r,fuel)}) || conversion{convert(g,l,r,depth)}

// Checking a lambda against a known product avoids quoting its inferred
// codomain, and makes the scope of its fresh neutral explicit.
fun check(g : globals, e : expr, expected : value, env : list<suspension>, types : list<value>, depth : int, s : substitution) : <div,exn,search> ()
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

fun infer(g : globals, e : expr, env : list<suspension>, types : list<value>, depth : int, s : substitution) : <div,exn,search> value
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
      fun by-rule()
        val (dom,cod) = product-of(g,local-infer(f),depth)
        check(g,x,dom,env,types,depth,s)
        open-body(g,cod,suspend(g,x,env,s))
      implementation(by-rule,fn(){infer-application(g,e,env,types,depth,s)})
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

// Read a global's checked telescope in one pass. A monomorphic constant
// with the very same domain expression already has the required closed type.
fun infer-application(g : globals, e : expr, env : list<suspension>, types : list<value>,
                     depth : int, s : substitution) : <div,exn,search> value
  fun gather(t : expr, args : list<expr>) : (expr,list<expr>)
    match t
      App(f,x) -> gather(f,Cons(x,args))
      _ -> (t,args)
  fun apply-type(ty : value, xs : list<expr>) : <div,exn,search> value
    xs.foldl(ty,fn(t,x){
      val (domain,body) = product-of(g,t,depth)
      check(g,x,domain,env,types,depth,s)
      open-body(g,body,suspend(g,x,env,s))
    })
  val (head,args) = gather(e,[])
  match head
    Const(n,us) ->
      val d = g.fetch(n)
      val subst = instance-of(d,us.map(fn(u){instantiate(u,s)}))
      fun declared-at(x : expr, domain : expr) : <div,exn> bool
        match x
          Const(c,[]) ->
            val arg = g.fetch(c)
            arg.params.is-empty && unsafe-ptr-eq(arg.signature,domain)
          _ -> False
      fun walk(t : expr, bound : list<suspension>, xs : list<expr>) : <div,exn,search> value
        match (t,xs)
          (Pi(domain,body),Cons(x,rest)) ->
            if !declared-at(x,domain) then check(g,x,evaluate(g,domain,bound,subst),env,types,depth,s)
            walk(body,Cons(suspend(g,x,env,s),bound),rest)
          _ -> apply-type(evaluate(g,t,bound,subst),xs)
      walk(d.signature,[],args)
    _ -> apply-type(infer(g,head,env,types,depth,s),args)

fun quote(g : globals, v : value, depth : int) : <div,exn,search> expr
  match v
    Natural(i,z,k) -> NatLit(i,z,k)
    Projected(n,i,r) -> Proj(n,i,quote(g,r,depth))
    Local(i,_) -> Bound(depth - i - 1)
    Global(n,us) -> Const(n,us)
    Applied(f,x) -> App(quote(g,f,depth),quote(g,x.force,depth))
    VSort(u) -> Sort(u)
    Lambda(a,b) -> Lam(quote(g,a.force,depth),quote(g,open-body(g,b,memo(Local(depth,a.force))),depth+1))
    Product(a,b) -> Pi(quote(g,a.force,depth),quote(g,open-body(g,b,memo(Local(depth,a.force))),depth+1))

pub fun declare(g : globals, n : int, d : decl, rhs : maybe<expr>, theorem : bool = False) : <div,exn,search> globals
  val s = d.params.map(fn(i){ (i,Param(i)) })
  val universe = sort-of(g,infer(g,d.signature,[],[],0,s),0)
  if theorem && !equivalent(universe,Zero) then throw("theorem type must be a proposition")
  match rhs
    Just(e) ->
      check(g,e,evaluate(g,d.signature,[],s),[],[],0,s)
    Nothing -> ()
  fun forwarding()
    fun forward(rank,target)
      val dest = match g.fetch(target).role
        Forward(_,end) -> end
        _ -> target
      Decl(d.params,d.signature,d.definition,Forward(rank,dest))
    match (d.params,d.role,d.definition)
      (Nil,Definition(rank),Just(Lam(_,App(Const(target,[]),Bound(0))))) -> forward(rank,target)
      (Nil,Definition(rank),Just(Const(target,[]))) -> forward(rank,target)
      _ -> d
  g.put(n,implementation(fn(){d},forwarding))

pub fun natural-family(g : globals, n : int, z : int, k : int) : <div,exn,search> bool
  val d = g.fetch(n)
  match (d.role,d.signature,g.fetch(z).signature,g.fetch(k).signature)
    (Family(0,[c,s],0),Sort(u),Const(t,[]),Pi(Const(t1,[]),Const(t2,[]))) ->
      d.params.is-empty && c==z && s==k && t==n && t1==n && t2==n && equivalent(u,Succ(Zero))
    _ -> False

// Universe of each binder domain in its own dependent context.
pub fun binder-sorts(g : globals, d : decl) : <div,exn,search> list<level>
  val s = d.params.map(fn(n){ (n,Param(n)) })
  fun go(e : expr, env : list<suspension>, types : list<value>, depth : int) : <div,exn,search> list<level>
    match e
      Pi(a,b) ->
        val u = sort-of(g,infer(g,a,env,types,depth,s),depth)
        val dom = evaluate(g,a,env,s)
        Cons(u,go(b,Cons(memo(Local(depth,dom)),env),Cons(dom,types),depth+1))
      _ -> []
  go(d.signature,[],[],0)

pub fun checked-equivalent(g : globals, params : list<int>, l : expr, r : expr) : <div,exn,search> bool
  val s = params.map(fn(n){ (n,Param(n)) })
  equate(g,infer(g,l,[],[],0,s),infer(g,r,[],[],0,s),0) &&
    equate(g,evaluate(g,l,[],s),evaluate(g,r,[],s),0)

fun describe(g : globals,v : value, fuel : int,depth : int) : <div,exn,search> string
  if fuel<=0 then "…" else match v
    VSort(_) -> "Sort"
    Local(i,_) -> "#" ++ i.show
    Natural(n,_,_) -> n.show
    Global(n,_) -> "@" ++ n.show
    Applied(f,x) -> "(" ++ describe(g,f,fuel - 1,depth) ++ " " ++ describe(g,x.force,fuel - 1,depth) ++ ")"
    Product(a,b) -> "(Pi " ++ describe(g,a.force,fuel - 1,depth) ++ " " ++ describe(g,open-body(g,b,memo(Local(depth,a.force))),fuel - 1,depth+1) ++ ")"
    Lambda(_,_) -> "lambda"
    Projected(n,i,r) -> describe(g,r,fuel - 1,depth) ++ "." ++ n.show ++ "[" ++ i.show ++ "]"

pub fun inferred-expression(g : globals, e : expr, params : list<int>) : <div,exn,search> expr
  val s = params.map(fn(n){ (n,Param(n)) })
  quote(g,infer(g,e,[],[],0,s),0)

pub fun telescope-level(g : globals, d : decl) : <div,exn,search> level
  val s = d.params.map(fn(i){(i,Param(i))})
  fun go(v : value, depth : int) : <div,exn,search> level
    match whnf(g,v,depth)
      Product(a,b) -> go(open-body(g,b,memo(Local(depth,a.force))),depth+1)
      VSort(u) -> u
      _ -> throw("inductive result must be a sort")
  go(evaluate(g,d.signature,[],s),0)
