module shortcuts

import nbe
import syntax
import strategy
import table
import universe

// Recursive premises of the application rules, supplied by the kernel.
pub struct judgments
  product-of : (globals,value,int) -> <div,exn,search> (value,closure)
  neutral-type : (globals,value,int) -> <div,exn,search> value
  identical-head : (globals,value,value,int) -> <div,exn,search> bool
  same-at : (globals,value,suspension,suspension,int) -> <div,exn,search> bool
  infer : (globals,expr,list<suspension>,list<value>,int,substitution) -> <div,exn,search> value
  check : (globals,expr,value,list<suspension>,list<value>,int,substitution) -> <div,exn,search> ()

fun head-of(v : value) : value
  match v
    Applied(f,_) -> head-of(f)
    _ -> v

// rec base (λ k ih. succ ih) n = succ^n(base). The checked recursor
// supplies the two computation rules. Literal identities tie both integers
// and the step constructor to that same inductive family.
fun literal-fold(normalize : value -> <div,exn,search> value, preamble : int, indices : int, rules : list<rule>,
                 args : list<suspension>) : <div,exn,search> maybe<value>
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
            as-natural(normalize,base.force,z,k).map(fn(b){Natural(b+count,z,k)})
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

fun native-arithmetic(normalize : value -> <div,exn,search> value, op : string, z : int, k : int, yes : int, no : int,
                      args : list<suspension>) : <div,exn,search> maybe<value>
  match args
    [x,y] -> match (as-natural(normalize,x.force,z,k),as-natural(normalize,y.force,z,k))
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

fun as-natural(normalize : value -> <div,exn,search> value, v : value,z : int,k : int) : <div,exn,search> maybe<int>
  fun go(x : value, acc : int) : <div,exn,search> maybe<int>
    val w = normalize(x)
    match w
      Natural(i,c,d) | c==z && d==k -> Just(i+acc)
      Global(c,[]) | c==z -> Just(acc)
      Applied(Global(c,[]),a) | c==k -> go(a.force,acc+1)
      _ -> Nothing
  go(v,0)

pub fun head-step(d : decl, args : list<suspension>, normalize : value -> <div,exn,search> value) : <div,exn,search> maybe<value>
  match d.role
    Forward(_,target) | !args.is-empty ->
      Just(args.foldl(Global(target,[]),fn(f,x){apply-value(f,x)}))
    Arithmetic(op,z,k,yes,no) -> native-arithmetic(normalize,op,z,k,yes,no,args)
    Eliminator(p,i,rs,_,_) -> literal-fold(normalize,p,i,rs,args)
    _ -> Nothing

pub fun in-whnf(v : value) : maybe<value>
  match v
    VSort(_) -> Just(v)
    Product(_,_) -> Just(v)
    Lambda(_,_) -> Just(v)
    Natural(_,_,_) -> Just(v)
    Local(_,_) -> Just(v)
    _ -> Nothing

pub fun field-parameter(g : globals, ctor : int, p : int, field : int, args : list<suspension>, from-prop : bool) : <div,exn,search> maybe<value>
  if from-prop then return Nothing
  fun at(t : expr, remaining : int) : <div,exn,search> maybe<value>
    match t
      Pi(Bound(j),_) | remaining==0 && j>=field && j<field+p ->
        args[p+field - 1 - j].map(fn(x){x.force})
      Pi(_,b) | remaining>0 -> at(b,remaining - 1)
      _ -> Nothing
  at(g.fetch(ctor).signature,p+field)

pub fun proposition-sort(g : globals, a : value) : <div,exn,search> maybe<bool>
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
        Just(u) -> Just(equivalent(instantiate(u,instance-of(d,us)),Zero))
        Nothing -> Nothing
    _ -> Nothing

// A shallow structural comparison avoids computing dependent argument types
// when two applications already have the same arguments.
fun same-value(l : value, r : value, fuel : int) : <div,exn,search> bool
  if fuel<=0 then return False
  match (l,r)
    (Local(a,_),Local(b,_)) -> a==b
    (Natural(i,z,k),Natural(j,w,h)) -> z==w && k==h && i==j
    (VSort(a),VSort(b)) -> equivalent(a,b)
    (Global(a,us),Global(b,vs)) -> a==b && us.length==vs.length && us.zip(vs).all(fn((u,v)){equivalent(u,v)})
    (Projected(n,i,x),Projected(m,j,y)) -> n==m && i==j && same-value(x,y,fuel - 1)
    (Applied(f,x),Applied(h,y)) -> same-value(f,h,fuel - 1) && same-value(x.force,y.force,fuel - 1)
    _ -> False

pub fun shallow-match(l : value, r : value) : <div,exn,search> bool
  same-value(l,r,8)

// Walk the dependent telescope once. After each successful argument comparison
// the left argument instantiates the domain of the next one.
pub fun same-spine(ops : judgments, g : globals, l : value, r : value, depth : int) : <div,exn,search> bool
  val Judgments(product-of,neutral-type,identical-head,same-at,_,_) = ops
  val (f,xs) = spine(l)
  val (h,ys) = spine(r)
  if xs.length != ys.length || !identical-head(g,f,h,depth) then return False
  fun walk(ty : value, left : list<suspension>, right : list<suspension>) : <div,exn,search> bool
    match (left,right)
      (Cons(x,xt),Cons(y,yt)) ->
        val (dom,cod) = product-of(g,ty,depth)
        same-at(g,dom,x,y,depth) && (xt.is-empty || walk(open-body(cod,x),xt,yt))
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
    probe(8192){same-iteration(iter-value(g,x),iter-value(g,y))}

// Recognize a (possibly nested) record rebuilt entirely from projections of
// the same neutral. Each constructor supplies the owner and arity of its fields.
fun rebuilt-record(g : globals, record : value, copy : value) : <div,exn,search> bool
  fun same-path(l : value, r : value) : div bool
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
    (Local(_,_),Applied(_,_)) -> probe(8192){fields-match(record,copy)}
    (Projected(_,_,_),Applied(_,_)) -> probe(8192){fields-match(record,copy)}
    _ -> False

pub fun arguments-agree(g : globals, x : value, y : value) : <div,exn,search> bool
  rebuilt-record(g,x,y) || rebuilt-record(g,y,x) || iterators-agree(g,x,y)

pub fun priority(g : globals, v : value, projections : bool) : <div,exn,search> int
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

pub fun values-agree(l : value, r : value) : <div,exn,search> bool
  shallow-match(l,r) || literal-chain(l,r)

// A bounded syntactic witness for common closed domains. Other shapes use
// the usual argument check. Universe arguments are compared structurally.
fun same-domain(l : expr, r : expr, fuel : int) : div bool
  if fuel<=0 then return False
  match (l,r)
    (Const(n,us),Const(m,vs)) ->
      n==m && us.length==vs.length && us.zip(vs).all(fn((u,v)){same-level(u,v)})
    (App(f,x),App(h,y)) -> same-domain(f,h,fuel - 1) && same-domain(x,y,fuel - 1)
    (NatLit(i,z,k),NatLit(j,a,b)) -> i==j && z==a && k==b
    (Sort(u),Sort(v)) -> same-level(u,v)
    _ -> False

// Read a global's checked telescope in one pass. A monomorphic constant
// with the very same domain expression already has the required closed type.
pub fun infer-application(ops : judgments, g : globals, e : expr, env : list<suspension>, types : list<value>,
                     depth : int, s : substitution) : <div,exn,search> value
  val Judgments(product-of,_,_,_,infer,check) = ops
  fun gather(t : expr, args : list<expr>) : (expr,list<expr>)
    match t
      App(f,x) -> gather(f,Cons(x,args))
      _ -> (t,args)
  fun apply-type(ty : value, xs : list<expr>) : <div,exn,search> value
    xs.foldl(ty,fn(t,x){
      val (domain,body) = product-of(g,t,depth)
      check(g,x,domain,env,types,depth,s)
      open-body(body,suspend(x,env,s))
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
            arg.params.is-empty && same-domain(arg.signature,domain,8)
          _ -> False
      fun walk(t : expr, bound : list<suspension>, xs : list<expr>) : <div,exn,search> value
        match (t,xs)
          (Pi(domain,body),Cons(x,rest)) ->
            if !declared-at(x,domain) then check(g,x,evaluate(domain,bound,subst),env,types,depth,s)
            walk(body,Cons(suspend(x,env,s),bound),rest)
          _ -> apply-type(evaluate(t,bound,subst),xs)
      walk(d.signature,[],args)
    _ -> apply-type(infer(g,head,env,types,depth,s),args)

pub fun forwarding(g : globals, d : decl) : <div,exn> decl
  fun forward(rank,target)
    val dest = match g.fetch(target).role
      Forward(_,end) -> end
      _ -> target
    Decl(d.params,d.signature,d.definition,Forward(rank,dest))
  match (d.params,d.role,d.definition)
    (Nil,Definition(rank),Just(Lam(_,App(Const(target,[]),Bound(0))))) -> forward(rank,target)
    (Nil,Definition(rank),Just(Const(target,[]))) -> forward(rank,target)
    _ -> d
