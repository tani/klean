module shortcuts

import nbe
import syntax
import strategy
import table
import universe
import std/num/int64

pub struct checked-theorem
  params : list<int>
  type-id : int
  proof-id : int

pub alias theorem-dictionary = table<checked-theorem>

// In an append-only archive, expression IDs refer to the same terms
// throughout the run. Reuse a theorem only with the same type, proof and
// universe parameters. A proof written at another type goes through checking.
pub fun known-theorem(^checked : theorem-dictionary, key : checked-theorem) : div bool
  match checked.probe(key.proof-id)
    Just(prior) -> prior.type-id==key.type-id && prior.params==key.params
    Nothing -> False

pub fun remember-theorem(checked : theorem-dictionary, key : checked-theorem) : <div,exn> theorem-dictionary
  match checked.probe(key.proof-id)
    Just(_) -> checked
    Nothing -> checked.put(key.proof-id,key)

// Recursive premises of the application rules, supplied by the kernel.
pub struct judgments
  product-of : (globals,value,int) -> <div,exn,search> (value,closure)
  neutral-type : (globals,value,int) -> <div,exn,search> value
  identical-head : (globals,value,value,int) -> <div,exn,search> bool
  same-at : (globals,value,suspension,suspension,int) -> <div,exn,search> bool
// Each declaration fixes the globals and universe substitution. For an
// open application, also keep the context in which its type was inferred.
pub struct typed-instance
  term : int
  binder-depth : int
  locals : list<suspension>
  result : value

val type-cache-capacity = 512

pub effect declaration-typing
  fun recent-type(id : int) : maybe<typed-instance>
  fun save-instance(item : typed-instance) : ()
  fun lookup-closed-type(id : int) : maybe<value>
  fun store-closed-type(id : int, ty : value) : ()

pub fun declaration-typing-scope(action : () -> <declaration-typing,div,exn,search> a) : <div,exn,search> a
  var types : table<value> := Empty
  var open-types : vector<maybe<typed-instance>> := empty()
  with handler<declaration-typing>
    fun recent-type(id)
      if open-types.length==0 then Nothing else open-types[id % type-cache-capacity]
    fun save-instance(item)
      if open-types.length==0 then open-types := vector(type-cache-capacity,Nothing)
      open-types[item.term % type-cache-capacity] := Just(item)
    fun lookup-closed-type(id) types.probe(id)
    fun store-closed-type(id,ty) { types := types.put(id,ty) }
  action()

pub effect typing
  fun lookup-type(id : int) : maybe<value>
  fun store-type(id : int, ty : value) : ()

pub fun typing-scope(action : () -> <typing,declaration-typing,div,exn,search> a) : <declaration-typing,div,exn,search> a
  var types : table<value> := Empty
  with handler<typing>
    fun lookup-type(id) types.probe(id)
    fun store-type(id,ty) { types := types.put(id,ty) }
  action()

pub fun shared-type(id : int, closed : bool, rule : () -> <typing,declaration-typing,div,exn,search> value) : <typing,declaration-typing,div,exn,search> value
  with implementation
    if id<0 then return rule()
    val cached = if closed then lookup-closed-type(id) else lookup-type(id)
    match cached
      Just(ty) -> ty
      Nothing ->
        val ty = rule()
        if closed then store-closed-type(id,ty) else store-type(id,ty)
        ty
  rule()

// Locals at equal levels in different typing contexts can have different
// types. Require their annotations to agree recursively, including the
// types of any older locals reached from a dependent annotation. The search
// handler bounds the whole traversal, including nested environments.
fun typed-shape(^a : value, ^b : value) : <div,search> bool
  checkpoint()
  match (a,b)
    (VSort(u),VSort(v)) -> same-level(u,v)
    (Global(n,us),Global(m,vs)) -> n==m && same-levels(us,vs)
    (Local(i,t),Local(j,s)) -> i==j && typed-shape(t,s)
    (Product(c),Product(e)) -> typed-closure(c,e)
    (Lambda(c),Lambda(e)) -> typed-closure(c,e)
    (Natural(i,z,k),Natural(j,w,h)) -> i==j && z==w && k==h
    (Projected(n,i,x),Projected(m,j,y)) -> n==m && i==j && typed-shape(x,y)
    (Applied(f,x),Applied(h,y)) -> typed-shape(f,h) && typed-argument(x,y)
    _ -> False

fun typed-closure(c : closure, d : closure) : <div,search> bool
  if c.source<0 || c.source!=d.source then return False
  // Only the body has an additional bound variable.
  val dom = free-slots(c.annotation,4)
  val body = free-slots(c.term,4)
  !dom.is-neg && !body.is-neg && same-substitution(c.universes,d.universes) &&
    same-free-locals(c.locals,d.locals,dom.or(body.shr(1)))

fun typed-argument(^x : suspension, ^y : suspension) : <div,search> bool
  match (x,y)
    (Ready(a),Ready(b)) -> typed-shape(a,b)
    (From-application(i,slots,ls,us,_),From-application(j,_,rs,vs,_)) | i==j ->
      checkpoint()
      same-substitution(us,vs) && same-free-locals(ls,rs,slots)
    _ -> False

fun same-free-locals(^xs : list<suspension>, ^ys : list<suspension>, slots : int64) : <div,search> bool
  if slots==0.int64 then return True
  match (xs,ys)
    (Cons(x,xt),Cons(y,yt)) ->
      (slots.and(1.int64)==0.int64 || typed-argument(x,y)) && same-free-locals(xt,yt,slots.shr(1))
    _ -> False

pub fun shared-open-type(id : int, slots : int64, env : list<suspension>, depth : int,
                         rule : () -> <typing,declaration-typing,div,exn,search> value) : <typing,declaration-typing,div,exn,search> value
  with implementation
    if id<0 || slots<=0.int64 then return rule()
    match recent-type(id)
      Just(item) | item.term==id && item.binder-depth==depth ->
        if probe(49,fn(){same-free-locals(env,item.locals,slots)}) then return item.result
      _ -> ()
    val result = rule()
    save-instance(Typed-instance(id,depth,env,result))
    result
  rule()

// A nonnegative mask is exact. Return an unknown mask for a large index
// or syntax deeper than the traversal budget.
fun free-slots(t : expr, fuel : int) : div int64
  val unknown = (-1).int64
  if fuel<=0 then return unknown
  fun merge(a : int64, b : int64)
    if a.is-neg || b.is-neg then unknown else a.or(b)
  fun under(e)
    val slots = free-slots(e,fuel - 1)
    if slots.is-neg then unknown else slots.shr(1)
  match t
    Bound(i) -> if i>=0 && i<63 then (1.int64).shl(i) else unknown
    App(_,_,_,slots) -> slots
    Proj(_,_,r) -> free-slots(r,fuel - 1)
    Pi(a,b,_) -> merge(free-slots(a,fuel - 1),under(b))
    Lam(a,b,_) -> merge(free-slots(a,fuel - 1),under(b))
    Let(a,r,b) -> merge(merge(free-slots(a,fuel - 1),free-slots(r,fuel - 1)),under(b))
    _ -> 0.int64

pub fun export-application(f : expr, x : expr, id : int) : div expr
  val left = free-slots(f,5)
  val right = free-slots(x,5)
  App(f,x,id,if left.is-neg || right.is-neg then (-1).int64 else left.or(right))

// Beta reduction never inspects the domain of a lambda being applied.
fun beta-spine-in(term : expr, args : list<suspension>, s : substitution,
                  lexical : list<suspension>) : <div,exn> value
  fun saturate(e : expr, rest : list<suspension>, env : list<suspension>) : <div,exn> value
    match (e,rest)
      (Lam(_,body,_),Cons(x,xs)) -> saturate(body,xs,Cons(x,env))
      _ -> rest.foldl(evaluate(e,env,s),apply-value)
  saturate(term,args,lexical)

pub inline fun beta-spine(term : expr, args : list<suspension>, s : substitution) : <div,exn> value
  beta-spine-in(term,args,s,[])

fun head-of(^v : value) : value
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
      val count = match major.force-value
        Natural(n,c,d) | c==z && d==k -> n
        Applied(Global(c,[]),x) | c==k -> match x.force-value
          Natural(n,a,b) | a==z && b==k -> n+1
          _ -> return Nothing
        _ -> return Nothing
      if count==0 then return Just(base.force-value)
      match step.force-value
        Lambda(cl) -> match cl.term
          Lam(_,App(Const(c,[]),Bound(0),_,_),_) | c==k ->
            as-natural(normalize,base.force-value,z,k).map(fn(b){Natural(b+count,z,k)})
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

fun native-arithmetic(normalize : value -> <div,exn,search> value, name : int, op : string, z : int, k : int, yes : int, no : int,
                      args : list<suspension>) : <div,exn,search> maybe<value>
  match args
    [x,y] | op=="add" ->
      match as-natural(normalize,y.force-value,z,k)
        Nothing -> Nothing
        Just(0) -> Just(x.force-value)
        Just(j) ->
          val v = normalize(x.force-value)
          match v
            Natural(i,a,b) | a==z && b==k -> Just(Natural(i+j,z,k))
            Global(a,[]) | a==z -> Just(Natural(j,z,k))
            Successors(i,a,b,base,_) | a==z && b==k -> Just(Successors(i+j,z,k,base,name))
            _ -> Just(Successors(j,z,k,Ready(v),name))
    // Both certified comparisons recurse on the predecessors together.
    [x,y] | op=="ble" || op=="beq" ->
      val l = normalize(x.force-value)
      val r = normalize(y.force-value)
      match cancel-successors(l,r)
        Just((a,b)) -> Just(Applied(Applied(Global(name,[]),Ready(a)),Ready(b)))
        Nothing -> match (as-natural(normalize,l,z,k),as-natural(normalize,r,z,k))
          (Just(i),Just(j)) ->
            val result = if op=="ble" then i<=j else i==j
            Just(Global(if result then yes else no,[]))
          _ -> Nothing
    [x,y] -> match (as-natural(normalize,x.force-value,z,k),as-natural(normalize,y.force-value,z,k))
      (Just(i),Just(j)) -> match op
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
      Successors(i,c,d,base,_) | c==z && d==k -> go(base.force-value,acc+i)
      Global(c,[]) | c==z -> Just(acc)
      Applied(Global(c,[]),a) | c==k -> go(a.force-value,acc+1)
      _ -> Nothing
  go(v,0)

// Decode the checked Int constructors as n and -(n+1).
inline fun as-integer(normalize : value -> <div,exn,search> value,
                      x : suspension, z : int, k : int, positive : int, negative : int) : <div,exn,search> maybe<int>
  match normalize(x.force-value)
    Applied(Global(c,[]),n) | c==positive -> as-natural(normalize,n.force-value,z,k)
    Applied(Global(c,[]),n) | c==negative -> as-natural(normalize,n.force-value,z,k).map(fn(i){0 - (i+1)})
    _ -> Nothing

inline fun signed-literal(i : int, z : int, k : int, positive : int, negative : int) : value
  val ctor = if i<0 then negative else positive
  val n = if i<0 then 0 - (i+1) else i
  Applied(Global(ctor,[]),Ready(Natural(n,z,k)))

fun signed-arithmetic(normalize : value -> <div,exn,search> value, op : string, z : int, k : int,
                      p : int, m : int, yes : int, no : int, args : list<suspension>) : <div,exn,search> maybe<value>
  fun natural(x : suspension)
    as-natural(normalize,x.force-value,z,k)
  fun integer(x : suspension)
    as-integer(normalize,x,z,k,p,m)
  fun integer-result(i : int)
    signed-literal(i,z,k,p,m)
  fun boolean-result(b)
    Global(if b then yes else no,[])
  match args
    [x] | op=="negOfNat" -> natural(x).map(fn(i){integer-result(0 - i)})
    [x] | op=="neg" -> integer(x).map(fn(i){integer-result(0 - i)})
    [x] | op=="natAbs" -> integer(x).map(fn(i){Natural(i.abs,z,k)})
    [x,y] | op=="subNatNat" ->
      match natural(x)
        Just(l) -> natural(y).map(fn(r){integer-result(l - r)})
        Nothing -> Nothing
    [x,y] -> match integer(x)
      Nothing -> Nothing
      Just(l) -> match integer(y)
        Nothing -> Nothing
        Just(r) -> match op
          "add" -> Just(integer-result(l+r))
          "sub" -> Just(integer-result(l - r))
          "mul" -> Just(integer-result(l*r))
          "beq'" -> Just(boolean-result(l==r))
          "ble'" -> Just(boolean-result(l<=r))
          "blt'" -> Just(boolean-result(l<r))
          _ -> Nothing
    _ -> Nothing

// The checked match on Option can select an argument without building
// its recursor and motive. Extra arguments still apply to the result.
fun select-option-default(none : int, some-ctor : int, args : list<suspension>,
                          normalize : value -> <div,exn,search> value) : <div,exn,search> maybe<value>
  match args
    Cons(_,Cons(x,Cons(fallback,rest))) ->
      val (h,fields) = spine(normalize(x.force-value))
      match (h,fields)
        (Global(n,_),[_]) | n==none -> Just(rest.foldl(fallback.force-value,apply-value))
        (Global(n,_),[_,y]) | n==some-ctor -> Just(rest.foldl(y.force-value,apply-value))
        _ -> Nothing
    _ -> Nothing

// The checked equations for IntList.set either replace a head, keep a
// head with a smaller recursive call, or right-pad an empty list.
noinline fun set-integer-list(name : int, spec : list-constructors, args : list<suspension>,
                     normalize : value -> <div,exn,search> value) : <div,exn,search> maybe<value>
  val List-constructors(nil,cons,element,of-nat,z,k) = spec
  match args
    [list,index,item] ->
      val i = match as-natural(normalize,index.force-value,z,k)
        Just(number) | number>=0 -> number
        _ -> return Nothing
      val xs = normalize(list.force-value)
      val (head,fields) = spine(xs)
      val int = Ready(Global(element,[]))
      fun cons-of(x : suspension, tail : suspension)
        Applied(Applied(Applied(Global(cons,[Zero]),int),x),tail)
      match (head,fields)
        (Global(n,_),[_]) | n==nil ->
          val base = Ready(xs)
          val zero = Ready(Applied(Global(of-nat,[]),Ready(Natural(0,z,k))))
          fun pad(rest : int) : div value
            if rest==0 then cons-of(item,base)
            else cons-of(zero,defer{pad(rest - 1)})
          Just(pad(i))
        (Global(n,_),[_,x,tail]) | n==cons ->
          if i==0 then Just(cons-of(item,tail))
          else
            val next = Ready(Applied(Applied(Applied(Global(name,[]),tail),Ready(Natural(i - 1,z,k))),item))
            Just(cons-of(x,next))
        _ -> Nothing
    _ -> Nothing

// These checked folds consume only canonical Int constructors. A neutral
// coefficient or list tail leaves the original reduction available. Only
// leading can finish before inspecting the tail.
noinline fun query-integer-list(query : integer-list-query, spec : list-constructors, negative : int,
                               args : list<suspension>, normalize : value -> <div,exn,search> value) : <div,exn,search> maybe<value>
  val List-constructors(nil,cons,_,positive,z,k) = spec
  fun literal(i : int)
    signed-literal(i,z,k,positive,negative)
  fun walk(xs : suspension, gcd : int) : <div,exn,search> maybe<value>
    val (head,fields) = spine(normalize(xs.force-value))
    match (head,fields)
      (Global(c,_),[_]) | c==nil ->
        val result = match query
          Leading -> literal(0)
          Gcd -> Natural(gcd,z,k)
        Just(result)
      (Global(c,_),[_,x,rest]) | c==cons ->
        match as-integer(normalize,x,z,k,positive,negative)
          Nothing -> Nothing
          Just(i) -> match query
            Leading -> if i==0 then walk(rest,gcd) else Just(literal(i))
            Gcd -> walk(rest,gcd-of(gcd,i.abs))
      _ -> Nothing
  match args
    [xs] -> walk(xs,0)
    _ -> Nothing

// Compute an equation of map or foldr while keeping both the new element
// and the recursive result suspended.
noinline fun reduce-list-recursion(name : int, us : list<level>, maps : bool, nil : int, cons : int,
                                  args : list<suspension>, normalize : value -> <div,exn,search> value) : <div,exn,search> maybe<value>
  fun select(xs : suspension, empty : () -> <div,exn> value,
             next : (suspension,suspension) -> <div,exn> value)
    match spine(normalize(xs.force-value))
      (Global(c,_),[_]) | c==nil -> Just(empty())
      (Global(c,_),[_,x,tail]) | c==cons -> Just(next(x,tail))
      _ -> Nothing
  match (maps,us,args)
    (True,[_,out],[a,b,f,xs]) ->
      select(xs,fn(){Applied(Global(nil,[out]),b)},fn(x,tail){
        val item = defer{apply-value(f.force-value,x)}
        val rest = defer{[a,b,f,tail].foldl(Global(name,us),Applied)}
        Applied(Applied(Applied(Global(cons,[out]),b),item),rest)
      })
    (False,_,Cons(a,Cons(b,Cons(f,Cons(init,Cons(xs,extra)))))) ->
      select(xs,fn(){extra.foldl(init.force-value,apply-value)},fn(x,tail){
        val rest = defer{[a,b,f,init,tail].foldl(Global(name,us),Applied)}
        extra.foldl(apply-value(apply-value(f.force-value,x),rest),apply-value)
      })
    _ -> Nothing

// Reduce two cons cells, or provide none when the left list is empty.
// The right-empty equation uses map on the left list, so leave that
// branch to the checked body with its original recursive tail.
noinline fun zip-all-lists(name : int, us : list<level>, nil : int, cons : int, none : int, some-ctor : int,
                          args : list<suspension>, normalize : value -> <div,exn,search> value) : <div,exn,search> maybe<value>
  match (us,args)
    ([u,v,w],[a,b,c,f,xs,ys]) ->
      fun view(list : suspension) : <div,exn,search> maybe<(maybe<suspension>,suspension)>
        match spine(normalize(list.force-value))
          (Global(head,_),[_]) | head==nil -> Just((Nothing,list))
          (Global(head,_),[_,x,tail]) | head==cons -> Just((Just(x),tail))
          _ -> Nothing
      fun option(ty : suspension, level : level, item : maybe<suspension>)
        match item
          Nothing -> Ready(Applied(Global(none,[level]),ty))
          Just(x) -> Ready(Applied(Applied(Global(some-ctor,[level]),ty),x))
      match view(xs)
        Nothing -> Nothing
        Just((x,xt)) -> match view(ys)
          Nothing -> Nothing
          Just((Nothing,_)) | x.is-just -> Nothing
          Just((y,yt)) ->
            if x.is-nothing && y.is-nothing then Just(Applied(Global(nil,[w]),c)) else
              val item = defer{apply-value(apply-value(f.force-value,option(a,u,x)),option(b,v,y))}
              val tail = defer{[a,b,c,f,xt,yt].foldl(Global(name,us),Applied)}
              Just(Applied(Applied(Applied(Global(cons,[w]),c),item),tail))
    _ -> Nothing

// A checked constraint can be tightened after a single pass over its
// integer coefficients. The all-zero case still depends on its bounds.
noinline fun tidy-constraint(spec : constraint-normalization, args : list<suspension>,
                            normalize : value -> <div,exn,search> value) : <div,exn,search> maybe<value>
  val Constraint-normalization(ints,negative,prod,pair,none,some-ctor,negate,divide,scale,divide-coeffs) = spec
  val List-constructors(nil,cons,_,positive,z,k) = ints
  fun summary(xs : suspension, leading : int, divisor : int) : <div,exn,search> maybe<(int,int)>
    match spine(normalize(xs.force-value))
      (Global(c,_),[_]) | c==nil -> Just((leading,divisor))
      (Global(c,_),[_,x,rest]) | c==cons ->
        match as-integer(normalize,x,z,k,positive,negative)
          Just(i) -> summary(rest,if leading==0 then i else leading,gcd-of(divisor,i.abs))
          Nothing -> Nothing
      _ -> Nothing
  fun call(n : int, xs : list<suspension>)
    xs.foldl(Global(n,[]),Applied)
  match args
    [input] -> match spine(normalize(input.force-value))
      (Global(c,_),[ty1,ty2,bounds,coeffs]) | c==pair ->
        match summary(coeffs,0,0)
          Just((_,0)) -> Nothing
          Just((leading,gcd)) ->
            val product-type = Ready(Applied(Applied(Global(prod,[Zero,Zero]),ty1),ty2))
            if leading>0 && gcd==1 then return Just(Applied(Global(none,[Zero]),product-type))
            val bound = if leading<0 then defer{call(negate,[bounds])} else bounds
            val cs = if leading<0 then defer{call(scale,[coeffs,Ready(signed-literal(-1,z,k,positive,negative))])} else coeffs
            val divisor = Ready(Natural(gcd,z,k))
            val integer-divisor = Ready(signed-literal(gcd,z,k,positive,negative))
            val normalized-bound = if gcd==1 then bound else defer{call(divide,[bound,divisor])}
            val normalized-coeffs = if gcd==1 then cs else defer{call(divide-coeffs,[cs,integer-divisor])}
            val pair-value = Applied(Applied(Applied(Applied(Global(pair,[Zero,Zero]),ty1),ty2),normalized-bound),normalized-coeffs)
            Just(Applied(Applied(Global(some-ctor,[Zero]),product-type),Ready(pair-value)))
          Nothing -> Nothing
      _ -> Nothing
    _ -> Nothing

effect partial-data
  final ctl neutral-data() : a

struct interval
  lower : maybe<int>
  upper : maybe<int>

fun scale-interval(k : int, c : interval) : interval
  if k==0 then match (c.lower,c.upper)
    (Just(l),Just(u)) | u<l -> c
    _ -> Interval(Just(0),Just(0))
  else
    fun scale(n){ k*n }
    if k>0 then Interval(c.lower.map(scale),c.upper.map(scale))
           else Interval(c.upper.map(scale),c.lower.map(scale))

// The checked definition adds each pair of scaled endpoints. Either
// missing endpoint makes the sum unbounded on that side.
noinline fun combine-constraints(layout : interval-layout, args : list<suspension>,
                                 normalize : value -> <div,exn,search> value) : <div,exn,search> maybe<value>
  val Interval-layout(pair,none,some-ctor,ty,p,m,z,k) = layout
  fun integer(x) : <div,exn,search,partial-data> int
    match as-integer(normalize,x,z,k,p,m)
      Just(i) -> i
      Nothing -> neutral-data()
  fun bound(x) : <div,exn,search,partial-data> maybe<int>
    match spine(normalize(x.force-value))
      (Global(n,_),[_]) | n==none -> Nothing
      (Global(n,_),[_,i]) | n==some-ctor -> Just(integer(i))
      _ -> neutral-data()
  fun interval-of(x) : <div,exn,search,partial-data> interval
    match spine(normalize(x.force-value))
      (Global(n,_),[lo,hi]) | n==pair -> Interval(bound(lo),bound(hi))
      _ -> neutral-data()
  fun add(l,r)
    val t = Ready(Global(ty,[]))
    match (l,r)
      (Just(i),Just(j)) -> Applied(Applied(Global(some-ctor,[Zero]),t),Ready(signed-literal(i+j,z,k,p,m)))
      _ -> Applied(Global(none,[Zero]),t)
  with final ctl neutral-data() Nothing
  match args
    [a,x,b,y] ->
      val l = scale-interval(integer(a),interval-of(x))
      val r = scale-interval(integer(b),interval-of(y))
      Just(Applied(Applied(Global(pair,[]),Ready(add(l.lower,r.lower))),Ready(add(l.upper,r.upper))))
    _ -> Nothing

pub fun head-step(g : globals, name : int, us : list<level>, d : decl, args : list<suspension>, normalize : value -> <div,exn,search> value) : <div,exn,search> maybe<value>
  match d.role
    Forward(_,target) | !args.is-empty ->
      Just(args.foldl(Global(target,[]),fn(f,x){apply-value(f,x)}))
    Arithmetic(op,z,k,yes,no) -> native-arithmetic(normalize,name,op,z,k,yes,no,args)
    Signed-arithmetic(op,z,k,p,m,yes,no) -> signed-arithmetic(normalize,op,z,k,p,m,yes,no,args)
    Eliminator(p,i,rs,_,_) -> literal-fold(normalize,p,i,rs,args)
    Option-default(_,none,some-ctor) -> select-option-default(none,some-ctor,args,normalize)
    Integer-list-set(_,layout) -> set-integer-list(name,layout,args,normalize)
    Integer-list-query(_,query,layout,negative) -> query-integer-list(query,layout,negative,args,normalize)
    List-recursion(_,maps,nil,cons) -> reduce-list-recursion(name,us,maps,nil,cons,args,normalize)
    List-zip-all(_,nil,cons,none,some-ctor) -> zip-all-lists(name,us,nil,cons,none,some-ctor,args,normalize)
    Constraint-combination(_,layout) -> combine-constraints(layout,args,normalize)
    Tidy-constraint(_,spec) -> tidy-constraint(spec,args,normalize)
    Definition(_) -> field-from-call(g,d,args)
    _ -> Nothing

pub fun in-whnf(v : value) : maybe<value>
  match v
    VSort(_) -> Just(v)
    Product(_) -> Just(v)
    Lambda(_) -> Just(v)
    Natural(_,_,_) -> Just(v)
    Successors(_,_,_,_,_) -> Just(v)
    Local(_,_) -> Just(v)
    _ -> Nothing

// A checked constructor spine already gives the expression of each field.
pub fun field-from-body(g : globals, owner : int, field : int, record : value,
                        outer : list<suspension>) : <div,exn> maybe<value>
  match head-of(record)
    Global(name,us) ->
      val d = g.fetch(name)
      match d.definition
        Just(definition) ->
          val (_,args) = spine(record)
          fun select(t : expr, env : list<suspension>, rest : list<suspension>) : <div,exn> maybe<value>
            match (t,rest)
              (Lam(_,body,_),Cons(x,xs)) -> select(body,Cons(x,env),xs)
              (App(_,_,_,_),[]) ->
                fun gather(v : expr, items : list<expr>) : <div,exn> maybe<value>
                  match v
                    App(f,x,_,_) -> gather(f,Cons(x,items))
                    Const(ctor,_) -> match g.fetch(owner).role
                      Family(p,[c],0) | c==ctor ->
                        items[p+field].map(fn(x){beta-spine-in(x,outer,instance-of(d,us),env)})
                      _ -> Nothing
                    _ -> Nothing
                gather(t,[])
              _ -> Nothing
          select(definition,[],args)
        Nothing -> Nothing
    _ -> Nothing

// The two checked reductions compose when the projected field can
// already be read from the supplied record's definition.
fun field-from-call(g : globals, d : decl, args : list<suspension>) : <div,exn> maybe<value>
  val arity = d.projection-arity
  if arity<=0 then return Nothing
  match (d.definition,args[arity - 1])
    (Just(body),Just(record)) ->
      fun select(t : expr) : <div,exn> maybe<value>
        match t
          Lam(_,rest,_) -> select(rest)
          Proj(owner,field,Bound(0)) -> field-from-body(g,owner,field,record.force-value,args.drop(arity))
          _ -> Nothing
      select(body)
    _ -> Nothing

pub fun field-parameter(g : globals, ctor : int, p : int, field : int, args : list<suspension>, from-prop : bool) : <div,exn,search> maybe<value>
  if from-prop then return Nothing
  fun at(t : expr, remaining : int) : <div,exn,search> maybe<value>
    match t
      Pi(Bound(j),_,_) | remaining==0 && j>=field && j<field+p ->
        args[p+field - 1 - j].map(fn(x){x.force-value})
      Pi(_,b,_) | remaining>0 -> at(b,remaining - 1)
      _ -> Nothing
  at(g.fetch(ctor).signature,p+field)

pub fun proposition-sort(g : globals, a : value) : <div,exn,search> maybe<bool>
  // A telescope ending in Sort u has that universe after saturation,
  // independently of the values used to instantiate its term binders.
  fun result-sort(e : expr, args : list<suspension>) : div maybe<level>
    match (e,args)
      (Pi(_,body,_),Cons(_,rest)) -> result-sort(body,rest)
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

fun same-levels(^l : list<level>, ^r : list<level>) : div bool
  match (l,r)
    ([],[]) -> True
    (Cons(u,us),Cons(v,vs)) -> same-level(u,v) && same-levels(us,vs)
    _ -> False

pub fun equivalent-levels(l : list<level>, r : list<level>) : <div,exn,search> bool
  match (l,r)
    ([],[]) -> True
    (Cons(u,us),Cons(v,vs)) -> equivalent(u,v) && equivalent-levels(us,vs)
    _ -> False

fun same-substitution(^l : substitution, ^r : substitution) : div bool
  match (l,r)
    ([],[]) -> True
    (Cons((p,u),ps),Cons((q,v),qs)) -> p==q && same-level(u,v) && same-substitution(ps,qs)
    _ -> False

// An exact source subterm can agree before either suspension is forced.
fun matching-arguments(^l : suspension, ^r : suspension, depth : int, fuel : int) : <div,exn> int
  fun compare-slots(^left : list<suspension>, ^right : list<suspension>,
                    slots : int64, available : int) : <div,exn> int
    if slots==0.int64 then return available
    if available<=0 then return -1
    val offset = slots.ctz
    val following = slots.shr(offset + 1)
    fun advance(^ls : list<suspension>, ^rs : list<suspension>, i : int) : <div,exn> int
      match (ls,rs)
        (Cons(x,xs),Cons(y,ys)) ->
          if i!=0 then advance(xs,ys,i - 1) else
            val next = if ready-arguments-agree(x,y) then available - 1 else matching-arguments(x,y,depth,available)
            compare-slots(xs,ys,following,next)
        _ -> -1
    advance(left,right,offset)
  if fuel<=0 then return -1
  match (l,r)
    (From-application(i,slots,ls,us,_),From-application(j,_,rs,vs,_)) | i==j ->
      if same-substitution(us,vs) then
        val remaining = compare-slots(ls,rs,slots,fuel - 1)
        if remaining>=0 then return remaining
    _ -> ()
  matching-budget(l.force-value,r.force-value,depth,fuel)

// A shallow structural comparison avoids computing dependent argument types
// when two applications already have the same arguments.
// Return the unused node budget on success. Opening both binders with the
// same fresh neutral compares their bodies without quoting either closure.
fun matching-budget(^l : value, ^r : value, depth : int, budget : int) : <div,exn> int
  if budget<=0 then return -1
  val rest = budget - 1
  fun matched(ok){ if ok then rest else -1 }
  fun bodies(dom : value, b : closure, e : closure, fuel : int)
    val x = Ready(Local(depth,dom))
    matching-budget(open-body(b,x),open-body(e,x),depth+1,fuel)
  match (l,r)
    (Local(i,_),Local(j,_)) -> matched(i==j)
    (Natural(i,z,k),Natural(j,w,h)) -> matched(z==w && k==h && i==j)
    (VSort(a),VSort(b)) -> matched(same-level(a,b))
    (Global(a,us),Global(b,vs)) -> matched(a==b && same-levels(us,vs))
    (Projected(n,i,x),Projected(m,j,y)) | n==m && i==j -> matching-budget(x,y,depth,rest)
    (Applied(f,x),Applied(h,y)) ->
      val n = matching-budget(f,h,depth,rest)
      if n<=0 then -1 else matching-arguments(x,y,depth,n)
    // The lambda judgment opens both bodies with the same fresh local.
    (Lambda(b),Lambda(e)) -> bodies(b.domain-of,b,e,rest)
    (Product(b),Product(e)) ->
      val dom = b.domain-of
      val n = matching-budget(dom,e.domain-of,depth,rest)
      if n<=0 then -1 else bodies(dom,b,e,n)
    _ -> -1

val structural-budget = 1024

pub fun shallow-match(^l : value, ^r : value, depth : int) : <div,exn> bool
  matching-budget(l,r,depth,structural-budget)>=0

// A checked lambda already has the proposed type in this lexical scope.
// An inconclusive comparison still checks the lambda at its new type.
pub fun shared-check(id : int, expected : value, depth : int,
                     rule : () -> <typing,declaration-typing,div,exn,search> ()) : <typing,declaration-typing,div,exn,search> ()
  with implementation
    if id<0 then return rule()
    match lookup-type(id)
      Just(actual) ->
        if !shallow-match(expected,actual,depth) then rule()
      Nothing ->
        rule()
        store-type(id,expected)
  rule()

// A structural mismatch may leave a proven application prefix. The unchecked
// suffix includes the first argument for which the structural proof ran out.
type prefix-check
  Unchecked
  Equal-prefix(unchecked : int)
  Equal-spine(remaining : int)

fun application-prefix(^l : value, ^r : value, depth : int, budget : int, outer : int) : <div,exn> prefix-check
  if budget<=0 then return Unchecked
  match (l,r)
    (Applied(f,x),Applied(h,y)) -> match application-prefix(f,h,depth,budget - 1,outer+1)
      Equal-spine(n) ->
        val rest = matching-arguments(x,y,depth,n)
        if rest<0 then Equal-prefix(outer+1) else Equal-spine(rest)
      proof -> proof
    _ ->
      val n = matching-budget(l,r,depth,budget)
      if n<0 then Unchecked else Equal-spine(n)

noinline fun arguments-in-spine(ops : judgments, g : globals, ty : value, depth : int,
                               left : list<suspension>, right : list<suspension>, checked : int) : <div,exn,search> bool
  match (left,right)
    (Cons(x,xs),Cons(y,ys)) ->
      val Judgments(product,_,_,same-at) = ops
      if checked>0 then
        val body = match ty
          Product(cod) -> cod
          _ -> product(g,ty,depth).snd
        arguments-in-spine(ops,g,open-body(body,x),depth,xs,ys,checked - 1)
      else
        val (dom,body) = product(g,ty,depth)
        same-at(g,dom,x,y,depth) && (xs.is-empty || arguments-in-spine(ops,g,open-body(body,x),depth,xs,ys,0))
    _ -> True

// The earlier parameters disappear from a saturated projection. Equal
// record arguments then suffice for equal projected fields.
fun selector-agrees(d : decl, arity : int, left : list<suspension>,
                    right : list<suspension>, depth : int) : <div,exn,search> bool
  if arity<=0 || d.projection-arity!=arity then return False
  match (left[arity - 1],right[arity - 1])
    (Just(x),Just(y)) -> shallow-match(x.force-value,y.force-value,depth)
    _ -> False

// Each left argument instantiates the domain of the following argument.
noinline fun compare-spines(ops : judgments, g : globals, l : value, r : value,
                            depth : int, unchecked : int) : <div,exn,search> bool
  val Judgments(_,neutral,identical-head,_) = ops
  val (f,xs) = spine(l)
  val (h,ys) = spine(r)
  val arity = xs.length
  if arity!=ys.length then return False
  if unchecked>0 && unchecked<=arity then
    val checked = arity - unchecked
    match f
      Global(n,us) ->
        val d = g.fetch(n)
        selector-agrees(d,arity,xs,ys,depth) ||
          arguments-in-spine(ops,g,evaluate(d.signature,[],instance-of(d,us)),depth,xs,ys,checked)
      _ -> arguments-in-spine(ops,g,neutral(g,f,depth),depth,xs,ys,checked)
  else
    identical-head(g,f,h,depth) && arguments-in-spine(ops,g,neutral(g,f,depth),depth,xs,ys,0)

pub fun same-spine(ops : judgments, g : globals, l : value, r : value, depth : int) : <div,exn,search> bool
  compare-spines(ops,g,l,r,depth,0)

// A pair of lambdas or products is already in weak-head normal form.
// Its binder rule settles conversion in both directions. Retrying a failed
// lambda comparison with eta would compare the same bodies a second time.
pub noinline fun align-head(ops : judgments, g : globals, l : value, r : value, depth : int) : <div,exn,search> maybe<bool>
  fun if-equal(ok){ if ok then Just(True) else Nothing }
  match (l,r)
    (Lambda(_),Lambda(_)) -> Just((ops.identical-head)(g,l,r,depth))
    (Product(_),Product(_)) -> Just((ops.identical-head)(g,l,r,depth))
    (Applied(_,_),Applied(_,_)) -> match application-prefix(l,r,depth,structural-budget,0)
      Equal-spine(_) -> Just(True)
      Equal-prefix(n) -> if-equal(compare-spines(ops,g,l,r,depth,n))
      Unchecked -> if-equal(same-spine(ops,g,l,r,depth))
    _ -> if-equal(values-agree(l,r,depth) || (ops.identical-head)(g,l,r,depth))

// At an already checked unindexed family, its two constructor values
// have convertible parameters. Only their fields need a new comparison.
pub fun equal-constructor-fields(ops : judgments, g : globals, ty : value,
                                 left : suspension, right : suspension, depth : int) : <div,exn,search> bool
  match head-of(ty)
    Global(owner,_) -> match g.fetch(owner).role
      Family(p,ctors,0) | p>=2 ->
        val (l,xs) = spine(left.force-value)
        val (r,ys) = spine(right.force-value)
        match (l,r)
          (Global(c,us),Global(d,vs)) | c==d && xs.length==ys.length ->
            if !ctors.any(fn(n){n==c}) || !same-levels(us,vs) || xs.length<p then return False
            val Judgments(product,neutral,_,same-at) = ops
            val start = xs.take(p).foldl(neutral(g,l,depth),fn(t,x){
              val (_,cod) = product(g,t,depth)
              open-body(cod,x)
            })
            fun fields(t : value, ls : list<suspension>, rs : list<suspension>) : <div,exn,search> bool
              match (ls,rs)
                (Cons(x,xt),Cons(y,yt)) ->
                  val (dom,cod) = product(g,t,depth)
                  same-at(g,dom,x,y,depth) && (xt.is-empty || fields(open-body(cod,x),xt,yt))
                _ -> True
            fields(start,xs.drop(p),ys.drop(p))
          _ -> False
      _ -> False
    _ -> False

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
      App(Bound(i),rest,_,_) | i==j -> count(rest,j,n+1)
      Bound(0) -> n
      _ -> 0
  match body
    App(Bound(j),rest,_,_) | j>0 ->
      val n = count(rest,j,1)
      if n>0 then return times(n,env[j - 1].unjust.force)
    _ -> ()
  Function(body,env,s)

fun iter-global(g : globals, n : int, us : list<level>) : <div,exn,search> iteration
  val d = g.fetch(n)
  match (d.role,d.definition)
    (Definition(_),Just(body)) -> iter-eval(g,body,[],instance-of(d,us))
    (Option-default(_,_,_),Just(body)) -> iter-eval(g,body,[],instance-of(d,us))
    (Integer-list-set(_,_),Just(body)) -> iter-eval(g,body,[],instance-of(d,us))
    (Integer-list-query(_,_,_,_),Just(body)) -> iter-eval(g,body,[],instance-of(d,us))
    (List-recursion(_,_,_,_),Just(body)) -> iter-eval(g,body,[],instance-of(d,us))
    (List-zip-all(_,_,_,_,_),Just(body)) -> iter-eval(g,body,[],instance-of(d,us))
    (Constraint-combination(_,_),Just(body)) -> iter-eval(g,body,[],instance-of(d,us))
    (Tidy-constraint(_,_),Just(body)) -> iter-eval(g,body,[],instance-of(d,us))
    _ -> Atom(Global(n,us))

fun iter-eval(g : globals, e : expr, env : list<iter-arg>, s : substitution) : <div,exn,search> iteration
  checkpoint()
  match e
    Bound(i) -> env[i].unjust.force
    Const(n,us) -> iter-global(g,n,us.map(fn(u){instantiate(u,s)}))
    App(f,x,_,_) -> repeat-apply(g,1,iter-eval(g,f,env,s),delay{iter-eval(g,x,env,s)})
    Lam(_,body,_) -> iter-lambda(body,env,s)
    Let(_,x,b) -> iter-eval(g,b,Cons(delay{iter-eval(g,x,env,s)},env),s)
    _ -> Unknown

fun iter-value(g : globals, v : value) : <div,exn,search> iteration
  checkpoint()
  match v
    Global(n,us) -> iter-global(g,n,us)
    Applied(f,x) -> repeat-apply(g,1,iter-value(g,f),delay{iter-value(g,x.force-value)})
    Lambda(b) -> iter-lambda(b.term,b.locals.map(fn(x){delay{iter-value(g,x.force-value)}}),b.universes)
    Local(_,_) -> Atom(v)
    _ -> Unknown

fun same-iteration(l : iteration, r : iteration) : <div,exn,search> bool
  checkpoint()
  match (l,r)
    (Atom(x),Atom(y)) -> matching-budget(x,y,0,1)>=0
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
          Just(Lam(Pi(_,_,_),Lam(_,_,_),_)) -> True
          Just(Lam(Const(t,_),Lam(_,_,_),_)) -> match g.fetch(t).definition
            Just(Pi(_,_,_)) -> True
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
                    Cons(x,rest) -> fields-match(Projected(owner,i,r),x.force-value) && walk(rest,i+1)
                walk(args.drop(p),0)
              _ -> False
            _ -> False
          _ -> False
  match (record,copy)
    (Local(_,_),Applied(_,_)) -> probe(8192){fields-match(record,copy)}
    (Projected(_,_,_),Applied(_,_)) -> probe(8192){fields-match(record,copy)}
    _ -> False

// A variable already in the environment needs neither evaluation nor a
// dependent type lookup to agree with the same local variable.
pub fun ready-arguments-agree(^l : suspension, ^r : suspension) : bool
  match (l,r)
    (Ready(Local(i,_)),Ready(Local(j,_))) -> i==j
    (Ready(Global(n,[])),Ready(Global(m,[]))) -> n==m
    (Ready(Natural(i,z,k)),Ready(Natural(j,w,h))) -> i==j && z==w && k==h
    _ -> False

pub fun arguments-agree(g : globals, x : value, y : value) : <div,exn,search> bool
  rebuilt-record(g,x,y) || rebuilt-record(g,y,x) || iterators-agree(g,x,y)

// A bounded lazy delta comparison. Only checked bodies can take a step.
// Ranks select the side to unfold. At equal rank both sides may erase an
// argument, so a common reduct can settle equality without comparing it.
struct delta-step
  rank : int
  reduce : () -> <div,exn,search> value

fun delta-head(g : globals, v : value) : <div,exn> maybe<delta-step>
  match head-of(v)
    Global(n,us) ->
      val d = g.fetch(n)
      match d.definition
        Just(body) ->
          fun step(rank)
            Just(Delta-step(rank,fn(){
              val (_,args) = spine(v)
              beta-spine(body,args,instance-of(d,us))
            }))
          match d.role
            Definition(rank) -> step(rank)
            Forward(rank,_) -> step(rank)
            Option-default(rank,_,_) -> step(rank)
            Integer-list-set(rank,_) -> step(rank)
            Integer-list-query(rank,_,_,_) -> step(rank)
            List-recursion(rank,_,_,_) -> step(rank)
            List-zip-all(rank,_,_,_,_) -> step(rank)
            Constraint-combination(rank,_) -> step(rank)
            Tidy-constraint(rank,_) -> step(rank)
            _ -> Nothing
        Nothing -> Nothing
    _ -> Nothing

pub fun meet-definitions(g : globals, l : value, r : value, depth : int, fuel : int = 8) : <div,exn,search> bool
  if fuel<=0 then return False
  fun meet(x,y){ shallow-match(x,y,depth) || meet-definitions(g,x,y,depth,fuel - 1) }
  match (delta-head(g,l),delta-head(g,r))
    (Just(a),Just(b)) ->
      val x = if a.rank>=b.rank then (a.reduce)() else l
      val y = if b.rank>=a.rank then (b.reduce)() else r
      meet(x,y)
    (Just(a),Nothing) -> meet((a.reduce)(),r)
    (Nothing,Just(b)) -> meet(l,(b.reduce)())
    _ -> False

pub fun priority(g : globals, v : value, projections : bool) : <div,exn,search> int
  match head-of(v)
    Global(n,_) -> match g.fetch(n).role
      Definition(rank) -> rank
      Forward(rank,_) -> rank
      Option-default(rank,_,_) -> rank
      Integer-list-set(rank,_) -> rank
      Integer-list-query(rank,_,_,_) -> rank
      List-recursion(rank,_,_,_) -> rank
      List-zip-all(rank,_,_,_,_) -> rank
      Constraint-combination(rank,_) -> rank
      Tidy-constraint(rank,_) -> rank
      _ -> 0
    Projected(_,_,_) -> if projections then 4294967297 else 0
    _ -> 0

type stopped-side
  Neither-stopped
  Left-stopped
  Right-stopped

// A completed failed reduction can be retained while only the other side
// changes. A cutoff suspends the whole judgment before returning this evidence.
pub noinline fun compare-reductions(l : value, r : value,
                         match-heads : (value,value) -> <div,exn,search> maybe<bool>,
                         rank : (value,bool) -> <div,exn,search> int,
                         reduce : value -> <div,exn,search> maybe<value>,
                         at-end : (value,value) -> <div,exn,search> bool) : <div,exn,search> bool
  fun walk(x : value, y : value, stopped : stopped-side,
           x-score : maybe<int>, y-score : maybe<int>) : <div,exn,search> bool
    checkpoint()
    match match-heads(x,y)
      Just(answer) -> answer
      Nothing -> match stopped
        Left-stopped -> match reduce(y)
          Just(b) -> walk(x,b,Left-stopped,Nothing,Nothing)
          Nothing -> at-end(x,y)
        Right-stopped -> match reduce(x)
          Just(a) -> walk(a,y,Right-stopped,Nothing,Nothing)
          Nothing -> at-end(x,y)
        Neither-stopped ->
          val left = match x-score
            Just(score) -> score
            Nothing -> unfolding-score(False,fn(p){rank(x,p)})
          val right = match y-score
            Just(score) -> score
            Nothing -> unfolding-score(True,fn(p){rank(y,p)})
          if right>left then
            match reduce(y)
              Just(b) -> walk(x,b,Neither-stopped,Just(left),Nothing)
              Nothing -> match reduce(x)
                Just(a) -> walk(a,y,Right-stopped,Nothing,Nothing)
                Nothing -> at-end(x,y)
          else
            match reduce(x)
              Just(a) -> walk(a,y,Neither-stopped,Nothing,Just(right))
              Nothing -> match reduce(y)
                Just(b) -> walk(x,b,Left-stopped,Nothing,Nothing)
                Nothing -> at-end(x,y)
  walk(l,r,Neither-stopped,Nothing,Nothing)

// Compare a constructor chain with a literal without recovering a function
// type at each succ. A neutral tail can still reduce in ordinary conversion.
fun literal-chain(^l : value, ^r : value) : <div,exn,search> bool
  fun walk(n : int, z : int, k : int, v : value) : <div,exn,search> bool
    match v
      Applied(Global(c,[]),x) | c==k && n>0 -> walk(n - 1,z,k,x.force-value)
      Global(c,[]) -> c==z && n==0
      Natural(i,a,b) -> z==a && k==b && n==i
      _ -> False
  match (l,r)
    (Natural(n,z,k),Applied(Global(c,[]),x)) | c==k && n>0 -> walk(n - 1,z,k,x.force-value)
    (Applied(Global(c,[]),x),Natural(n,z,k)) | c==k && n>0 -> walk(n - 1,z,k,x.force-value)
    _ -> False

// Cancel a common constructor prefix before comparing the remaining
// arguments. This preserves the Nat judgment by constructor injectivity.
pub fun cancel-successors(^l : value, ^r : value) : <div,exn,search> maybe<(value,value)>
  fun rest(n : int, z : int, k : int, b : suspension, add : int)
    if n==0 then b.force-value else Successors(n,z,k,b,add)
  match (l,r)
    (Successors(i,z,k,a,add),Successors(j,w,h,b,add-right)) | z==w && k==h ->
      val shared = min(i,j)
      Just((rest(i - shared,z,k,a,add),rest(j - shared,w,h,b,add-right)))
    (Successors(i,z,k,a,_),Natural(j,w,h)) | z==w && k==h && i<=j ->
      Just((a.force-value,Natural(j - i,w,h)))
    (Natural(i,z,k),Successors(j,w,h,b,_)) | z==w && k==h && j<=i ->
      Just((Natural(i - j,z,k),b.force-value))
    _ -> Nothing

pub fun values-agree(^l : value, ^r : value, depth : int) : <div,exn,search> bool
  shallow-match(l,r,depth) || literal-chain(l,r)

// A bounded syntactic witness for common closed domains. Other shapes use
// the usual argument check. Universe arguments are compared structurally.
fun same-domain(^l : expr, ^r : expr, fuel : int) : div bool
  if fuel<=0 then return False
  match (l,r)
    (Const(n,us),Const(m,vs)) ->
      n==m && same-levels(us,vs)
    (App(f,x,_,_),App(h,y,_,_)) -> same-domain(f,h,fuel - 1) && same-domain(x,y,fuel - 1)
    (NatLit(i,z,k),NatLit(j,a,b)) -> i==j && z==a && k==b
    (Sort(u),Sort(v)) -> same-level(u,v)
    _ -> False

// Read a global's checked telescope in one pass. A monomorphic constant
// with the very same domain expression already has the required closed type.
pub fun infer-application(ops : judgments, g : globals, e : expr, env : list<suspension>,
                          depth : int, s : substitution, infer : expr -> <typing,declaration-typing,div,exn,search> value,
                          check : (expr,value) -> <typing,declaration-typing,div,exn,search> ()) : <typing,declaration-typing,div,exn,search> value
  fun gather(t : expr, args : list<expr>) : (expr,list<expr>)
    match t
      App(f,x,_,_) -> gather(f,Cons(x,args))
      _ -> (t,args)
  fun apply-type(ty : value, xs : list<expr>) : <typing,declaration-typing,div,exn,search> value
    xs.foldl(ty,fn(t,x){
      val (domain,body) = (ops.product-of)(g,t,depth)
      check(x,domain)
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
      fun walk(t : expr, bound : list<suspension>, xs : list<expr>) : <typing,declaration-typing,div,exn,search> value
        match (t,xs)
          (Pi(domain,body,_),Cons(x,rest)) ->
            if !declared-at(x,domain) then check(x,evaluate(domain,bound,subst))
            walk(body,Cons(suspend(x,env,s),bound),rest)
          _ -> apply-type(evaluate(t,bound,subst),xs)
      walk(d.signature,[],args)
    _ -> apply-type(infer(head),args)

pub fun forwarding(g : globals, d : decl) : <div,exn> decl
  fun forward(rank,target)
    val dest = match g.fetch(target).role
      Forward(_,end) -> end
      _ -> target
    Decl(d.params,d.signature,d.definition,Forward(rank,dest))
  match (d.params,d.role,d.definition)
    (Nil,Definition(rank),Just(Lam(_,App(Const(target,[]),Bound(0),_,_),_))) -> forward(rank,target)
    (Nil,Definition(rank),Just(Const(target,[]))) -> forward(rank,target)
    _ -> d


// A checked definition can supply an exact projection rule.
pub fun note-field-selector(d : decl) : div decl
  fun arity(t : expr, n : int) : div int
    match t
      Lam(_,body,_) -> arity(body,n+1)
      Proj(_,_,Bound(0)) -> n
      _ -> 0
  match (d.role,d.definition)
    (Definition(_),Just(body)) ->
      val n = arity(body,0)
      if n>0 then Decl(d.params,d.signature,d.definition,d.role,n) else d
    _ -> d
