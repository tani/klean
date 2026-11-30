module universe

import strategy

pub type level
  Zero
  Param(name : int)
  Succ(pred : level)
  Max(left : level, right : level)
  Imax(left : level, right : level)

fun find-parameter(^subst : list<(int,level)>, n : int) : exn level
  match subst
    Cons((name,u),_) | name==n -> u
    Cons(_,rest) -> find-parameter(rest,n)
    Nil -> throw("unbound universe parameter " ++ n.show)

pub fun instantiate(u : level, ^subst : list<(int,level)>) : exn level
  match u
    Zero -> Zero
    Param(n) -> find-parameter(subst,n)
    Succ(v) -> Succ(instantiate(v,subst))
    Max(a,b) -> Max(instantiate(a,subst),instantiate(b,subst))
    Imax(a,b) -> Imax(instantiate(a,subst),instantiate(b,subst))

pub fun same-level(^a : level, ^b : level) : div bool
  match (a,b)
    (Zero,Zero) -> True
    (Param(i),Param(j)) -> i == j
    (Succ(x),Succ(y)) -> same-level(x,y)
    (Max(x,y),Max(z,w)) -> same-level(x,z) && same-level(y,w)
    (Imax(x,y),Imax(z,w)) -> same-level(x,z) && same-level(y,w)
    _ -> False

// A maximum of atoms u+k. The distinguished variable -1 denotes zero.
alias atoms = list<(int,int)>

fun covers(xs : atoms, ys : atoms) : bool
  xs.all fn((x,i))
    ys.any fn((y,j)){ (x == -1 || x == y) && i <= j }

// In an imax guard only zero versus positive matters. Split on a parameter
// only when its status would change a guard. In the positive branch u = v+1.
fun positive(^u : level, ^cases : list<(int,bool)>) : either<int,bool>
  match u
    Zero -> Right(False)
    Succ(_) -> Right(True)
    Param(n) -> match cases.lookup(fn(k){ k == n })
      Just(b) -> Right(b)
      Nothing -> Left(n)
    Imax(_,b) -> positive(b,cases)
    Max(a,b) -> match (positive(a,cases),positive(b,cases))
      (Right(True),_) -> Right(True)
      (_,Right(True)) -> Right(True)
      (Left(n),_) -> Left(n)
      (_,r) -> r

fun polynomial(^u : level, ^cases : list<(int,bool)>, offset : int) : exn either<int,atoms>
  match u
    Zero -> Right([(-1,offset)])
    Param(n) -> match cases.lookup(fn(k){ k == n })
      Nothing -> Right([(n,offset)])
      Just(False) -> Right([(-1,offset)])
      Just(True) -> Right([(n,offset+1)])
    Succ(v) -> polynomial(v,cases,offset+1)
    Imax(a,b) -> match positive(b,cases)
      Left(n) -> Left(n)
      Right(False) -> Right([(-1,offset)])
      Right(True) -> combine(polynomial(a,cases,offset),polynomial(b,cases,offset))
    Max(a,b) -> combine(polynomial(a,cases,offset),polynomial(b,cases,offset))

fun combine(a : either<int,atoms>, b : either<int,atoms>)
  match (a,b)
    (Right(xs),Right(ys)) -> Right(xs ++ ys)
    (Left(n),_) -> Left(n)
    (_,Left(n)) -> Left(n)

fun compare-cases(^a : level, ^b : level, cases : list<(int,bool)>) : <div,exn> bool
  fun split(n)
    compare-cases(a,b,Cons((n,True),cases)) && compare-cases(a,b,Cons((n,False),cases))
  match (polynomial(a,cases,0),polynomial(b,cases,0))
    (Right(xs),Right(ys)) -> covers(xs,ys) && covers(ys,xs)
    (Left(n),_) -> split(n)
    (_,Left(n)) -> split(n)

pub fun equivalent(^a : level, ^b : level) : <exn,div,search> bool
  with proven { same-level(a,b) }
  with implementation { compare-cases(a,b,[]) }
  // Each parameter is either zero or a fresh variable plus one. After fixing
  // those cases, equality of the two maxima is exactly mutual coverage.
  fun parameters(^u : level, acc : list<int>) : div list<int>
    match u
      Zero -> acc
      Param(n) -> if acc.any(fn(m){m==n}) then acc else Cons(n,acc)
      Succ(v) -> parameters(v,acc)
      Max(x,y) -> parameters(y,parameters(x,acc))
      Imax(x,y) -> parameters(y,parameters(x,acc))
  fun all-cases(names : list<int>, cases : list<(int,bool)>) : <div,exn> bool
    match names
      Nil -> compare-cases(a,b,cases)
      Cons(n,ns) -> all-cases(ns,Cons((n,True),cases)) && all-cases(ns,Cons((n,False),cases))
  all-cases(parameters(a,parameters(b,[])),[])
