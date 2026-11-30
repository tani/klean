module searchspec

import strategy
import kernel
import nbe
import shortcuts
import table
import universe
import std/num/int64

fun diverge() : <div,search> maybe<int>
  checkpoint()
  diverge()

// The left branch has no normal form. A projection-first retry can reduce
// the right branch in one step and finish the judgment.
fun competing() : <div,exn,search> bool
  val pair = unfold-pair(0,1,fn(x,projections){if projections then x else 0},
    fn(x){if x==0 then diverge() else Just(2)})
  match pair
    Just((0,2)) -> True
    _ -> False

// Every smaller alternative exhausts its budget before the main
// computation can reach this result.
fun spends(n : int, answer : bool) : <div,search> bool
  checkpoint()
  if n==0 then answer else spends(n - 1,answer)

// Compare closed, well-typed terms by both interpreters. The last three
// judgments differ in the iteration count, function and seed respectively.
fun iterations(p : plan) : <div,exn> ()
  with interpret(p)
  fun c(n){Const(n,[])}
  fun ax(g,n,t){declare(g,n,Decl([],t,Nothing,Ordinary),Nothing)}
  fun defn(g,n,t,e){declare(g,n,Decl([],t,Just(e),Definition(1)),Just(e))}
  val t = c(1)
  val endo = Pi(t,t)
  val ty = Pi(endo,endo)
  val base = ax(Empty,1,Sort(Succ(Zero)))
  val ops = ax(ax(base,2,endo),3,endo)
  val seeds = ax(ax(ops,4,t),5,t)
  fun power(n : int) : div expr
    if n==0 then Bound(0) else App(Bound(1),power(n - 1))
  val two = defn(seeds,6,ty,Lam(endo,Lam(t,power(2))))
  val three = defn(two,7,ty,Lam(endo,Lam(t,power(3))))
  val four = defn(three,8,ty,Lam(endo,Lam(t,power(4))))
  val twice = App(c(6),Bound(1))
  val g = defn(four,9,ty,Lam(endo,Lam(t,App(App(c(6),twice),Bound(0)))))
  fun term(n,f,x){App(c(2),App(App(c(n),c(f)),c(x)))}
  val lhs = term(9,2,4)
  fun agrees(rhs){checked-equivalent(g,[],lhs,rhs)}
  if !agrees(term(8,2,4)) || agrees(term(7,2,4)) || agrees(term(8,3,4)) || agrees(term(8,2,5)) then
    throw("invalid iterator comparison")

fun records(p : plan) : <div,exn> ()
  with interpret(p)
  fun c(n){Const(n,[])}
  val t = c(1)
  val r = c(2)
  val base = declare(Empty,1,Decl([],Sort(Succ(Zero)),Nothing,Ordinary),Nothing)
  val family = declare(base,2,Decl([],Sort(Succ(Zero)),Nothing,Family(0,[3],0)),Nothing)
  val ctor = declare(family,3,Decl([],Pi(t,Pi(t,r)),Nothing,Structure-ctor(2,2)),Nothing)
  val g = declare(ctor,4,Decl([],Pi(r,r),Nothing,Ordinary),Nothing)
  fun wrap(body){Lam(r,App(c(4),body))}
  fun copy(i,j){wrap(App(App(c(3),Proj(2,i,Bound(0))),Proj(2,j,Bound(0))))}
  val lhs = wrap(Bound(0))
  if !checked-equivalent(g,[],lhs,copy(0,1)) || checked-equivalent(g,[],lhs,copy(1,0)) then
    throw("invalid record eta comparison")

// Both contexts share a lambda and an application at the same depth.
// Their results depend on the surrounding P or Q binder.
fun shared-contexts(p : plan, valid : bool) : <div,exn> ()
  with interpret(p)
  val prop = Sort(Zero)
  val left = Const(1,[])
  val right = Const(2,[])
  fun ax(g,n,ty){declare(g,n,Decl([],ty,Nothing,Ordinary),Nothing)}
  val g = ax(ax(Empty,1,prop),2,prop)
  val call = App(Lam(prop,App(Bound(2),Bound(1),42,6.int64),43),left)
  fun body(t){ Lam(Pi(t,t),Lam(t,call)) }
  fun arrow(t,r){ Pi(Pi(t,t),Pi(t,r)) }
  val combine = Pi(arrow(left,left),Pi(arrow(right,if valid then right else left),left))
  val env = ax(g,3,combine)
  val e = App(App(Const(3,[]),body(left)),body(right))
  val _ = declare(env,4,Decl([],left,Just(e),Definition(1)),Just(e))
  ()

fun dependent-captures(p : plan) : <div,exn> ()
  with interpret(p)
  with declaration-typing-scope
  with typing-scope
  // The same variable x : A occurs at level 1 in both contexts.
  // Its annotation refers to A at level 0, whose sort changes.
  fun classifier(u)
    val a = Local(0,VSort(u))
    val x = Local(1,a)
    with shared-open-type(17,1.int64,[Ready(x),Ready(a)],2)
    match x
      Local(_,Local(_,ty)) -> ty
      _ -> throw("expected x : A")
  val first = classifier(Zero)
  val second = classifier(Succ(Zero))
  match (first,second)
    (VSort(Zero),VSort(Succ(Zero))) -> ()
    _ -> throw("reused a dependent type across different universes")

// One source node can occur in different environments or at different
// universe instances even when it has the same de Bruijn level.
fun suspended-captures(p : plan) : <div,exn> ()
  with interpret(p)
  with declaration-typing-scope
  with typing-scope
  fun compare-instances(id : int, annotation : level -> <div,exn> value)
    fun classify(u)
      val x = Ready(Local(1,annotation(u)))
      with shared-open-type(id,1.int64,[x],2)
      VSort(u)
    val first = classify(Zero)
    val second = classify(Succ(Zero))
    match (first,second)
      (VSort(Zero),VSort(Succ(Zero))) -> ()
      _ -> throw("reused a capture with a different type")
  fun bound-by(u){ [Ready(Local(0,VSort(u)))] }
  fun binder(e,u){ evaluate(e,bound-by(u),[]) }
  compare-instances(21,fn(u){binder(Pi(Bound(0),Sort(Zero),101),u)})
  compare-instances(22,fn(u){binder(Pi(Sort(Zero),Bound(1),102),u)})
  compare-instances(23,fn(u){
    evaluate(Pi(Sort(Param(5)),Sort(Zero),103),[],[(5,u)])
  })
  fun application(slots,env,sub)
    val arg = From-application(104,slots,env,sub,delay{throw("forced a captured argument")})
    Applied(Global(6,[]),arg)
  compare-instances(24,fn(u){application(1.int64,bound-by(u),[])})
  compare-instances(25,fn(u){application(0.int64,[],[(5,u)])})

// A shared lambda must still be checked at each distinct expected type.
fun shared-lambda-type(p : plan, valid : bool) : <div,exn> ()
  with interpret(p)
  val prop = Sort(Zero)
  val left = Const(1,[])
  val right = Const(2,[])
  fun ax(g,n,ty){declare(g,n,Decl([],ty,Nothing,Ordinary),Nothing)}
  val g = ax(ax(Empty,1,prop),2,prop)
  val first = Pi(left,left)
  val second = Pi(left,if valid then left else right)
  val env = ax(g,3,Pi(first,Pi(second,left)))
  val identity = Lam(left,Bound(0),42)
  val e = App(App(Const(3,[]),identity),identity)
  val _ = declare(env,4,Decl([],left,Just(e),Definition(1)),Just(e))
  ()

// Reification opens the inner binder under a fresh variable. Its annotation
// still refers to the type parameter supplied by the outer binder.
fun dependent-binders(p : plan) : <div,exn> ()
  with interpret(p)
  val universe = Sort(Succ(Param(1)))
  val identity = Lam(universe,Lam(Bound(0),Bound(0)))
  val inferred = inferred-expression(Empty,identity,[1])
  fun agrees(domain){checked-equivalent(Empty,[1],inferred,Pi(universe,Pi(domain,Bound(1))))}
  if !agrees(Bound(0)) || agrees(universe) then throw("incorrect captured binder domain")

fun binder-conversion(p : plan, count : int) : <div,exn> ()
  with interpret(p)
  val t = Const(1,[])
  fun ax(g,n,ty){declare(g,n,Decl([],ty,Nothing,Ordinary),Nothing)}
  val g = ax(ax(ax(ax(Empty,1,Sort(Succ(Zero))),2,t),3,t),4,Pi(t,t))
  fun wrap(n : int, body : expr) : div expr
    if n==0 then body else Lam(t,wrap(n - 1,body))
  val left = wrap(count,Const(2,[]))
  if checked-equivalent(g,[],left,wrap(count,Const(3,[]))) then throw("unequal lambda bodies")
  val f = Const(4,[])
  if !checked-equivalent(g,[],Lam(t,App(f,Bound(0))),f) then throw("function eta failed")

fun transparent-heads(p : plan) : <div,exn> ()
  with interpret(p)
  val t = Const(1,[])
  fun ax(g,n,ty){declare(g,n,Decl([],ty,Nothing,Ordinary),Nothing)}
  val base = ax(ax(ax(Empty,1,Sort(Succ(Zero))),2,t),3,t)
  fun constant(g,n,x)
    val body = Lam(t,Const(x,[]))
    declare(g,n,Decl([],Pi(t,t),Just(body),Definition(1)),Just(body))
  val defs = constant(constant(constant(base,4,2),5,2),6,3)
  val g = declare(defs,7,Decl([],Pi(t,t),Nothing,Ordinary),Just(Lam(t,Const(2,[]))))
  fun term(f,x){ App(Const(f,[]),Const(x,[])) }
  fun agrees(f){ checked-equivalent(g,[],term(4,2),term(f,3)) }
  if !agrees(5) || agrees(6) || agrees(7) then throw("invalid transparent head comparison")

fun let-contexts(p : plan) : <div,exn> ()
  with interpret(p)
  val universe = Sort(Succ(Zero))
  val t = Const(1,[])
  val u = Const(2,[])
  fun ax(g,n,ty){declare(g,n,Decl([],ty,Nothing,Ordinary),Nothing)}
  val g = ax(ax(ax(Empty,1,universe),2,universe),3,t)
  // let A : Type := T; let a : A := x; fun (_ : U) => a
  val term = Let(universe,t,Let(Bound(0),Const(3,[]),Lam(u,Bound(1))))
  val ty = Pi(u,t)
  val inferred = inferred-expression(g,term,[])
  if !checked-equivalent(g,[],inferred,ty) then throw("incorrect let type")
  fun check(result){ declare(g,4,Decl([],result,Just(term),Definition(1)),Just(term)) }
  val _ = check(ty)
  val wrong = try{check(Pi(u,u))}
  match wrong
    Error(_) -> ()
    Ok(_) -> throw("lost a let annotation under a lambda")

pub fun main()
  binder-conversion(Direct,3)
  binder-conversion(Guided(By-height),24)
  [Direct,Guided(By-height)].foreach fn(p)
    dependent-captures(p)
    suspended-captures(p)
    let-contexts(p)
    dependent-binders(p)
    transparent-heads(p)
    shared-contexts(p,True)
    val rejected = try { shared-contexts(p,False) }
    match rejected
      Ok(_) -> throw("reused an application under a different binder")
      Error(_) -> ()
    shared-lambda-type(p,True)
    val wrong-type = try{shared-lambda-type(p,False)}
    match wrong-type
      Ok(_) -> throw("accepted a shared lambda at a different type")
      Error(_) -> ()
  iterations(Direct)
  iterations(Guided(By-height))
  records(Direct)
  records(Guided(By-height))
  val neg = interpret(Guided(By-height))
    with known { Just(False) }
    throw("known answer evaluated fallback")
  if neg then throw("lost negative answer")
  val miss = interpret(Guided(By-height))
    with known { Nothing }
    with proven { False }
    True
  if !miss then throw("miss discarded fallback")
  val step = interpret(Guided(By-height))
    with first-step { Nothing }
    with first-step { Just(3) }
    throw("successful reduction evaluated fallback")
  if step.default(0) != 3 then throw("lost reduction")
  val direct = interpret(Direct)
    conversion
      with known { throw("direct evaluated the candidate") }
      with proven { throw("direct evaluated the shortcut") }
      with implementation { throw("direct evaluated the fast branch") }
      True
  if !direct then throw("direct comparison failed")
  if interpret(Direct,fn(){probe(8,fn(){throw("direct ran a probe")})}) then throw("unexpected shortcut")
  if interpret(Guided(By-height),fn(){probe(8,fn(){diverge().is-just})}) then throw("cutoff proved equality")
  val guided = interpret(Guided(By-height))
    conversion{competing()}
  if !guided then throw("cutoff discarded a successful alternative")
  val finished = interpret(Guided(By-height)){conversion{spends(5000,True)}}
  val unequal = interpret(Guided(By-height)){conversion{spends(5000,False)}}
  if !finished || unequal then throw("resumed comparison lost its answer")
  val late = interpret(Guided(By-height))
    conversion
      match current-plan
        Guided(Left-first) -> spends(3000,False)
        _ -> diverge().is-just
  if late then throw("a later unfolding order lost a completed negative answer")
  val error = try
    interpret(Guided(By-height)){conversion{throw("kernel error")}}
  match error
    Error(err) | err.message == "kernel error" -> ()
    _ -> throw("expected the original kernel error")
