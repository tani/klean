module nbe

import syntax
import universe
import std/num/int64

pub alias substitution = list<(int,level)>

pub type value
  Natural(number : int, zero : int, successor : int)
  Successors(count : int, zero : int, successor : int, base : suspension, addition : int)
  Projected(owner : int, field : int, record : value)
  VSort(u : level)
  Local(depth : int, annotation : value)
  Global(name : int, us : list<level>)
  Applied(f : value, x : suspension)
  Lambda(binder : closure)
  Product(binder : closure)

// The annotation lives in the outer scope. Only the body sees the argument.
pub struct closure
  annotation : expr
  term : expr
  locals : list<suspension>
  universes : substitution
  // Generated binders have no export identity.
  source : int = -1

// Beta evaluation only needs its lexical environment. A suspension can be
// forced independently of the handler that chooses conversion steps.
pub type suspension
  // A checked let carries its declared type. For a lambda or product binder,
  // the fresh Local already carries the type needed by variable inference.
  Defined(annotation : value, rhs : suspension)
  Ready(result : value)
  Deferred(computation : delayed<<div,exn>,value>)
  From-application(origin : int, slots : int64, locals : list<suspension>,
                   universes : substitution, evaluated : delayed<<div,exn>,value>)

pub inline fun defer(action : () -> <div,exn> value) : suspension
  Deferred(delay(action))

pub inline fun force-value(x : suspension) : <div,exn> value
  match x
    Ready(v) -> v
    Defined(_,rhs) -> rhs.force-value
    Deferred(thunk) -> thunk.force
    From-application(_,_,_,_,thunk) -> thunk.force

pub fun instance-of(d : decl, us : list<level>) : exn substitution
  if d.params.length != us.length then throw("wrong number of universe arguments")
  d.params.zip(us)

fun local-at(^env : list<suspension>, i : int, original : int) : <div,exn> suspension
  match env
    Cons(x,_) | i==0 -> x
    Cons(_,tail) | i>0 -> local-at(tail,i - 1,original)
    _ -> throw("unbound variable " ++ original.show)

// Passing a variable preserves its original suspension. Wrapping it in a new
// delayed lookup at every beta step creates a chain of redundant thunks.
pub fun suspend(e : expr, env : list<suspension>, s : substitution) : <div,exn> suspension
  match e
    Bound(i) -> match local-at(env,i,i)
      Defined(_,rhs) -> rhs
      x -> x
    Const(n,[]) -> Ready(Global(n,[]))
    NatLit(i,z,k) -> Ready(Natural(i,z,k))
    Sort(Zero) -> Ready(VSort(Zero))
    App(_,_,id,slots) | id>=0 && !slots.is-neg -> From-application(id,slots,env,s,delay{evaluate(e,env,s)})
    _ -> defer{evaluate(e,env,s)}

pub fun evaluate(e : expr, env : list<suspension>, s : substitution) : <div,exn> value
  match e
    NatLit(i,z,k) -> Natural(i,z,k)
    Proj(n,i,r) -> Projected(n,i,evaluate(r,env,s))
    Bound(i) -> local-at(env,i,i).force-value
    Sort(u) -> VSort(instantiate(u,s))
    Const(n,us) -> Global(n,us.map(fn(u){ instantiate(u,s) }))
    App(f,x,_,_) -> apply-value(evaluate(f,env,s),suspend(x,env,s))
    Pi(a,b,id) -> Product(Closure(a,b,env,s,id))
    Lam(a,b,id) -> Lambda(Closure(a,b,env,s,id))
    Let(_,x,b) -> evaluate(b,Cons(suspend(x,env,s),env),s)

pub fun domain-of(binder : closure) : <div,exn> value
  evaluate(binder.annotation,binder.locals,binder.universes)

pub fun open-body(c : closure, arg : suspension) : <div,exn> value
  evaluate(c.term,Cons(arg,c.locals),c.universes)

pub fun apply-value(f : value, x : suspension) : <div,exn> value
  match f
    Lambda(b) -> open-body(b,x)
    _ -> Applied(f,x)

pub fun successor-argument(n : int, z : int, k : int, base : suspension, add : int) : suspension
  if n==1 then base else Ready(Successors(n - 1,z,k,base,add))

pub fun spine(v : value, args : list<suspension> = [])
  match v
    Applied(f,x) -> spine(f,Cons(x,args))
    Successors(n,z,k,base,add) -> (Global(k,[]),Cons(successor-argument(n,z,k,base,add),args))
    Natural(i,z,k) -> if i==0 then (Global(z,[]),args) else (Global(k,[]),Cons(Ready(Natural(i - 1,z,k)),args))
    _ -> (v,args)
