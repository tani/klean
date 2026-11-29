module strategy

import std/core/unsafe

pub type unfolding
  By-height
  Projection-first
  Right-first
  Left-first

pub type plan
  Direct
  Guided(order : unfolding)

// Kernel rules request work and may offer a sufficient test for equality.
pub effect search
  val current-plan : plan
  fun checkpoint() : ()

pub fun interpret(p : plan, action : () -> <search|e> a) : e a
  with handler<search>
    val current-plan = p
    fun checkpoint() ()
  action()

// Both alternatives are thunks. A handler selects one before it runs.
pub inline fun implementation(by-rule : () -> <search|e> a, fast : () -> <search|e> a) : <search|e> a
  match current-plan
    Direct -> by-rule()
    Guided(_) -> fast()

pub inline fun shortcut(test : () -> <search|e> bool) : <search|e> bool
  implementation(fn(){False},test)

pub inline fun shared(x : a, y : a) : search bool
  shortcut{unsafe-ptr-eq(x,y)}

pub fun shallow(test : int -> <search|e> bool) : <search|e> bool
  shortcut{test(8)}

// Ask for ranks only when the active order uses them.
fun prefer-right(left : bool -> <search|e> int, right : bool -> <search|e> int) : <search|e> bool
  match current-plan
    Direct -> False
    Guided(Left-first) -> False
    Guided(Right-first) -> True
    Guided(Projection-first) -> right(True) > left(True)
    Guided(By-height) -> right(False) > left(False)

// One delta step in a pair, preserving the orientation of the judgment.
pub fun unfold-pair(l : a, r : a, rank : (a,bool) -> <div,exn,search> int,
                    reduce : a -> <div,exn,search> maybe<a>) : <div,exn,search> maybe<(a,a)>
  fun from-left(){ reduce(l).map(fn(w){(w,r)}) }
  fun from-right(){ reduce(r).map(fn(w){(l,w)}) }
  fun first(f,g)
    match f()
      Nothing -> g()
      found -> found
  if prefer-right(fn(p){rank(l,p)},fn(p){rank(r,p)}) then first(from-right,from-left)
                                                   else first(from-left,from-right)

effect cutoff
  final ctl exhausted() : a

fun attempt(order : unfolding, budget : int, action : () -> <div,exn,search> a) : <div,exn> maybe<a>
  with final ctl exhausted() Nothing
  var left := budget
  with handler<search>
    val current-plan = Guided(order)
    fun checkpoint()
      left := left - 1
      if left <= 0 then exhausted()
  Just(action())

// Bound an optional proof independently of the enclosing comparison. A miss
// or a cutoff leaves the original judgment to the ordinary kernel rules.
pub fun probe(budget : int, test : () -> <div,exn,search> bool) : <div,exn,search> bool
  shortcut(fn(){attempt(Left-first,budget,test).default(False)})

// A completed negative judgment is final too. Only a cutoff schedules a retry.
pub fun conversion(action : () -> <div,exn,search> bool) : <div,exn,search> bool
  fun go(budget : int) : <div,exn> bool
    fun orders(modes : list<unfolding>) : <div,exn> bool
      match modes
        Nil -> go(budget*2)
        Cons(order,rest) -> match attempt(order,budget,action)
          Just(ok) -> ok
          Nothing -> orders(rest)
    orders([By-height,Projection-first,Right-first,Left-first])
  match current-plan
    Direct -> action()
    Guided(_) -> go(512)
