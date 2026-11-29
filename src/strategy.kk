module strategy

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

// In "with implementation { fast }", Koka passes the following rule as the
// last, delayed argument. Direct interprets only that rule.
pub inline fun implementation(fast : () -> <search|e> a, rule : () -> <search|e> a) : <search|e> a
  match current-plan
    Direct -> rule()
    Guided(_) -> fast()

pub inline fun known(candidate : () -> <search|e> maybe<a>, rule : () -> <search|e> a) : <search|e> a
  with implementation
    match candidate()
      Just(answer) -> answer
      Nothing -> rule()
  rule()

pub inline fun proven(test : () -> <search|e> bool, rule : () -> <search|e> bool) : <search|e> bool
  with implementation { test() || rule() }
  rule()

pub inline fun first-step(candidate : () -> <search|e> maybe<a>, rule : () -> <search|e> maybe<a>) : <search|e> maybe<a>
  with known { candidate().map(Just) }
  rule()

// Score a side only when its operand changes. Fixed orders use small
// constant scores, leaving the actual height of both operands untouched.
pub inline fun unfolding-score(right : bool, rank : bool -> <search|e> int) : <search|e> int
  match current-plan
    Guided(Projection-first) -> rank(True)
    Guided(By-height) -> rank(False)
    Guided(Right-first) -> if right then 1 else 0
    _ -> 0

// Ask for ranks only when the active order uses them.
pub fun prefer-right(left : bool -> <search|e> int, right : bool -> <search|e> int) : <search|e> bool
  unfolding-score(True,right) > unfolding-score(False,left)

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
  with implementation { attempt(Left-first,budget,test).default(False) }
  False

effect ctl try-other-orders(budget : int) : ()

fun height-ordered(action : () -> <div,exn,search> bool) : <div,exn> bool
  fun alternatives(orders : list<unfolding>, budget : int) : <div,exn> maybe<bool>
    match orders
      Nil -> Nothing
      Cons(order,rest) ->
        match attempt(order,budget,action)
          Just(answer) -> Just(answer)
          Nothing -> alternatives(rest,budget)
  // Try every order at the first boundary. When the budget grows, rotate
  // through them so each receives more time without restarting all three.
  val orders = [Projection-first,Right-first,Left-first]
  fun after(order : unfolding) : unfolding
    match order
      Projection-first -> Right-first
      Right-first -> Left-first
      _ -> Projection-first
  var next := Projection-first
  with ctl try-other-orders(budget)
    val result = if budget==512 then alternatives(orders,budget) else
      val order = next
      next := after(order)
      attempt(order,budget,action)
    match result
      Just(answer) -> answer
      Nothing -> resume(())
  var alternate := 512
  var left := alternate * 8
  with handler<search>
    val current-plan = Guided(By-height)
    fun checkpoint()
      left := left - 1
      if left<=0 then
        try-other-orders(alternate)
        left := alternate * 8
        alternate := alternate * 2
  action()

// A completed negative judgment is final too. At a budget boundary, test
// the other orders while keeping the height-ordered computation suspended.
pub fun conversion(action : () -> <div,exn,search> bool) : <div,exn,search> bool
  match current-plan
    Direct -> action()
    Guided(_) -> height-ordered(action)
