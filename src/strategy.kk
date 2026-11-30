module strategy

pub type unfolding
  By-height
  Projection-first
  Right-first
  Left-first

pub type plan
  Direct
  Guided(order : unfolding)

pub type comparison-phase
  Structural
  Definitions
  Full-conversion

pub type comparison-mode
  Direct-comparison
  Guided-comparison
  Timed-direct
  Timed-guided

pub fun comparison-mode-for(p : plan, timed : bool = False) : comparison-mode
  match p
    Direct -> if timed then Timed-direct else Direct-comparison
    Guided(_) -> if timed then Timed-guided else Guided-comparison

// Kernel rules request work and may offer a sufficient test for equality.
pub effect search
  val current-plan : plan
  val comparison-policy : comparison-mode
  fun checkpoint() : ()
  fun start-comparison-phase() : int
  fun finish-comparison-phase(phase : comparison-phase, started : int) : ()

pub fun interpret(p : plan, action : () -> <search|e> a) : e a
  with handler<search>
    val current-plan = p
    val comparison-policy = comparison-mode-for(p)
    fun checkpoint() ()
    fun start-comparison-phase() 0
    fun finish-comparison-phase(_,_) ()
  action()

inline fun during(phase : comparison-phase, action : () -> <search|e> a) : <search|e> a
  val started = start-comparison-phase()
  val result = action()
  finish-comparison-phase(phase,started)
  result

// Select the proof and its observer together. Ordinary comparison never
// dispatches a clock operation.
pub inline fun proven-by(phase : comparison-phase, test : () -> <search|e> bool, rule : () -> <search|e> bool) : <search|e> bool
  match comparison-policy
    Guided-comparison -> test() || rule()
    Timed-guided -> during(phase,test) || rule()
    _ -> rule()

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
    val comparison-policy = Guided-comparison
    fun start-comparison-phase() 0
    fun finish-comparison-phase(_,_) ()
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
    val comparison-policy = Guided-comparison
    fun start-comparison-phase() 0
    fun finish-comparison-phase(_,_) ()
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
  match comparison-policy
    Direct-comparison -> action()
    Guided-comparison -> height-ordered(action)
    Timed-direct -> during(Full-conversion,action)
    Timed-guided -> during(Full-conversion){ height-ordered(action) }
