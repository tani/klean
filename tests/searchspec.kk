module searchspec

import strategy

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

pub fun main()
  val direct = interpret(Direct)
    conversion
      if shortcut(fn(){throw("direct evaluated the shortcut")}) then False else
        implementation(fn(){True},fn(){throw("direct evaluated the fast branch")})
  if !direct then throw("direct comparison failed")
  val guided = interpret(Guided(By-height))
    conversion{competing()}
  if !guided then throw("cutoff discarded a successful alternative")
  val error = try
    interpret(Guided(By-height)){conversion{throw("kernel error")}}
  match error
    Error(err) | err.message == "kernel error" -> ()
    _ -> throw("expected the original kernel error")
