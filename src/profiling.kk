module profiling

import importer
import ndjson
import strategy
import std/num/int64

extern import
  c file "profiling-inline.c"

extern process-micros() : ndet int64
  c "klean_process_us"

extern monotonic-nanos() : ndet int64
  c "klean_monotonic_ns"

extern report(^line : string) : console ()
  c inline "fprintf(stderr,\"%s\\n\",kk_string_cbuf_borrow(#1,NULL,_ctx))"

fun now-us() : <ndet,exn> int
  val time = process-micros().int
  if time<0 then throw("process CPU clock unavailable") else time

fun now-ns() : <ndet,exn> int
  val time = monotonic-nanos().int
  if time<0 then throw("monotonic clock unavailable") else time

struct group
  kind : string
  records : int
  micros : int

struct sample
  micros : int
  kind : string
  name : string
  conversions : int
  conversion-nanos : int

fun account(groups : list<group>, tag : string, elapsed : int) : list<group>
  match groups
    Nil -> [Group(tag,1,elapsed)]
    Cons(g,rest) | g.kind==tag -> Cons(Group(tag,g.records+1,g.micros+elapsed),rest)
    Cons(g,rest) -> Cons(g,account(rest,tag,elapsed))

fun slowest(top : list<sample>, item : sample, remaining : int) : list<sample>
  if remaining==0 then [] else match top
    Nil -> [item]
    Cons(x,_) | item.micros>x.micros -> Cons(item,top.take(remaining - 1))
    Cons(x,xs) -> Cons(x,slowest(xs,item,remaining - 1))

pub fun profiled-file(path : string, p : plan, compact : bool)
  var groups : list<group> := []
  var top : list<sample> := []
  val phases = ["structural","definitions","full-conversion"]
  val full = 2
  var calls := vector(phases.length,0)
  var nanos := vector(phases.length,0)
  fun check-declaration(a : archive, row : json)
    with handler<search>
      val current-plan = p
      val comparison-policy = comparison-mode-for(p,True)
      fun checkpoint() ()
      fun start-comparison-phase() now-ns()
      fun finish-comparison-phase(phase,started)
        val elapsed = now-ns() - started
        val i = match phase
          Structural -> 0
          Definitions -> 1
          Full-conversion -> full
        calls[i] := calls[i] + 1
        nanos[i] := nanos[i] + elapsed
    record-json(a,row)
  val start = now-us()
  val checked = fold-file(path,initial(),fn(a,row){
    match row
      Obj([(tag,info)]) | a.header ->
        val previous-calls = calls[full]
        val previous-nanos = nanos[full]
        val before = now-us()
        val next = check-declaration(a,row)
        val elapsed = now-us() - before
        groups := account(groups,tag,elapsed)
        val item = Sample(elapsed,tag,declaration-label(next,tag,info),
                          calls[full] - previous-calls,nanos[full] - previous-nanos)
        top := slowest(top,item,10)
        next
      _ -> record(a,row,p)
  },compact)
  if !checked.header then throw("empty export")
  val total = now-us() - start
  val declarations = groups.foldl(0,fn(n,g){n+g.micros})
  report("profile\tprocess_cpu_us\t" ++ total.show)
  report("profile\tdeclaration_us\t" ++ declarations.show)
  report("profile\tother_us\t" ++ (total - declarations).show)
  phases.foreach-indexed fn(i,phase)
    report("comparison\t" ++ phase ++ "\t" ++ calls[i].show ++ "\t" ++ nanos[i].show)
  groups.foreach fn(g)
    report("kind\t" ++ g.kind ++ "\t" ++ g.records.show ++ "\t" ++ g.micros.show)
  top.foreach fn(s)
    report("slow\t" ++ s.micros.show ++ "\t" ++ s.kind ++ "\t" ++ s.name.show)
    report("slow-conversion\t" ++ s.conversions.show ++ "\t" ++ s.conversion-nanos.show ++ "\t" ++ s.name.show)
  checked
