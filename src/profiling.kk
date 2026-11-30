module profiling

import importer
import ndjson
import strategy
import std/num/int64

extern import
  c file "profiling-inline.c"

extern process-micros() : ndet int64
  c "klean_process_us"

extern report(^line : string) : console ()
  c inline "fprintf(stderr,\"%s\\n\",kk_string_cbuf_borrow(#1,NULL,_ctx))"

fun now-us() : <ndet,exn> int
  val time = process-micros().int
  if time<0 then throw("process CPU clock unavailable") else time

struct group
  kind : string
  records : int
  micros : int

struct sample
  micros : int
  kind : string
  name : string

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
  val start = now-us()
  val checked = fold-file(path,initial(),fn(a,row){
    match row
      Obj([(tag,info)]) | a.header ->
        val before = now-us()
        val next = record(a,row,p)
        val elapsed = now-us() - before
        groups := account(groups,tag,elapsed)
        top := slowest(top,Sample(elapsed,tag,declaration-label(next,tag,info)),10)
        next
      _ -> record(a,row,p)
  },compact)
  if !checked.header then throw("empty export")
  val total = now-us() - start
  val declarations = groups.foldl(0,fn(n,g){n+g.micros})
  report("profile\tprocess_cpu_us\t" ++ total.show)
  report("profile\tdeclaration_us\t" ++ declarations.show)
  report("profile\tother_us\t" ++ (total - declarations).show)
  groups.foreach fn(g)
    report("kind\t" ++ g.kind ++ "\t" ++ g.records.show ++ "\t" ++ g.micros.show)
  top.foreach fn(s)
    report("slow\t" ++ s.micros.show ++ "\t" ++ s.kind ++ "\t" ++ s.name.show)
  checked
