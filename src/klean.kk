module klean

import std/os/env
import std/num/int32
import ndjson
import importer
import strategy

extern import
  c file "parallel-inline.c"

extern workers-run(count : int32, work : int32 -> ioc int32) : ioc int32
  c inline "klean_workers(#1,#2,_ctx)"

extern fatal(^message : string) : ioc ()
  c inline "(fprintf(stderr,\"klean: %s\\n\",kk_string_cbuf_borrow(#1,NULL,_ctx)),exit(1))"

val usage = "usage: klean [-J N] [--] FILE.ndjson..."

fun verify(path : string, workers : int)
  val p = Guided(By-height)
  val archive = fold-file(path,initial(),fn(a,row){ record(a,row,p) },True)
  if !archive.header then throw("empty export")
  val jobs = archive.pending.reverse
  val worker-count = min(workers,jobs.length)
  if worker-count>0 then
    val status = workers-run(worker-count.int32,fn(worker){
      with catch fn(err){ fatal(err.message); 1.int32 }
      var index := 0
      jobs.foreach fn(job)
        if index==worker.int then verify-proof(job,p)
        index := (if index+1==worker-count then 0 else index+1)
      0.int32
    })
    if status!=0.int32 then fatal("parallel verification failed for " ++ path)
  println("checked " ++ archive.count.show ++ " declarations")

pub fun main() : ioc ()
  with catch fn(err){ fatal(err.message) }
  val (workers,paths) = match get-args()
    Cons("-J",Cons(n,rest)) -> (n.parse-int.default(0),rest)
    args -> (1,args)
  if workers<=0 || workers>2147483647 then fatal(usage)
  val files = match paths
    Cons("--",rest) -> rest
    _ ->
      if paths.any(fn(path){ path.starts-with("-").is-just }) then fatal(usage)
      paths
  if files.is-empty then fatal(usage)
  files.foreach fn(path) { verify(path,workers) }
