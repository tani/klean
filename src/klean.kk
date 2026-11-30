module klean

import std/os/env
import std/num/int32
import std/num/int64
import ndjson
import importer
import strategy

extern import
  c file "parallel-inline.c"

extern workers-run(count : int32, size : int64, work : int64 -> ioc int32) : ioc int32
  c inline "klean_workers(#1,#2,#3,_ctx)"

extern fatal(^message : string) : ioc ()
  c inline "(fprintf(stderr,\"klean: %s\\n\",kk_string_cbuf_borrow(#1,NULL,_ctx)),exit(1))"

extern proof-error(^message : string) : ioc ()
  c inline "(fprintf(stderr,\"klean: %s\\n\",kk_string_cbuf_borrow(#1,NULL,_ctx)),kk_Unit)"

val usage = "usage: klean [-J N] [--] FILE.ndjson..."

fun verify(path : string, workers : int)
  val p = Guided(By-height)
  val archive = fold-file(path,initial(),fn(a,row){ record(a,row,p) })
  if !archive.header then throw("empty export")
  val checked = archive.count
  val jobs = archive.pending.reverse.vector
  val worker-count = min(workers,jobs.length)
  if worker-count>0 then
    val status = workers-run(worker-count.int32,jobs.length.int64,fn(index){
      with catch fn(err){ proof-error(err.message); 1.int32 }
      verify-proof(jobs[index.int],p)
      0.int32
    })
    if status!=0.int32 then fatal("proof verification failed for " ++ path)
  println("checked " ++ checked.show ++ " declarations")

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
