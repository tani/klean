module klean

import std/os/env
import ndjson
import importer
import strategy
import profiling

extern fatal(^message : string) : io ()
  c inline "(fprintf(stderr,\"klean: %s\\n\",kk_string_cbuf_borrow(#1,NULL,_ctx)),exit(1))"

val usage = "usage: klean [--theory] [--profile] FILE.ndjson"

val shard-usage = "usage: klean --proof-shard INDEX WORKERS FILE.ndjson"

fun verify(path : string, p : plan, profile : bool = False,
           proofs : proof-selection = All-proofs)
  if path=="--theory" || path=="--profile" then return fatal(usage)
  val compact-expressions = interpret(p)
    with implementation { True }
    False
  val result = if profile then profiled-file(path,p,compact-expressions) else
    fold-file(path,initial(),fn(a,row){ record(a,row,p,proofs) },compact-expressions)
  if !result.header then throw("empty export")
  val status = match proofs
    All-proofs -> "checked"
    Proof-shard(_,_) -> "scanned"
  println(status ++ " " ++ result.count.show ++ " declarations")

fun verify-shard(index : string, workers : string, path : string)
  match (index.parse-int,workers.parse-int)
    (Just(i),Just(n)) | i >= 0 && i < n ->
      verify(path,Guided(By-height),proofs=Proof-shard(i,n))
    _ -> fatal(shard-usage)

pub fun main()
  with catch fn(err){ fatal(err.message) }
  match get-args()
    ["--proof-shard",index,workers,path] -> verify-shard(index,workers,path)
    [path] -> verify(path,Guided(By-height))
    ["--theory",path] -> verify(path,Direct)
    ["--profile",path] -> verify(path,Guided(By-height),True)
    ["--theory","--profile",path] -> verify(path,Direct,True)
    ["--profile","--theory",path] -> verify(path,Direct,True)
    _ -> fatal(usage)
