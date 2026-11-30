module klean

import std/os/env
import ndjson
import importer
import strategy

extern fatal(^message : string) : io ()
  c inline "(fprintf(stderr,\"klean: %s\\n\",kk_string_cbuf_borrow(#1,NULL,_ctx)),exit(1))"

fun verify(path : string, p : plan)
  val compact-expressions = interpret(p)
    with implementation { True }
    False
  val result = fold-file(path,initial(),fn(a,row){ record(a,row,p) },compact-expressions)
  if !result.header then throw("empty export")
  println("checked " ++ result.count.show ++ " declarations")

pub fun main()
  with catch fn(err){ fatal(err.message) }
  match get-args()
    [path] -> verify(path,Guided(By-height))
    ["--theory",path] -> verify(path,Direct)
    _ -> fatal("usage: klean [--theory] FILE.ndjson")
