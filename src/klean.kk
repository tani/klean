module klean

import std/os/env
import ndjson
import importer

extern fatal(^message : string) : io ()
  c inline "(fprintf(stderr,\"klean: %s\\n\",kk_string_cbuf_borrow(#1,NULL,_ctx)),exit(1))"

pub fun main()
  with catch fn(err){ fatal(err.message) }
  match get-args()
    [path] ->
      val result = fold-file(path,initial(),record)
      if !result.header then throw("empty export")
      println("checked " ++ result.count.show ++ " declarations")
    _ -> fatal("usage: klean FILE.ndjson")
