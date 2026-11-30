module ndjson

extern import
  c file "ndjson-inline.c"

pub type json
  Obj(fields : list<(string,json)>)
  Arr(items : list<json>)
  Str(text : string)
  Num(number : int)
  Flag(flag : bool)
  Null
  Application-row(id : int, function-id : int, argument : int)
  Binder-row(id : int, is-product : bool, name : int, domain : int, body : int)

extern file-open(^path : string) : fsys intptr_t
  c inline "klean_open(kk_string_cbuf_borrow(#1,NULL,_ctx))"
extern file-close(file : intptr_t) : fsys ()
  c inline "klean_close(#1)"
extern next-row(file : intptr_t) : fsys int
  c inline "kk_integer_from_small(klean_next(#1))"
extern document(file : intptr_t, compact-expressions : bool) : fsys json
  c inline "klean_document(#1,#2,_ctx)"
extern unopened(file : intptr_t) : bool
  c inline "(#1 == 0)"

pub fun fold-file(path : string, initial : a, step : (a,json) -> <div,exn|e> a, compact-expressions : bool = False) : <fsys,div,exn|e> a
  val file = file-open(path)
  if unopened(file) then throw("cannot open " ++ path)
  with on-exit { file-close(file) }
  var line := 1
  with catch fn(err){ throw("line " ++ line.show ++ ": " ++ err.message) }
  fun rows(state)
    match next-row(file)
      0 -> state
      1 ->
        val next = step(state,document(file,compact-expressions))
        line := line + 1
        rows(next)
      -2 -> throw("file read failed")
      _ -> throw("invalid JSON record")
  rows(initial)
