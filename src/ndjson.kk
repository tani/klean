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

extern file-open(^path : string) : fsys intptr_t
  c inline "klean_open(#1,_ctx)"
extern file-close(file : intptr_t) : fsys ()
  c inline "fclose((FILE*)#1)"
extern next-row(file : intptr_t) : fsys intptr_t
  c inline "klean_next(#1,_ctx)"
extern zero-ptr(p : intptr_t) : bool
  c inline "(#1 == 0)"
extern status(p : intptr_t) : int
  c inline "kk_integer_from_small(#1 < 0 ? #1 : 0)"
extern release(p : intptr_t) : fsys ()
  c inline "json_decref((json_t*)#1)"
extern kind(p : intptr_t) : int
  c inline "kk_integer_from_small(json_typeof((json_t*)#1))"
extern as-string(p : intptr_t) : string
  c inline "klean_string(#1,_ctx)"
extern as-int(p : intptr_t) : int
  c inline "kk_integer_from_int64(json_integer_value((json_t*)#1),_ctx)"
extern first-field(p : intptr_t) : intptr_t
  c inline "((intptr_t)json_object_iter((json_t*)#1))"
extern next-field(p : intptr_t, i : intptr_t) : intptr_t
  c inline "((intptr_t)json_object_iter_next((json_t*)#1,(void*)#2))"
extern field-name(i : intptr_t) : string
  c inline "kk_string_alloc_from_utf8n(json_object_iter_key_len((void*)#1),json_object_iter_key((void*)#1),_ctx)"
extern field-value(i : intptr_t) : intptr_t
  c inline "((intptr_t)json_object_iter_value((void*)#1))"
extern array-len(p : intptr_t) : int
  c inline "kk_integer_from_size_t(json_array_size((json_t*)#1),_ctx)"
extern item(p : intptr_t, i : int) : intptr_t
  c inline "((intptr_t)json_array_get((json_t*)#1,kk_integer_clamp_ssize_t(#2,_ctx)))"

fun decode(p : intptr_t) : <div,exn> json
  match kind(p)
    0 ->
      fun fields(i : intptr_t) : <div,exn> list<(string,json)>
        if zero-ptr(i) then [] else Cons((field-name(i),decode(field-value(i))),fields(next-field(p,i)))
      Obj(fields(first-field(p)))
    1 ->
      fun items(i : int, acc : list<json>) : <div,exn> list<json>
        if i < 0 then acc else items(i - 1,Cons(decode(item(p,i)),acc))
      Arr(items(array-len(p) - 1,[]))
    2 -> Str(as-string(p))
    3 -> Num(as-int(p))
    5 -> Flag(True)
    6 -> Flag(False)
    7 -> Null
    _ -> throw("expected an integer JSON number")

pub fun fold-file<a>(path : string, initial : a, step : (a,json) -> <div,exn> a) : <fsys,div,exn> a
  val file = file-open(path)
  if zero-ptr(file) then throw("cannot open " ++ path)
  with on-exit { file-close(file) }
  loop(file,initial,1,step)

fun loop(file : intptr_t, state : a, line : int, step : (a,json) -> <div,exn> a) : <fsys,div,exn> a
    val row = next-row(file)
    if zero-ptr(row) then state else
      val next = try-exn-prepend("line " ++ line.show)
        match status(row)
          -1 -> throw("invalid JSON record")
          -2 -> throw("file read failed")
          _ ->
            with on-exit { release(row) }
            step(state,decode(row))
      loop(file,next,line+1,step)
