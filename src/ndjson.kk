module ndjson

import std/core/bytes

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

extern read-source(file : intptr_t) : fsys maybe<bytes>
  c inline "klean_read_source(#1,_ctx)"

extern source-next(file : intptr_t, ^source : bytes, offset : ssize_t) : fsys ssize_t
  c inline "klean_source_next(#1,#2,#3,_ctx)"

extern common-prefix(^left : bytes, ^right : bytes) : ssize_t
  c inline "klean_common_prefix(#1,#2,_ctx)"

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

struct bookmark<a>
  offset : int
  records : int
  state : a

abstract struct replay<a>
  source : bytes
  bookmarks : list<bookmark<a>>

val bookmark-interval = 65536

// States are produced only by successful folds over the identical byte
// prefix. Keep the usable checkpoints in descending order of file offset.
pub fun fold-reusing(path : string, initial : a, prior : maybe<replay<a>>,
                     step : (a,json) -> <div,exn|e> a, compact : bool) : <fsys,div,exn|e> (a,replay<a>,int)
  val file = file-open(path)
  if unopened(file) then throw("cannot open " ++ path)
  with on-exit { file-close(file) }
  val source = match read-source(file)
    Just(input) -> input
    Nothing -> throw("cannot read " ++ path)
  val size = source.length
  val retained = match prior
    Just(Replay(previous,bookmarks)) ->
      val prefix-size = common-prefix(source,previous).int
      bookmarks.drop-while(fn(b){b.offset>prefix-size})
    Nothing -> []
  val start = retained.head(Bookmark(0,0,initial))
  var line := start.records + 1
  with catch fn(err){ throw("line " ++ line.show ++ ": " ++ err.message) }
  fun rows(state, offset, saved, due)
    if offset==size then return (state,Replay(source,saved),start.records)
    val end = source-next(file,source,offset.ssize_t).int
    if end<0 then throw(if end == -1 then "invalid JSON record" else "file read failed")
    val updated = step(state,document(file,compact))
    val records = line
    line := line + 1
    // An unterminated last record is not a complete prefix of a longer
    // record. Leave it for the next file to check even if its bytes match.
    if (end==size || records==due) && source[end - 1]==10 then
      rows(updated,end,Cons(Bookmark(end,records,updated),saved),records + bookmark-interval)
    else rows(updated,end,saved,due)
  rows(start.state,start.offset,retained,start.records + bookmark-interval)
