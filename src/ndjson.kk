module ndjson

import std/os/file
import std/os/path
import std/core/bytes
import symbols

pub type json
  Obj(fields : list<(string,json)>)
  Arr(items : list<json>)
  Str(text : string)
  Num(number : int)
  Flag(flag : bool)
  Null
  Application-row(id : int, function-id : int, argument : int)
  Binder-row(id : int, is-product : bool, name : int, domain : int, body : int)

fun invalid() : exn a
  throw("invalid JSON record")

inline fun peek-byte(^b : bytes, i : int, end : int) : exn int
  if i < end then b[i] else -1

// LF delimits records even inside arrays and objects.
fun spaces(^b : bytes, i : int, end : int) : <div,exn> int
  match peek-byte(b,i,end)
    9 -> spaces(b,i+1,end)
    13 -> spaces(b,i+1,end)
    32 -> spaces(b,i+1,end)
    _ -> i

inline fun digit(c : int)
  c >= 48 && c <= 57

value struct number-range(number : int, after : int)

// The caller checks the signed range, including the magnitude of INT64_MIN.
fun decimal(^b : bytes, i : int, end : int) : <div,exn> number-range
  fun digits(j,n)
    val c = peek-byte(b,j,end)
    if !digit(c) then Number-range(n,j)
    elif j - i >= 19 then Number-range(-1,i)
    else digits(j+1,n*10 + (c - 48))
  val first = peek-byte(b,i,end)
  if first == 48 then Number-range(0,i+1)
  elif digit(first) then digits(i+1,first - 48)
  else Number-range(-1,i)

fun matches(b : bytes, i : int, word : string) : bool
  val n = word.bytes.length
  b.substring(i,n) == word

fun compact-row(b : bytes, start : int, end : int) : <div,exn> maybe<(json,int)>
  var pos := start
  fun take(word : string)
    if !matches(b,pos,word) then return False
    pos := pos + word.bytes.length
    True
  fun index()
    val Number-range(n,after) = decimal(b,pos,end)
    pos := after
    if n > 0x7fffffffffffffff then -1 else n
  if take("{\"app\":{\"arg\":") then
    val x = index()
    if x < 0 || !take(",\"fn\":") then return Nothing
    val f = index()
    if f < 0 || !take("},\"ie\":") then return Nothing
    val id = index()
    if id < 0 || !take("}") then return Nothing
    return Just((Application-row(id,f,x),pos))
  val product = take("{\"forallE\":{\"binderInfo\":\"")
  var id := -1
  if !product then
    if !take("{\"ie\":") then return Nothing
    id := index()
    if id < 0 || !take(",\"lam\":{\"binderInfo\":\"") then return Nothing
  if !(take("default\"") || take("implicit\"") || take("instImplicit\"") || take("strictImplicit\"")) then return Nothing
  if !take(",\"body\":") then return Nothing
  val body = index()
  if body < 0 || !take(",\"name\":") then return Nothing
  val name = index()
  if name < 0 || !take(",\"type\":") then return Nothing
  val domain = index()
  if domain < 0 || !take("}") then return Nothing
  if product then
    if !take(",\"ie\":") then return Nothing
    id := index()
  if id < 0 || !take("}") then return Nothing
  Just((Binder-row(id,product,name,domain,body),pos))

fun json-row(b : bytes, start : int, end : int) : <div,exn> (json,int)
  var pos := start
  fun peek()
    peek-byte(b,pos,end)
  fun next()
    val c = peek()
    if c < 0 then invalid()
    pos := pos + 1
    c
  fun take(c : char)
    if peek() != c.int then return False
    pos := pos + 1
    True
  fun expect(c : char)
    if !take(c) then invalid()
  fun whitespace()
    pos := spaces(b,pos,end)
  fun hex()
    val c = next().char
    if c >= '0' && c <= '9' then c.int - 48
    elif c >= 'a' && c <= 'f' then c.int - 87
    elif c >= 'A' && c <= 'F' then c.int - 55
    else invalid()
  fun hex4()
    fold(4,0,fn(_,n){ n*16 + hex() })
  fun escape() : _ int
    match next().char
      '"' -> 34
      '\\' -> 92
      '/' -> 47
      'b' -> 8
      'f' -> 12
      'n' -> 10
      'r' -> 13
      't' -> 9
      'u' ->
        val n = hex4()
        if n < 0xd800 || n > 0xdfff then return n
        if n >= 0xdc00 then invalid()
        expect('\\')
        expect('u')
        val low = hex4()
        if low < 0xdc00 || low > 0xdfff then invalid()
        0x10000 + (n - 0xd800)*1024 + (low - 0xdc00)
      _ -> invalid()
  fun utf8-scalar() : _ int
    val lead = next()
    if lead < 0xc2 || lead > 0xf4 then invalid()
    val (count,base,minimum) = if lead < 0xe0 then (1,0xc0,0x80)
                              elif lead < 0xf0 then (2,0xe0,0x800)
                              else (3,0xf0,0x10000)
    val n = fold(count,lead - base,fn(_,acc){
      val c = next()
      if c < 0x80 || c >= 0xc0 then invalid()
      acc*64 + (c - 0x80)
    })
    if n < minimum || n > 0x10ffff || (n >= 0xd800 && n < 0xe000) then invalid()
    n
  // The standard file API uses QUTF-8, mapping each invalid byte to a
  // reserved code point. A literal in the reserved range is encoded as
  // four such markers, so recover it before interpreting the JSON string.
  fun utf8() : _ int
    val n = utf8-scalar()
    if n < 0xee080 || n > 0xee0ff then return n
    val lead = n - 0xee000
    if lead < 0xf0 || lead > 0xf4 then invalid()
    val scalar = fold(3,lead - 0xf0,fn(_,acc){
      val marker = utf8-scalar()
      if marker < 0xee080 || marker > 0xee0bf then invalid()
      acc*64 + (marker - 0xee080)
    })
    if scalar < 0xed800 || scalar > 0xee0ff then invalid()
    scalar
  fun quoted(key : bool)
    expect('"')
    fun decoded()
      val n = if take('\\') then escape() else utf8()
      if key && n == 0 then invalid()
      n.char
    fun suffix(reversed : list<char>)
      val c = peek()
      if c < 32 then invalid()
      if take('"') then return reversed.reverse.string
      val ch = if c >= 0x80 || c == 92 then decoded() else next().char
      suffix(Cons(ch,reversed))
    fun text(begin)
      val c = peek()
      if c < 32 then invalid()
      if c == 34 then
        val span = b.substring(begin,pos - begin)
        pos := pos + 1
        span
      elif c >= 0x80 || c == 92 then
        val span = b.substring(begin,pos - begin)
        span ++ suffix([])
      else
        pos := pos + 1
        text(begin)
    text(pos)
  fun value(depth : int) : _ json
    whitespace()
    if depth > 2048 then invalid()
    match peek().char
      '{' ->
        expect('{')
        whitespace()
        if take('}') then return Obj([])
        fun fields(seen,unique-id,acc)
          val key = quoted(True)
          val (more,id) = intern(seen,key,unique-id)
          if id != unique-id then invalid()
          whitespace()
          expect(':')
          val pairs = Cons((key,value(depth+1)),acc)
          whitespace()
          if take('}') then return Obj(pairs)
          expect(',')
          whitespace()
          fields(more,unique-id+1,pairs)
        fields(Tip,0,[])
      '[' ->
        expect('[')
        whitespace()
        if take(']') then return Arr([])
        fun elements(acc)
          val items = Cons(value(depth+1),acc)
          whitespace()
          if take(']') then return Arr(items.reverse)
          expect(',')
          elements(items)
        elements([])
      '"' -> Str(quoted(False))
      'n' ->
        if !matches(b,pos,"null") then invalid()
        pos := pos + 4
        Null
      't' ->
        if !matches(b,pos,"true") then invalid()
        pos := pos + 4
        Flag(True)
      'f' ->
        if !matches(b,pos,"false") then invalid()
        pos := pos + 5
        Flag(False)
      _ ->
        val negative = take('-')
        val Number-range(n,after) = decimal(b,pos,end)
        if n < 0 || n > (if negative then 0x8000000000000000 else 0x7fffffffffffffff) then invalid()
        pos := after
        Num(if negative then 0 - n else n)
  val row = value(0)
  (row,pos)

// Check the record delimiter before handing the value to the kernel.
fun fold-rows(b : bytes, initial : a, step : (a,json) -> <div,exn|e> a,
              compact : bool) : <div,exn|e> a
  var line := 1
  val size = b.length
  with catch fn(err){ throw("line " ++ line.show ++ ": " ++ err.message) }
  fun rows(i,state)
    if i >= size then return state
    val start = spaces(b,i,size)
    val (row,end) = match (if compact then compact-row(b,start,size) else Nothing)
      Just(parsed) -> parsed
      Nothing -> json-row(b,start,size)
    val newline = spaces(b,end,size)
    if newline < size && b[newline] != 10 then invalid()
    val next = step(state,row)
    line := line + 1
    rows(newline+1,next)
  rows(0,initial)

pub fun fold-file(filename : string, initial : a, step : (a,json) -> <io|e> a,
                  compact-expressions : bool = False) : <io|e> a
  val input = read-text-file(filename.realpath)
  fold-rows(input.bytes,initial,step,compact-expressions)
