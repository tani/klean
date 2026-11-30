module fingerprint

import kernel
import universe
import table

extern import
  c file "sha256-inline.c"

extern sha256(^s : string) : string
  c inline "klean_sha256(#1,_ctx)"

// Prefix-free encoding of a typed declaration graph. Global IDs are assigned
// in traversal order, universe parameters by binder position. Each declaration
// is emitted once, including its type, body, and kernel computation rules.
fun level-key(u : level, ps : list<int>) : string
  match u
    Zero -> "z"
    Succ(v) -> "s" ++ level-key(v,ps)
    Param(n) -> "p" ++ ps.index-of(fn(i){i==n}).show ++ ";"
    Max(a,b) -> "m" ++ level-key(a,ps) ++ level-key(b,ps)
    Imax(a,b) -> "i" ++ level-key(a,ps) ++ level-key(b,ps)

fun term-key(e : expr, ps : list<int>, ref-id : int -> <div|e1> string) : <div|e1> string
  fun key(t){ term-key(t,ps,ref-id) }
  match e
    Bound(i) -> "b" ++ i.show ++ ";"
    Const(n,us) -> "c" ++ ref-id(n) ++ us.map(fn(u){level-key(u,ps)}).join ++ "."
    Sort(u) -> "u" ++ level-key(u,ps)
    App(f,x,_,_) -> "a" ++ key(f) ++ key(x)
    Lam(a,b,_) -> "l" ++ key(a) ++ key(b)
    Pi(a,b,_) -> "p" ++ key(a) ++ key(b)
    Let(a,x,b) -> "t" ++ key(a) ++ key(x) ++ key(b)
    Proj(n,i,r) -> "j" ++ ref-id(n) ++ i.show ++ ";" ++ key(r)
    NatLit(i,z,k) -> "n" ++ i.show ++ ";" ++ ref-id(z) ++ ref-id(k)

fun decl-key(d : decl, ref-id : int -> <div|e> string) : <div|e> string
  fun key(t){ term-key(t,d.params,ref-id) }
  val ty = key(d.signature)
  val body = match d.definition
    Just(t) -> key(t)
    Nothing -> "-"
  val rule = match d.role
    Ordinary -> "d"
    Definition(_) -> "d"
    Forward(_,_) -> "d"
    Arithmetic(op,z,k,y,n) -> "op:" ++ op ++ ";" ++ ref-id(z) ++ ref-id(k) ++
                                (if op=="ble" || op=="beq" then ref-id(y) ++ ref-id(n) else "")
    Signed-arithmetic(_,_,_,_,_,_,_) -> "d"
    Family(p,cs,i) -> "I" ++ p.show ++ ";" ++ i.show ++ ";" ++ cs.map(ref-id).join ++ "."
    Constructor(n) -> "C" ++ ref-id(n)
    Structure-ctor(n,k) -> "S" ++ ref-id(n) ++ k.show ++ ";"
    Eliminator(p,i,rs,k,s) -> "R" ++ p.show ++ ";" ++ i.show ++ ";" ++ k.show ++ s.show ++
                              rs.map(fn(r){ref-id(r.constructor) ++ r.fields.show ++ ";" ++ key(r.rhs)}).join ++ "."
    Option-default(_,_,_) -> "d"
    Integer-list-set(_,_) -> "d"
    Integer-list-query(_,_,_,_) -> "d"
    List-recursion(_,_,_,_) -> "d"
    List-zip-all(_,_,_,_,_) -> "d"
    Constraint-combination(_,_) -> "d"
    Tidy-constraint(_,_) -> "d"
    Quotient -> "Q"
    Quotient-mk -> "M"
    Quotient-elim(c,i) -> "E" ++ ref-id(c) ++ i.show ++ ";"
  d.params.length.show ++ ";" ++ ty ++ body ++ rule

pub fun digest(g : globals, roots : list<int>) : <div,exn> string
  var ids : table<int> := Empty
  var pending : list<int> := []
  var next := 0
  fun ref-id(n : int)
    match ids.probe(n)
      Just(i) -> i.show ++ ";"
      Nothing ->
        val i = next
        next := i+1
        ids := ids.put(n,i)
        pending := Cons(n,pending)
        i.show ++ ";"
  val start = roots.map(ref-id).join
  fun walk(acc)
    match pending
      Nil -> acc
      Cons(n,rest) ->
        pending := rest
        val id = ref-id(n)
        val key = decl-key(g.fetch(n),ref-id)
        walk(sha256(acc ++ id ++ key))
  walk(sha256(start))
