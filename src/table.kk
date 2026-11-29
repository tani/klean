module table

// A binary trie indexed by the bits of a natural number. Sparse export IDs
// cost logarithmic space per insertion and never determine an allocation size.
pub type table<a>
  Empty
  Node(entry : maybe<a>, even : table<a>, odd : table<a>)

fun find(^t : table<a>, k : int) : div maybe<a>
  match t
    Empty -> Nothing
    Node(v,l,r) -> if k == 1 then v
                   elif k.is-even then find(l,k / 2)
                   else find(r,k / 2)

pub fun fetch(^t : table<a>, i : int) : <div,exn> a
  match find(t,i+1)
    Just(x) -> x
    Nothing -> throw("undefined index " ++ i.show)

fun insert(t : table<a>, k : int, x : a) : <div,exn> table<a>
  val (v,l,r) = match t
    Empty -> (Nothing,Empty,Empty)
    Node(value,left,right) -> (value,left,right)
  if k == 1 then
    match v
      Nothing -> Node(Just(x),l,r)
      Just(_) -> throw("duplicate table entry")
  elif k.is-even then Node(v,insert(l,k / 2,x),r)
  else Node(v,l,insert(r,k / 2,x))

pub fun put(t : table<a>, i : int, x : a) : <div,exn> table<a>
  if i < 0 then throw("negative index") else insert(t,i+1,x)

pub fun probe(^t : table<a>, i : int) : div maybe<a>
  find(t,i+1)
