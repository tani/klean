module table

// The trie follows the bits of an index, starting with the least
// significant bit. A lone entry stores the rest of its key in one leaf.
pub type table<a>
  Empty
  Leaf(key : int, value : a)
  Node(entry : maybe<a>, even : table<a>, odd : table<a>)

fun find(^t : table<a>, k : int) : div maybe<a>
  match t
    Empty -> Nothing
    Leaf(key,value) -> if k==key then Just(value) else Nothing
    Node(v,l,r) -> if k==1 then v
                   elif k.is-even then find(l,k / 2)
                   else find(r,k / 2)

pub fun fetch(^t : table<a>, i : int) : <div,exn> a
  match find(t,i+1)
    Just(x) -> x
    Nothing -> throw("undefined index " ++ i.show)

fun split-leaf(k : int, x : a, j : int, y : a) : div table<a>
  if j==1 then return split-leaf(j,y,k,x)
  if k==1 then
    if j.is-even then Node(Just(x),Leaf(j / 2,y),Empty)
                 else Node(Just(x),Empty,Leaf(j / 2,y))
  elif k.is-even then
    if j.is-even then Node(Nothing,split-leaf(k / 2,x,j / 2,y),Empty)
                 else Node(Nothing,Leaf(k / 2,x),Leaf(j / 2,y))
  else
    if j.is-even then Node(Nothing,Leaf(j / 2,y),Leaf(k / 2,x))
                 else Node(Nothing,Empty,split-leaf(k / 2,x,j / 2,y))

fun insert(t : table<a>, k : int, x : a) : <div,exn> table<a>
  match t
    Empty -> Leaf(k,x)
    Leaf(key,value) ->
      if k==key then throw("duplicate table entry") else split-leaf(k,x,key,value)
    Node(v,l,r) ->
      if k==1 then
        match v
          Nothing -> Node(Just(x),l,r)
          Just(_) -> throw("duplicate table entry")
      elif k.is-even then Node(v,insert(l,k / 2,x),r)
      else Node(v,l,insert(r,k / 2,x))

pub fun put(t : table<a>, i : int, x : a) : <div,exn> table<a>
  if i < 0 then throw("negative index") else insert(t,i+1,x)

pub fun probe(^t : table<a>, i : int) : div maybe<a>
  find(t,i+1)
