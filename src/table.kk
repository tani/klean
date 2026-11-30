module table

// Consume two low bits per branch. Leaves store the rest of a lone key.
pub type table<a>
  Empty
  Leaf(key : int, value : a)
  Node(first : maybe<a>, second : maybe<a>, third : maybe<a>,
       zeroes : table<a>, ones : table<a>, twos : table<a>, threes : table<a>)

fun find(^t : table<a>, k : int) : div maybe<a>
  match t
    Empty -> Nothing
    Leaf(key,value) -> if k==key then Just(value) else Nothing
    Node(first,second,third,zeroes,ones,twos,threes) ->
      if k<4 then
        match k
          1 -> first
          2 -> second
          3 -> third
          _ -> Nothing
      else
        val rest = k / 4
        match k % 4
          0 -> find(zeroes,rest)
          1 -> find(ones,rest)
          2 -> find(twos,rest)
          _ -> find(threes,rest)

pub fun fetch(^t : table<a>, i : int) : <div,exn> a
  match find(t,i+1)
    Just(x) -> x
    Nothing -> throw("undefined index " ++ i.show)

fun new-entry(existing : maybe<a>, x : a) : exn maybe<a>
  match existing
    Nothing -> Just(x)
    Just(_) -> throw("duplicate table entry")

fun insert(t : table<a>, k : int, x : a) : <div,exn> table<a>
  match t
    Empty -> Leaf(k,x)
    Leaf(key,value) ->
      if k==key then throw("duplicate table entry")
      else
        val branch = Node(Nothing,Nothing,Nothing,Empty,Empty,Empty,Empty)
        insert(insert(branch,key,value),k,x)
    Node(first,second,third,zeroes,ones,twos,threes) ->
      if k<4 then
        match k
          1 -> Node(new-entry(first,x),second,third,zeroes,ones,twos,threes)
          2 -> Node(first,new-entry(second,x),third,zeroes,ones,twos,threes)
          _ -> Node(first,second,new-entry(third,x),zeroes,ones,twos,threes)
      else
        val rest = k / 4
        match k % 4
          0 -> Node(first,second,third,insert(zeroes,rest,x),ones,twos,threes)
          1 -> Node(first,second,third,zeroes,insert(ones,rest,x),twos,threes)
          2 -> Node(first,second,third,zeroes,ones,insert(twos,rest,x),threes)
          _ -> Node(first,second,third,zeroes,ones,twos,insert(threes,rest,x))

pub fun put(t : table<a>, i : int, x : a) : <div,exn> table<a>
  if i<0 then throw("negative index") else insert(t,i+1,x)

pub fun probe(^t : table<a>, i : int) : div maybe<a>
  find(t,i+1)
