// Export IDs are usually consecutive. Seal each page in the order it was collected.
// Grow the page directory only when appending to the dense prefix.
module pool
import table

pub struct pool<a>
  size : int
  recent : list<a>
  pages : vector<vector<a>>
  sparse : table<a>

pub fun empty-pool() : pool<a>
  Pool(0,[],empty(),Empty)

pub fun fetch(^p : pool<a>, id : int) : <div,exn> a
  if id < 0 || id >= p.size then p.sparse.fetch(id)
  elif id / 32 == p.size / 32 then p.recent[p.size - 1 - id].unjust
  else p.pages[id / 32][31 - id % 32]

fun append-page(directory : vector<vector<a>>, index : int, page : vector<a>) : <div,exn> vector<vector<a>>
  var pages := if index<directory.length then directory else
    vector-init(max(1,directory.length*2),fn(i){directory.at(i).default(empty())})
  pages[index] := page
  pages

pub fun put(p : pool<a>, id : int, x : a) : <div,exn> pool<a>
  val Pool(size,recent,pages,sparse) = p
  if id < 0 then throw("negative index")
  elif id < size then throw("duplicate table entry")
  elif id > size then Pool(size,recent,pages,sparse.put(id,x))
  else
    match sparse
      Empty -> ()
      _ -> if sparse.probe(id).is-just then throw("duplicate table entry")
    val xs = Cons(x,recent)
    val next = id+1
    if next % 32 == 0 then Pool(next,[],append-page(pages,id / 32,xs.vector),sparse)
                      else Pool(next,xs,pages,sparse)
