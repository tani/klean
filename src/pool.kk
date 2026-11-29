// Export IDs are usually consecutive. Seal each full page as an immutable
// vector. Out-of-order IDs use the same sparse table as kernel declarations.
module pool
import table

pub struct pool<a>
  size : int
  recent : list<a>
  pages : table<vector<a>>
  sparse : table<a>

pub fun empty-pool() : pool<a>
  Pool(0,[],Empty,Empty)

pub fun fetch(^p : pool<a>, id : int) : <div,exn> a
  if id < 0 || id >= p.size then p.sparse.fetch(id)
  elif id / 32 == p.size / 32 then p.recent[p.size - 1 - id].unjust
  else p.pages.fetch(id / 32)[id % 32]

pub fun put(p : pool<a>, id : int, x : a) : <div,exn> pool<a>
  if id < 0 then throw("negative index")
  elif id < p.size then throw("duplicate table entry")
  elif id > p.size then Pool(p.size,p.recent,p.pages,p.sparse.put(id,x))
  else
    match p.sparse
      Empty -> ()
      sparse -> if sparse.probe(id).is-just then throw("duplicate table entry")
    val xs = Cons(x,p.recent)
    val size = id+1
    if size % 32 == 0 then Pool(size,[],p.pages.put(id / 32,xs.reverse.vector),p.sparse)
                      else Pool(size,xs,p.pages,p.sparse)
