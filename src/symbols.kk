module symbols

// Intern each (parent, component) once, even when an export uses multiple IDs
// for the same Lean name. Numeric and string components have distinct keys.
pub type symbols
  Tip
  Branch(height : int, key : string, symbol : int, left : symbols, right : symbols)

fun height-of(^t : symbols)
  match t
    Tip -> 0
    Branch(h,_,_,_,_) -> h

fun branch(k : string, id : int, l : symbols, r : symbols)
  Branch(1 + max(height-of(l),height-of(r)),k,id,l,r)

fun left-turn(t : symbols)
  match t
    Branch(_,k,v,l,Branch(_,j,w,m,r)) -> branch(j,w,branch(k,v,l,m),r)
    _ -> t

fun right-turn(t : symbols)
  match t
    Branch(_,k,v,Branch(_,j,w,l,m),r) -> branch(j,w,l,branch(k,v,m,r))
    _ -> t

fun balance(k : string, id : int, l : symbols, r : symbols)
  match (l,r)
    (Branch(_,_,_,ll,lr),_) | height-of(l) > height-of(r)+1 ->
      right-turn(branch(k,id,if height-of(lr)>height-of(ll) then left-turn(l) else l,r))
    (_,Branch(_,_,_,rl,rr)) | height-of(r) > height-of(l)+1 ->
      left-turn(branch(k,id,l,if height-of(rl)>height-of(rr) then right-turn(r) else r))
    _ -> branch(k,id,l,r)

pub fun intern(t : symbols, key : string, fresh : int) : (symbols,int)
  match t
    Tip -> (branch(key,fresh,Tip,Tip),fresh)
    Branch(_,k,v,l,r) -> match cmp(key,k)
      Eq -> (t,v)
      Lt ->
        val (next,id) = intern(l,key,fresh)
        (balance(k,v,next,r),id)
      Gt ->
        val (next,id) = intern(r,key,fresh)
        (balance(k,v,l,next),id)
