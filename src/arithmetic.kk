module arithmetic

import strategy

import kernel
import universe
import table

pub fun certify(g : globals, n : int, d : decl, op : string, resolve : list<string> -> <div,exn> int) : <div,exn,search> decl
  fun c(id){ Const(id,[]) }
  val nat = resolve(["Nat"])
  val z = resolve(["Nat","zero"])
  val k = resolve(["Nat","succ"])
  if !natural-family(g,nat,z,k) then return d
  val bool-op = op=="ble" || op=="beq"
  val yes = if bool-op then resolve(["Bool","true"]) else 0
  val no = if bool-op then resolve(["Bool","false"]) else 0
  val result = if bool-op then resolve(["Bool"]) else nat
  if !d.params.is-empty || !checked-equivalent(g,[],d.signature,Pi(c(nat),Pi(c(nat),c(result)))) then return d
  // Like nano-lean, these reserved names have built-in arithmetic semantics.
  // Import checks the declaration's type and assumes its body agrees with
  // the built-in reduction. Use this policy for exports from trusted Lean libraries.
  if ["land","lor","xor","gcd","div","mod"].any(fn(name){op==name}) then
    return Decl(d.params,d.signature,d.definition,Arithmetic(op,z,k,yes,no))
  // The remaining operations are certified by their defining equations.
  val pending = g.put(n,d)
  val a = Bound(1)
  val b = Bound(0)
  val zero = c(z)
  fun succ(x){ App(c(k),x) }
  fun binary(id,x,y){ App(App(c(id),x),y) }
  fun f(x,y){ binary(n,x,y) }
  fun close-args(t){ Lam(c(nat),Lam(c(nat),t)) }
  fun eq(x,y){ checked-equivalent(pending,[],close-args(x),close-args(y)) }
  fun dependency(name)
    val id = resolve(["Nat",name])
    match g.fetch(id).role
      Arithmetic(actual,_,_,_,_) | actual==name -> Just(id)
      _ -> Nothing
  val valid = match op
    "shiftLeft" -> match dependency("mul")
      Just(mul) -> eq(f(a,zero),a) && eq(f(a,succ(b)),f(binary(mul,succ(succ(zero)),a),b))
      Nothing -> False
    "shiftRight" -> match dependency("div")
      Just(divide) -> eq(f(a,zero),a) && eq(f(a,succ(b)),binary(divide,f(a,b),succ(succ(zero))))
      Nothing -> False
    "add" -> eq(f(a,zero),a) && eq(f(a,succ(b)),succ(f(a,b)))
    "sub" ->
      val pred = c(resolve(["Nat","pred"]))
      eq(App(pred,zero),zero) && eq(App(pred,succ(a)),a) && eq(f(a,zero),a) && eq(f(a,succ(b)),App(pred,f(a,b)))
    "mul" -> match dependency("add")
      Just(add) -> eq(f(a,zero),zero) && eq(f(a,succ(b)),binary(add,f(a,b),a))
      Nothing -> False
    "pow" -> match dependency("mul")
      Just(mul) -> eq(f(a,zero),succ(zero)) && eq(f(a,succ(b)),binary(mul,f(a,b),a))
      Nothing -> False
    "ble" -> eq(f(zero,b),c(yes)) && eq(f(succ(a),zero),c(no)) && eq(f(succ(a),succ(b)),f(a,b))
    "beq" -> eq(f(zero,zero),c(yes)) && eq(f(zero,succ(b)),c(no)) && eq(f(succ(a),zero),c(no)) && eq(f(succ(a),succ(b)),f(a,b))
    _ -> False
  if valid then Decl(d.params,d.signature,d.definition,Arithmetic(op,z,k,yes,no)) else d
