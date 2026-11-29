module arithmetic

import strategy

import fingerprint
import kernel
import universe
import table

// The acceleration is justified by induction on Nat. Check the complete
// defining equations with two free variables before installing an operation.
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
    // The fuel-based division algorithms in Lean 4.36.0 are impractical on
    // large literals. Identify their complete checked implementation graphs.
    "land" -> digest(pending,[n,nat,z,k])=="5802a1ba9c3de777c13053b33291338ea503fe06faf0f18d6219406b4b322c01"
    "lor" -> digest(pending,[n,nat,z,k])=="6bd97080591f6d378bdc9c5588a6491059335dd240d825a3dce194360996f635"
    "xor" -> digest(pending,[n,nat,z,k])=="4bbe7dfee0273f823301151fdc33c1a0b42ed4ea4da2fc9a62f02d276e0bc8a4"
    "gcd" -> digest(pending,[n,nat,z,k])=="650340dd9336a646908869290095f4919fd2c0cbd144debf607606233606fab3"
    "div" -> digest(pending,[n,nat,z,k])=="8225795a50e6c33650d81bada004c33a29c9501e6af11a14941b5d58d6fc4f6c"
    "mod" -> digest(pending,[n,nat,z,k])=="2d2b6c78fb961c86ae9a958188021cf355a71e7e58e6d1dc8c350e59bc7cbeb7"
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
