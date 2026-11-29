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

// Match the complete graph of the checked operation, including the two
// constructors representing n and -(n+1) and the operand Nat family.
pub fun certify-signed(g : globals, n : int, d : decl, op : string, resolve : list<string> -> <div,exn> int) : <div,exn> maybe<decl>
  val expected = match op
    "subNatNat" -> "96e7324125111f5b844b29ce3edafe9a0343bba3d2b61c50d6aac2d62b09483e"
    "add" -> "c98bc6cce01e020dff9685a2cd3c310c70218a764433e94a3c113d57efd8dbbc"
    "negOfNat" -> "1ebdcf35fb6c30186d796277be8107cb2b735e5c691811de1993deec4b61d2dd"
    "neg" -> "cc713c681633237aa4b5c9b6b413a4bf3dad07f3d0d1d8c5c589b4c6c0615370"
    "sub" -> "300af9b04e6fe73864799e0cd38038a07683ed58e1d62ea87ebdc04c17072a05"
    "mul" -> "436319706b68dd8f609ff1c2d6127ad534bd34f6d7e1f5b4d7ee7e50bda6968e"
    "natAbs" -> "31b3cb71adae2fb5d3a96ab3bd6dafad475d782cede488adf5134f4ed34200a5"
    "beq'" -> "765b17937dbda4f196869926202fb428101c50eca7f1ed192c8c8f571ab9e839"
    "ble'" -> "5ed06e205ca0508dc66e3bbe0a9efe896d49e3bdd4f2af906f4377fdae4b38de"
    "blt'" -> "6d6aa4b0a41c77006d94a0bae56d2ec420db46f5d48c2cd610dbdbbe828d47f5"
    _ -> ""
  if expected=="" || resolve(["Int",op])!=n then return Nothing
  val nat = resolve(["Nat"])
  val ints = resolve(["Int"])
  val z = resolve(["Nat","zero"])
  val k = resolve(["Nat","succ"])
  val p = resolve(["Int","ofNat"])
  val m = resolve(["Int","negSucc"])
  val boolean = op=="beq'" || op=="ble'" || op=="blt'"
  val yes = if boolean then resolve(["Bool","true"]) else 0
  val no = if boolean then resolve(["Bool","false"]) else 0
  val roots = [n,ints,nat,p,m,z,k]
  val all = if boolean then roots ++ [yes,no] else roots
  val pending = g.put(n,d)
  if digest(pending,all)!=expected then Nothing
  else Just(Decl(d.params,d.signature,d.definition,Signed-arithmetic(op,z,k,p,m,yes,no)))
