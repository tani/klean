module importer

import strategy

import ndjson
import table
import symbols
import pool
import universe
import kernel
import shortcuts
import inductive
import arithmetic
import fingerprint

struct name-ref
  symbol : int
  label : string

struct checked-theorem
  params : list<int>
  type-id : int
  proof-id : int

pub struct archive
  header : bool
  names : pool<name-ref>
  symbols : symbols
  levels : table<level>
  expressions : pool<expr>
  environment : globals
  nat-ctors : maybe<(int,int)>
  previous : maybe<checked-theorem>
  count : int

fun copy(a : archive, header : bool = a.header, names : pool<name-ref> = a.names,
         symbols : symbols = a.symbols, levels : table<level> = a.levels,
         expressions : pool<expr> = a.expressions, environment : globals = a.environment,
         count : int = a.count, nat-ctors : maybe<(int,int)> = a.nat-ctors,
         previous : maybe<checked-theorem> = a.previous)
  Archive(header,names,symbols,levels,expressions,environment,nat-ctors,previous,count)

pub fun initial() : <div,exn> archive
  Archive(False,empty-pool().put(0,Name-ref(0,"")),Tip,Empty.put(0,Zero),empty-pool(),Empty,Nothing,Nothing,0)

fun fields(j : json) : exn list<(string,json)>
  match j
    Obj(fs) -> fs
    _ -> throw("expected object")

fun member(j : json, k : string) : exn json
  match j.fields.lookup(fn(s){ s == k })
    Just(x) -> x
    Nothing -> throw("missing field " ++ k)

fun nat(j : json) : exn int
  match j
    Num(i) | i >= 0 -> i
    _ -> throw("expected natural number")

fun text(j : json) : exn string
  match j
    Str(s) -> s
    _ -> throw("expected string")

fun items(j : json) : exn list<json>
  match j
    Arr(xs) -> xs
    _ -> throw("expected array")

fun safe-flag(j : json) : exn ()
  match j.member("isUnsafe")
    Flag(False) -> ()
    _ -> throw("expected a safe declaration")

fun name-at(a : archive, j : json)
  a.names.fetch(j.nat)

// Called after the declaration record has been validated.
pub fun declaration-label(a : archive, tag : string, info : json) : <div,exn> string
  val decl = if tag=="inductive" then info.member("types").items.head.unjust else info
  name-at(a,decl.member("name")).label

fun level-at(a : archive, j : json)
  a.levels.fetch(j.nat)

fun expr-at(a : archive, j : json)
  a.expressions.fetch(j.nat)

fun put-expression(a : archive, id : int, e : expr) : <div,exn> archive
  val Archive(header,names,symbols,levels,expressions,environment,nat-ctors,previous,count) = a
  Archive(header,names,symbols,levels,expressions.put(id,e),environment,nat-ctors,previous,count)

fun put-name(a : archive, id : int, n : name-ref, symbols : symbols) : <div,exn> archive
  val Archive(header,names,_,levels,expressions,environment,nat-ctors,previous,count) = a
  Archive(header,names.put(id,n),symbols,levels,expressions,environment,nat-ctors,previous,count)

fun add-name(a : archive, id : int, tag : string, j : json)
  val parent = name-at(a,j.member("pre"))
  val segment = match tag
    "str" -> j.member("str").text
    "num" -> j.member("i").nat.show
    _ -> throw("unknown name tag " ++ tag)
  val (symbols,sym) = intern(a.symbols,parent.symbol.show ++ tag ++ segment,id)
  val label = if parent.symbol == 0 then segment else parent.label ++ "." ++ segment
  put-name(a,id,Name-ref(sym,label),symbols)

fun read-level(a : archive, tag : string, j : json)
  match tag
    "succ" -> Succ(level-at(a,j))
    "param" ->
      val n = name-at(a,j).symbol
      if n == 0 then throw("anonymous universe parameter") else Param(n)
    _ -> match j.items
      [x,y] -> match tag
        "max" -> Max(level-at(a,x),level-at(a,y))
        "imax" -> Imax(level-at(a,x),level-at(a,y))
        _ -> throw("unknown universe tag " ++ tag)
      _ -> throw("expected two level indices")

fun builtin(a : archive, path : list<string>) : <div,exn> int
  path.foldl(0,fn(parent,segment){
    val (_,id) = intern(a.symbols,parent.show ++ "str" ++ segment,-1)
    if id<0 then throw("missing literal prerequisite " ++ path.join(".")) else id
  })

fun numeral(a : archive, i : int) : <div,exn,search> expr
  with known { a.nat-ctors.map(fn((z,k)){NatLit(i,z,k)}) }
  val n = builtin(a,["Nat"])
  val z = builtin(a,["Nat","zero"])
  val k = builtin(a,["Nat","succ"])
  if natural-family(a.environment,n,z,k) then NatLit(i,z,k)
  else throw("invalid Nat literal prerequisites")

fun read-expr(a : archive, id : int, tag : string, j : json)
  fun child(k){ expr-at(a,j.member(k)) }
  fun binder()
    val _ = name-at(a,j.member("name"))
    match j.member("binderInfo").text
      "default" -> ()
      "implicit" -> ()
      "strictImplicit" -> ()
      "instImplicit" -> ()
      _ -> throw("invalid binder information")
  match tag
    "natVal" ->
      val digits = j.text
      if digits=="" || !digits.list.all(fn(c){ c >= '0' && c <= '9' }) then throw("invalid natural literal")
      numeral(a,digits.parse-int.unjust)
    "strVal" ->
      val char-type = Const(builtin(a,["Char"]),[])
      val nil = App(Const(builtin(a,["List","nil"]),[Zero]),char-type)
      val cons = App(Const(builtin(a,["List","cons"]),[Zero]),char-type)
      val of-nat = Const(builtin(a,["Char","ofNat"]),[])
      val chars = j.text.list.foldr(nil,fn(c,rest){ App(App(cons,App(of-nat,numeral(a,c.int))),rest) })
      Let(Const(builtin(a,["String"]),[]),App(Const(builtin(a,["String","ofList"]),[]),chars),Bound(0))
    "bvar" -> Bound(j.nat)
    "sort" -> Sort(level-at(a,j))
    "const" -> Const(name-at(a,j.member("name")).symbol,j.member("us").items.map(fn(i){level-at(a,i)}))
    "proj" -> Proj(name-at(a,j.member("typeName")).symbol,j.member("idx").nat,child("struct"))
    "app" ->
      val f = child("fn")
      val x = child("arg")
      with implementation { export-application(f,x,id) }
      App(f,x,id)
    "forallE" -> { binder(); Pi(child("type"),child("body"),id) }
    "lam" -> { binder(); Lam(child("type"),child("body"),id) }
    "letE" ->
      val _ = name-at(a,j.member("name"))
      val _ = j.member("nondep").flag
      Let(child("type"),child("value"),child("body"))
    "mdata" -> child("expr")
    _ -> throw("unsupported expression " ++ tag)

fun unique(xs : list<int>) : bool
  match xs
    Nil -> True
    Cons(x,rest) -> x > 0 && !rest.any(fn(i){i==x}) && unique(rest)

fun add-declaration(a : archive, tag : string, j : json)
  val n = name-at(a,j.member("name"))
  with try-exn-prepend(n.label)
  if n.symbol == 0 then throw("anonymous declaration")
  val params = j.member("levelParams").items.map(fn(x){ name-at(a,x).symbol })
  if !unique(params) then throw("invalid universe parameter list")
  val ty = expr-at(a,j.member("type"))
  val rhs = match tag
    "axiom" -> { safe-flag(j); Nothing }
    "thm" -> Just(expr-at(a,j.member("value")))
    "opaque" -> { safe-flag(j); Just(expr-at(a,j.member("value"))) }
    "def" ->
      if j.member("safety").text != "safe" then throw("expected a safe definition")
      Just(expr-at(a,j.member("value")))
    _ -> throw("unsupported declaration " ++ tag)
  val body = if tag == "def" || tag == "thm" then rhs else Nothing
  val reduction = if tag=="def" then match j.member("hints")
    Str("abbrev") -> Definition(4294967296)
    Str("opaque") -> Definition(0)
    hints -> Definition(hints.member("regular").nat)
   else Ordinary
  val d = Decl(params,ty,body,reduction)
  val theorem = tag=="thm"
  val key = if theorem then Just(Checked-theorem(params,j.member("type").nat,j.member("value").nat)) else Nothing
  fun admit()
    with known { reuse-theorem(a,key,n.symbol,d) }
    declare(a.environment,n.symbol,d,rhs,theorem)
  val checked = admit()
  val next = a.copy(environment=checked,count=a.count+1)
  with implementation { remember-declaration(a,next,n,tag,d,key) }
  next

fun remember-declaration(a : archive, next : archive, n : name-ref, tag : string, d : decl, key : maybe<checked-theorem>)
  val g = certify-reduction(a,n,tag,d,next.environment)
  val previous = match key
    Nothing -> a.previous
    Just(_) -> key
  next.copy(environment=g,previous=previous)

// Expression IDs are validated by expr-at and are unique in one archive.
fun reuse-theorem(a : archive, key : maybe<checked-theorem>, n : int, d : decl) : <div,exn> maybe<globals>
  match (a.previous,key)
    (Just(prev),Just(next)) | prev.type-id==next.type-id && prev.proof-id==next.proof-id ->
      if same-list(prev.params,next.params) then Just(a.environment.put(n,d)) else Nothing
    _ -> Nothing

fun certify-option-default(a : archive, g : globals, n : int, d : decl) : <div,exn> maybe<decl>
  val height = match d.role
    Definition(rank) -> rank
    _ -> return Nothing
  val none = builtin(a,["Option","none"])
  val some-ctor = builtin(a,["Option","some"])
  if digest(g,[n,none,some-ctor])!="aa3fb4df64c48f504c43fe299644e1888a8d94428e9713b1e1bb98bd0f305e21" then return Nothing
  Just(Decl(d.params,d.signature,d.definition,Option-default(height,none,some-ctor)))

fun certify-integer-list-set(a : archive, g : globals, n : int, d : decl) : <div,exn> maybe<decl>
  val height = match d.role
    Definition(rank) -> rank
    _ -> return Nothing
  val nil = builtin(a,["List","nil"])
  val cons = builtin(a,["List","cons"])
  val element = builtin(a,["Int"])
  val of-nat = builtin(a,["Int","ofNat"])
  val zero = builtin(a,["Nat","zero"])
  val succ = builtin(a,["Nat","succ"])
  if digest(g,[n,nil,cons,element,of-nat,zero,succ])!="8498d2e19c3fc4d1590286e17ab1e3d3dbbdb29201e9a3bf4f5c8542e62ed579" then return Nothing
  val constructors = List-constructors(nil,cons,element,of-nat,zero,succ)
  Just(Decl(d.params,d.signature,d.definition,Integer-list-set(height,constructors)))

fun certify-integer-list-query(a : archive, g : globals, n : int, d : decl, op : string) : <div,exn> maybe<decl>
  val height = match d.role
    Definition(rank) -> rank
    _ -> return Nothing
  val nil = builtin(a,["List","nil"])
  val cons = builtin(a,["List","cons"])
  val element = builtin(a,["Int"])
  val positive = builtin(a,["Int","ofNat"])
  val negative = builtin(a,["Int","negSucc"])
  val zero = builtin(a,["Nat","zero"])
  val succ = builtin(a,["Nat","succ"])
  val certificate = digest(g,[n,nil,cons,element,positive,negative,zero,succ])
  val expected = if op=="leading" then
    "e4cc9516a6dc70b8c11b4abc40505c4d502fb7cb334a0b88d198361d2585c9f5"
  else
    "1f64b57332a49f27a299191058b91fd1557150bf5117d937a4c08e6b6cbb359a"
  if certificate!=expected then return Nothing
  val constructors = List-constructors(nil,cons,element,positive,zero,succ)
  val query = if op=="leading" then Leading else Gcd
  Just(Decl(d.params,d.signature,d.definition,Integer-list-query(height,query,constructors,negative)))

fun certify-list-recursion(a : archive, g : globals, n : int, d : decl, maps : bool) : <div,exn> maybe<decl>
  val height = match d.role
    Definition(rank) -> rank
    _ -> return Nothing
  val nil = builtin(a,["List","nil"])
  val cons = builtin(a,["List","cons"])
  val checked = digest(g,[n,nil,cons])
  val expected = if maps then "88e8a078b508dfe37113a381a5570e2073553c63bb4e670e75bcf0a57a173a1a" else "9c1f3636812bf764fbf9bb6724fe297b1f7d5fbf1f89cde21ffc3fa4e540f735"
  if checked!=expected then return Nothing
  Just(Decl(d.params,d.signature,d.definition,List-recursion(height,maps,nil,cons)))

fun certify-list-zip-all(a : archive, g : globals, n : int, d : decl) : <div,exn> maybe<decl>
  val height = match d.role
    Definition(rank) -> rank
    _ -> return Nothing
  val nil = builtin(a,["List","nil"])
  val cons = builtin(a,["List","cons"])
  val none = builtin(a,["Option","none"])
  val some-ctor = builtin(a,["Option","some"])
  val checked = digest(g,[n,nil,cons,none,some-ctor])
  if checked!="2e5022b3a8e07970616b66ada421de9c410600d3137c4dcb8992337cd8574d73" then return Nothing
  Just(Decl(d.params,d.signature,d.definition,List-zip-all(height,nil,cons,none,some-ctor)))

fun certify-constraint-combination(a : archive, g : globals, n : int, d : decl) : <div,exn> maybe<decl>
  val height = match d.role
    Definition(rank) -> rank
    _ -> return Nothing
  val pair = builtin(a,["Lean","Omega","Constraint","mk"])
  val none = builtin(a,["Option","none"])
  val some-ctor = builtin(a,["Option","some"])
  val integer = builtin(a,["Int"])
  val positive = builtin(a,["Int","ofNat"])
  val negative = builtin(a,["Int","negSucc"])
  val zero = builtin(a,["Nat","zero"])
  val succ = builtin(a,["Nat","succ"])
  if digest(g,[n,pair,none,some-ctor,integer,positive,negative,zero,succ])!="1628bba57be897e88f8a54cfc85800862ded4aaaf4ca423548d9c5cdca88cddb" then return Nothing
  val layout = Interval-layout(pair,none,some-ctor,integer,positive,negative,zero,succ)
  Just(Decl(d.params,d.signature,d.definition,Constraint-combination(height,layout)))

fun certify-constraint-normalization(a : archive, g : globals, n : int, d : decl) : <div,exn> maybe<decl>
  val height = match d.role
    Definition(rank) -> rank
    _ -> return Nothing
  val nil = builtin(a,["List","nil"])
  val cons = builtin(a,["List","cons"])
  val element = builtin(a,["Int"])
  val positive = builtin(a,["Int","ofNat"])
  val negative = builtin(a,["Int","negSucc"])
  val z = builtin(a,["Nat","zero"])
  val k = builtin(a,["Nat","succ"])
  val prod = builtin(a,["Prod"])
  val pair = builtin(a,["Prod","mk"])
  val constraint = builtin(a,["Lean","Omega","Constraint"])
  val coeffs = builtin(a,["Lean","Omega","Coeffs"])
  val none = builtin(a,["Option","none"])
  val some-ctor = builtin(a,["Option","some"])
  val negate = builtin(a,["Lean","Omega","Constraint","neg"])
  val divide = builtin(a,["Lean","Omega","Constraint","div"])
  val scale = builtin(a,["Lean","Omega","Coeffs","smul"])
  val divide-coeffs = builtin(a,["Lean","Omega","Coeffs","sdiv"])
  val roots = [n,nil,cons,element,positive,negative,z,k,prod,pair,constraint,coeffs,none,some-ctor,negate,divide,scale,divide-coeffs]
  val actual = digest(g,roots)
  if actual!="dbaf123fdf835bda586ae4d0b7ec50c0502fc412dd435aae3083c2902258169b" then return Nothing
  val ints = List-constructors(nil,cons,element,positive,z,k)
  val spec = Constraint-normalization(ints,negative,prod,pair,none,some-ctor,negate,divide,scale,divide-coeffs)
  Just(Decl(d.params,d.signature,d.definition,Tidy-constraint(height,spec)))

fun certify-reduction(a : archive, n : name-ref, tag : string, d : decl, checked : globals)
  match n.label.split(".")
    ["Lean","Omega","Constraint","combo"] | tag=="def" ->
      val candidate = try{certify-constraint-combination(a,checked,n.symbol,d)}
      match candidate
        Ok(Just(fast)) -> a.environment.put(n.symbol,fast)
        _ -> checked
    ["Lean","Omega","tidy?"] | tag=="def" ->
      val candidate = try{certify-constraint-normalization(a,checked,n.symbol,d)}
      match candidate
        Ok(Just(fast)) -> a.environment.put(n.symbol,fast)
        _ -> checked
    ["List","zipWithAll"] | tag=="def" ->
      val candidate = try{certify-list-zip-all(a,checked,n.symbol,d)}
      match candidate
        Ok(Just(fast)) -> a.environment.put(n.symbol,fast)
        _ -> checked
    ["List",op] | tag=="def" && (op=="map" || op=="foldr") ->
      val candidate = try{certify-list-recursion(a,checked,n.symbol,d,op=="map")}
      match candidate
        Ok(Just(fast)) -> a.environment.put(n.symbol,fast)
        _ -> checked
    ["Lean","Omega","IntList",op] | tag=="def" && (op=="leading" || op=="gcd") ->
      val candidate = try{certify-integer-list-query(a,checked,n.symbol,d,op)}
      match candidate
        Ok(Just(fast)) -> a.environment.put(n.symbol,fast)
        _ -> checked
    ["Lean","Omega","IntList","set"] | tag=="def" ->
      val candidate = try{certify-integer-list-set(a,checked,n.symbol,d)}
      match candidate
        Ok(Just(fast)) -> a.environment.put(n.symbol,fast)
        _ -> checked
    ["Option","getD"] | tag=="def" ->
      val candidate = try{certify-option-default(a,checked,n.symbol,d)}
      match candidate
        Ok(Just(fast)) -> a.environment.put(n.symbol,fast)
        _ -> checked
    ["Nat",op] | tag=="def" && ["shiftLeft","shiftRight","gcd","land","lor","xor","div","mod","add","sub","mul","pow","beq","ble"].any(fn(o){o==op}) ->
      // Certification is optional. A well-typed definition can occur before
      // the standard prerequisites or use another implementation entirely.
      val candidate = try
        if builtin(a,["Nat",op])!=n.symbol then d else
          certify(a.environment,n.symbol,d,op,fn(path){builtin(a,path)})
      match candidate
        Ok(fast) -> a.environment.put(n.symbol,fast)
        Error(_) -> checked
    ["Int",op] | tag=="def" ->
      val candidate = try{certify-signed(a.environment,n.symbol,d,op,fn(path){builtin(a,path)})}
      match candidate
        Ok(Just(fast)) -> a.environment.put(n.symbol,fast)
        _ -> checked
    _ -> checked

fun flag(j : json)
  match j
    Flag(v) -> v
    _ -> throw("expected boolean")

fun same-list(a : list<int>, b : list<int>)
  a.length==b.length && a.zip(b).all(fn((x,y)){x==y})

fun add-family(a : archive, j : json)
  fun symbol-id(x){ name-at(a,x).symbol }
  fun ids(x,k){ x.member(k).items.map(symbol-id) }
  fun natural(x,k){ x.member(k).nat }
  fun require(b : bool,msg : string){ if !b then throw(msg) }
  fun entry-of(x,role)
    safe-flag(x)
    val params = ids(x,"levelParams")
    require(unique(params),"invalid universe parameters")
    val n = symbol-id(x.member("name"))
    require(n>0,"anonymous declaration")
    Entry(n,Decl(params,expr-at(a,x.member("type")),Nothing,role))
  val t = match j.member("types").items
    [one] -> one
    _ -> throw("unsupported mutual inductive block")
  with try-exn-prepend(name-at(a,t.member("name")).label)
  val ind = entry-of(t,Ordinary)
  val n = ind.name
  val np = natural(t,"numParams")
  val ni = natural(t,"numIndices")
  val nested = natural(t,"numNested")
  require(same-list(ids(t,"all"),[n]),"invalid inductive group")
  val cs = j.member("ctors").items.map-indexed fn(i,c)
    val e = entry-of(c,Constructor(n))
    require(symbol-id(c.member("induct"))==n && natural(c,"cidx")==i && natural(c,"numParams")==np,"invalid constructor metadata")
    require(same-list(e.info.params,ind.info.params),"constructor universe parameters")
    Constructor-spec(e,natural(c,"numFields"))
  require(same-list(ids(t,"ctors"),cs.map(fn(c){c.data.name})),"invalid constructor list")
  val rs = j.member("recs").items
  require(rs.length==nested+1,"incorrect recursor count")
  val specs = rs.map fn(r)
    val rec = entry-of(r,Ordinary)
    require(same-list(ids(r,"all"),[n]),"invalid recursor group")
    require(natural(r,"numParams")==np && natural(r,"numIndices")==ni && natural(r,"numMotives")==rs.length,"invalid recursor metadata")
    val rules = r.member("rules").items.map(fn(rule){
      Rule(symbol-id(rule.member("ctor")),natural(rule,"nfields"),expr-at(a,rule.member("rhs")))
    })
    Recursor-spec(rec,rules,r.member("k").flag)
  val minors = specs.map(fn(r){r.rules.length}).sum
  require(rs.all(fn(r){natural(r,"numMinors")==minors}),"invalid minor premise count")
  val ordered = specs.map-indexed fn(i,_)
    val suffix = if i==0 then "rec" else "rec_" ++ i.show
    val (_,id) = intern(a.symbols,n.show ++ "str" ++ suffix,-1)
    match specs.find(fn(s){s.data.name==id})
      Just(s) -> s
      Nothing -> throw("missing recursor " ++ suffix)
  val g = if nested==0 then check-family(a.environment,ind,np,ni,cs,ordered.head.unjust)
          elif np==0 && ni==0 then check-nested(a.environment,ind,cs,ordered)
          else throw("unsupported parameterized nested family")
  a.copy(environment=g,count=a.count+cs.length+rs.length+1)

pub fun record(a : archive, row : json, p : plan) : <div,exn> archive
  match row
    Application-row(id,f,x) ->
      if !a.header then throw("expected a single metadata record")
      val e = export-application(a.expressions.fetch(f),a.expressions.fetch(x),id)
      put-expression(a,id,e)
    Binder-row(id,product,name,domain,body) ->
      if !a.header then throw("expected a single metadata record")
      val _ = a.names.fetch(name)
      val a-type = a.expressions.fetch(domain)
      val e = a.expressions.fetch(body)
      put-expression(a,id,if product then Pi(a-type,e,id) else Lam(a-type,e,id))
    _ -> interpret(p){ record-json(a,row) }

pub fun record-json(a : archive, row : json) : <div,exn,search> archive
  val fs = row.fields
  if !a.header then
    if fs.length!=1 then throw("expected a single metadata record")
    val version = row.member("meta").member("format").member("version").text
    if version != "3.1.0" then throw("unsupported export version " ++ version)
    a.copy(header=True)
  else match fs
    [(tag,j)] -> match tag
      "inductive" -> add-family(a,j)
      "quot" ->
        val ps = j.member("levelParams").items.map(fn(x){name-at(a,x).symbol})
        if !unique(ps) then throw("invalid universe parameters")
        val n = name-at(a,j.member("name"))
        val e = Entry(n.symbol,Decl(ps,expr-at(a,j.member("type")),Nothing,Ordinary))
        val g = check-quotient(a.environment,e,j.member("kind").text,fn(path){builtin(a,path)})
        a.copy(environment=g,count=a.count+1)
      _ -> add-declaration(a,tag,j)
    [p,q] ->
      val ((index,k),(tag,j)) = if p.fst == "ie" || p.fst == "in" || p.fst == "il" then (p,q) else (q,p)
      match index
        "in" -> add-name(a,k.nat,tag,j)
        "il" -> a.copy(levels=a.levels.put(k.nat,read-level(a,tag,j)))
        "ie" ->
          val e = read-expr(a,k.nat,tag,j)
          val next = put-expression(a,k.nat,e)
          with implementation { remember-numeral(next,e) }
          next
        _ -> throw("unknown record tag " ++ index)
    _ -> throw("invalid export record")

// The archive only grows, so a checked pair of constructors remains valid.
fun remember-numeral(a : archive, e : expr) : archive
  match (a.nat-ctors,e)
    (Nothing,NatLit(_,z,s)) -> a.copy(nat-ctors=Just((z,s)))
    _ -> a
