module sha256

import std/num/int32
import std/core/bytes

val initial = [
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
  0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19
].map(fn(x) x.uint32)

val constants = [
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5,
  0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3,
  0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc,
  0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
  0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
  0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3,
  0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5,
  0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208,
  0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
].map(fn(x) x.uint32)

fun s0(x : int32)
  x.rotr(7) ^ x.rotr(18) ^ x.shr(3)

fun s1(x : int32)
  x.rotr(17) ^ x.rotr(19) ^ x.shr(10)

fun big-s0(x : int32)
  x.rotr(2) ^ x.rotr(13) ^ x.rotr(22)

fun big-s1(x : int32)
  x.rotr(6) ^ x.rotr(11) ^ x.rotr(25)

fun ch(x : int32, y : int32, z : int32)
  z ^ and(x,y ^ z)

fun maj(x : int32, y : int32, z : int32)
  and(x,y) ^ and(z,x ^ y)

fun chunks(xs : list<a>, n : int) : div list<list<a>>
  match xs
    Nil -> []
    _ -> Cons(xs.take(n),chunks(xs.drop(n),n))

fun word(xs : list<int>) : int32
  xs.foldl(0.int32,fn(w,b) w.shl(8) + b.int32)

fun schedule(ws : list<int32>)
  fold(48,ws,fn(_,w)
    val at = fn(i) w.drop(w.length - i).head(0.int32)
    w ++ [s1(at(2)) + at(7) + s0(at(15)) + at(16)]
  )

fun step(hs : list<int32>, kw : (int32,int32))
  match (hs,kw)
    ([a,b,c,d,e,f,g,h],(k,w)) ->
      val t1 = h + big-s1(e) + ch(e,f,g) + k + w
      val t2 = big-s0(a) + maj(a,b,c)
      [t1+t2,a,b,c,d+t1,e,f,g]
    _ -> hs

fun compress(hs : list<int32>, block : list<int>)
  val ws = block.chunks(4).map(word).schedule
  val result = zip(constants,ws).foldl(hs,step)
  zip(hs,result).map(fn((x,y)) x+y)

fun pad(xs : list<int>)
  val n = xs.length
  val zeros = (55 - n % 64 + 64) % 64
  val size = list(0,7).map(fn(i) ((8*n) / (256 ^ (7 - i))) % 256)
  xs ++ [128] ++ replicate(0,zeros) ++ size

pub fun sha256(input : bytes) : div string
  input.list.pad.chunks(64).foldl(initial,compress)
    .map(fn(x) x.show-hex32(8,False,"")).join
