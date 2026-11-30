module sha256spec

import sha256
import std/core/bytes

pub fun main()
  fun check(input : bytes, expected : string)
    val actual = sha256(input)
    if actual!=expected then throw("SHA-256 mismatch: " ++ actual)
  fun letters(n : int){ replicate(97,n).vector.bytes }
  check("".bytes,"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855")
  check("abc".bytes,"ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")
  check(letters(55),"9f4390f8d30c2dd92ec9f095b65e2b9ae9b0a925a5258e241c9f1e910f734318")
  check(letters(56),"b35439a4ac6f0948b6d6f9e3c6af0f5f590ce20f1bde7090ef7970686ec6738a")
  check(letters(64),"ffe054fe7ae0cb6dc65c3af9b61d5209f439851db43d0ba5997337df154668eb")
  check(list(0,255).vector.bytes,"40aff2e9d2d8922e47afd4648e6967497158785fbd1da870e7110266bf944880")
