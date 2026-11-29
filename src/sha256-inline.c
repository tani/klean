#include <openssl/sha.h>

static kk_string_t klean_sha256(kk_string_t text, kk_context_t* ctx) {
  kk_ssize_t length;
  const char* bytes = kk_string_cbuf_borrow(text, &length, ctx);
  unsigned char digest[SHA256_DIGEST_LENGTH];
  SHA256((const unsigned char*)bytes, (size_t)length, digest);
  const char digits[] = "0123456789abcdef";
  char hex[SHA256_DIGEST_LENGTH * 2];
  for (size_t i = 0; i < sizeof(digest); i++) {
    hex[2*i] = digits[digest[i] >> 4];
    hex[2*i+1] = digits[digest[i] & 15];
  }
  return kk_string_alloc_from_utf8n(sizeof(hex), hex, ctx);
}
