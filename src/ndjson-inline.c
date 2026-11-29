#include <jansson.h>
#include <stdio.h>
#include <stdlib.h>

static intptr_t klean_open(kk_string_t path, kk_context_t* ctx) {
  return (intptr_t)fopen(kk_string_cbuf_borrow(path, NULL, ctx), "rb");
}

static intptr_t klean_next(intptr_t handle, kk_context_t* ctx) {
  FILE* file = (FILE*)handle;
  char* line = NULL;
  size_t capacity = 0;
  ssize_t count = getline(&line, &capacity, file);
  if (count < 0) {
    free(line);
    return feof(file) && !ferror(file) ? 0 : -2;
  }
  json_t* row = json_loadb(line, (size_t)count, JSON_REJECT_DUPLICATES | JSON_ALLOW_NUL, NULL);
  free(line);
  return row ? (intptr_t)row : -1;
}

static kk_string_t klean_string(intptr_t node, kk_context_t* ctx) {
  json_t* value = (json_t*)node;
  return kk_string_alloc_from_utf8n(json_string_length(value), json_string_value(value), ctx);
}
