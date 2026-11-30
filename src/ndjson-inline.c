#include "yyjson.c"
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
  FILE* file;
  char* line;
  size_t capacity;
  yyjson_doc* doc;
  yyjson_alc pool;
  union { max_align_t alignment; char bytes[16384]; } workspace;
} klean_reader;

static intptr_t klean_open(const char* path) {
  FILE* file = fopen(path, "rb");
  if (!file) return 0;
  klean_reader* r = calloc(1, sizeof(*r));
  if (!r) { fclose(file); return 0; }
  r->file = file;
  yyjson_alc_pool_init(&r->pool, r->workspace.bytes, sizeof(r->workspace.bytes));
  return (intptr_t)r;
}

static void klean_close(intptr_t handle) {
  klean_reader* r = (klean_reader*)handle;
  yyjson_doc_free(r->doc);
  free(r->line);
  fclose(r->file);
  free(r);
}

// The exporter supplies unique keys. Check the limits of the recursive
// decoder and the integer representation before converting to Koka values.
static bool klean_valid(yyjson_val* v, size_t depth) {
  if (depth > 2048) return false;
  size_t i, n;
  yyjson_val* item;
  if (yyjson_is_obj(v)) {
    yyjson_val* key;
    yyjson_obj_foreach(v,i,n,key,item) {
      if (memchr(yyjson_get_str(key),0,yyjson_get_len(key)) || !klean_valid(item,depth+1))
        return false;
    }
  } else if (yyjson_is_arr(v)) {
    yyjson_arr_foreach(v,i,n,item) {
      if (!klean_valid(item,depth+1)) return false;
    }
  }
  return !yyjson_is_real(v) && !(yyjson_is_uint(v) && yyjson_get_uint(v) > INT64_MAX);
}

static int klean_next(intptr_t handle) {
  klean_reader* r = (klean_reader*)handle;
  yyjson_doc_free(r->doc);
  r->doc = NULL;
  ssize_t len = getline(&r->line,&r->capacity,r->file);
  if (len < 0) return feof(r->file) && !ferror(r->file) ? 0 : -2;
  size_t need = (size_t)len + YYJSON_PADDING_SIZE;
  if (r->capacity < need) {
    char* line = realloc(r->line,need);
    if (!line) return -2;
    r->line = line;
    r->capacity = need;
  }
  memset(r->line + len,0,YYJSON_PADDING_SIZE);
  size_t space = yyjson_read_max_memory_usage(len, YYJSON_READ_INSITU);
  yyjson_alc* alc = space <= sizeof(r->workspace.bytes) ? &r->pool : NULL;
  r->doc = yyjson_read_opts(r->line,len,YYJSON_READ_INSITU,alc,NULL);
  return r->doc && klean_valid(yyjson_doc_get_root(r->doc),0) ? 1 : -1;
}

static kk_string_t klean_string(yyjson_val* v, kk_context_t* ctx) {
  const uint8_t* text = (const uint8_t*)yyjson_get_str(v);
  return kk_string_convert_from_qutf8(kk_bytes_alloc_dupn(yyjson_get_len(v),text,ctx),ctx);
}

static kk_ndjson__json klean_value(yyjson_val* v, kk_context_t* ctx) {
  size_t i,n;
  yyjson_val *item,*key;
  kk_std_core_types__list xs = kk_std_core_types__new_Nil(ctx);
  switch (yyjson_get_type(v)) {
    case YYJSON_TYPE_OBJ:
      yyjson_obj_foreach(v,i,n,key,item) {
        kk_box_t name = kk_string_box(klean_string(key, ctx));
        kk_box_t value = kk_ndjson__json_box(klean_value(item, ctx), ctx);
        kk_box_t pair = kk_std_core_types__tuple2_box(kk_std_core_types__new_Tuple2(name, value, ctx), ctx);
        xs = kk_std_core_types__new_Cons(kk_reuse_null,0,pair,xs,ctx);
      }
      // The export schema gives object members no order.
      return kk_ndjson__new_Obj(kk_reuse_null, 0, xs, ctx);
    case YYJSON_TYPE_ARR:
      yyjson_arr_foreach(v,i,n,item)
        xs = kk_std_core_types__new_Cons(kk_reuse_null,0,kk_ndjson__json_box(klean_value(item,ctx),ctx),xs,ctx);
      return kk_ndjson__new_Arr(kk_reuse_null,0,kk_std_core_list_reverse(xs,ctx),ctx);
    case YYJSON_TYPE_STR: return kk_ndjson__new_Str(kk_reuse_null,0,klean_string(v,ctx),ctx);
    case YYJSON_TYPE_NUM: return kk_ndjson__new_Num(kk_reuse_null,0,kk_integer_from_int64(yyjson_get_sint(v),ctx),ctx);
    case YYJSON_TYPE_BOOL: return kk_ndjson__new_Flag(kk_reuse_null,0,yyjson_get_bool(v),ctx);
    default: return kk_ndjson__new_Null(ctx);
  }
}

static kk_ndjson__json klean_document(intptr_t handle, kk_context_t* ctx) {
  klean_reader* r = (klean_reader*)handle;
  yyjson_val* row = yyjson_doc_get_root(r->doc);
  return klean_value(row,ctx);
}
