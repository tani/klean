#include <yyjson.h>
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

static int klean_key_cmp(const void* a, const void* b) {
  return strcmp(*(const char* const*)a, *(const char* const*)b);
}

// Export objects require unique keys (including after JSON escape decoding).
// Sort wide objects to avoid a quadratic scan on untrusted input.
static bool klean_valid(yyjson_val* v, size_t depth) {
  if (depth > 2048) return false;
  size_t i, n;
  yyjson_val* item;
  if (yyjson_is_obj(v)) {
    n = yyjson_obj_size(v);
    const char* small[12];
    const char** keys = n <= 12 ? small : calloc(n, sizeof(*keys));
    if (!keys) return false;
    bool ok = true;
    yyjson_val* key;
    yyjson_obj_foreach(v, i, n, key, item) {
      keys[i] = yyjson_get_str(key);
      if (memchr(keys[i], 0, yyjson_get_len(key)) || !klean_valid(item,depth+1)) { ok = false; break; }
      if (n <= 12) {
        for (size_t j = 0; j < i; ++j) if (!strcmp(keys[i],keys[j])) { ok = false; break; }
        if (!ok) break;
      }
    }
    if (n > 12) {
      if (ok) {
        qsort(keys,n,sizeof(*keys),klean_key_cmp);
        for (size_t j = 1; j < n; ++j) if (!strcmp(keys[j-1],keys[j])) { ok = false; break; }
      }
      free(keys);
    }
    return ok;
  }
  if (yyjson_is_arr(v)) {
    yyjson_arr_foreach(v,i,n,item) if (!klean_valid(item,depth+1)) return false;
  }
  return !yyjson_is_real(v) && !(yyjson_is_uint(v) && yyjson_get_uint(v) > INT64_MAX);
}

static bool klean_reserve_line(klean_reader* r, size_t len) {
  if (len > SIZE_MAX - YYJSON_PADDING_SIZE) return false;
  size_t need = (size_t)len + YYJSON_PADDING_SIZE;
  if (r->capacity < need) {
    char* line = realloc(r->line,need);
    if (!line) return false;
    r->line = line;
    r->capacity = need;
  }
  return true;
}

static int klean_parse_line(klean_reader* r, size_t len) {
  memset(r->line + len,0,YYJSON_PADDING_SIZE);
  size_t space = yyjson_read_max_memory_usage(len, YYJSON_READ_INSITU);
  yyjson_alc* alc = space <= sizeof(r->workspace.bytes) ? &r->pool : NULL;
  r->doc = yyjson_read_opts(r->line,len,YYJSON_READ_INSITU,alc,NULL);
  return r->doc && klean_valid(yyjson_doc_get_root(r->doc),0) ? 1 : -1;
}

static int klean_next(intptr_t handle) {
  klean_reader* r = (klean_reader*)handle;
  yyjson_doc_free(r->doc);
  r->doc = NULL;
  ssize_t len = getline(&r->line,&r->capacity,r->file);
  if (len < 0) return feof(r->file) && !ferror(r->file) ? 0 : -2;
  if (!klean_reserve_line(r,len)) return -2;
  return klean_parse_line(r,len);
}

// Batch mode validates and compares the same immutable byte buffer. The
// ordinary file reader continues to read only one physical line at a time.
static kk_std_core_types__maybe klean_read_source(intptr_t handle, kk_context_t* ctx) {
  FILE* file = ((klean_reader*)handle)->file;
  if (fseeko(file,0,SEEK_END) != 0) return kk_std_core_types__new_Nothing(ctx);
  off_t size = ftello(file);
  if (size < 0 || (uintmax_t)size >= KK_SSIZE_MAX || fseeko(file,0,SEEK_SET) != 0)
    return kk_std_core_types__new_Nothing(ctx);
  uint8_t* data;
  kk_bytes_t source = size == 0 ? kk_bytes_empty() : kk_bytes_alloc_buf((kk_ssize_t)size,&data,ctx);
  if ((size > 0 && fread(data,1,(size_t)size,file) != (size_t)size) ||
      fgetc(file) != EOF || ferror(file)) {
    kk_bytes_drop(source,ctx);
    return kk_std_core_types__new_Nothing(ctx);
  }
  return kk_std_core_types__new_Just(kk_bytes_box(source),ctx);
}

static kk_ssize_t klean_source_next(intptr_t handle, kk_bytes_t source, kk_ssize_t offset, kk_context_t* ctx) {
  klean_reader* r = (klean_reader*)handle;
  kk_ssize_t size;
  const uint8_t* bytes = kk_bytes_buf_borrow(source,&size,ctx);
  if (offset < 0 || offset >= size) return -2;
  const uint8_t* start = bytes + offset;
  const uint8_t* newline = memchr(start,'\n',(size_t)(size - offset));
  size_t len = newline ? (size_t)(newline - start) + 1 : (size_t)(size - offset);
  yyjson_doc_free(r->doc);
  r->doc = NULL;
  if (!klean_reserve_line(r,len)) return -2;
  memcpy(r->line,start,len);
  return klean_parse_line(r,len) == 1 ? offset + (kk_ssize_t)len : -1;
}

static kk_ssize_t klean_common_prefix(kk_bytes_t left, kk_bytes_t right, kk_context_t* ctx) {
  kk_ssize_t left_size, right_size;
  const uint8_t* a = kk_bytes_buf_borrow(left,&left_size,ctx);
  const uint8_t* b = kk_bytes_buf_borrow(right,&right_size,ctx);
  const kk_ssize_t size = left_size < right_size ? left_size : right_size;
  kk_ssize_t i = 0;
  while (size - i >= 65536 && memcmp(a+i,b+i,65536) == 0) i += 65536;
  while (i < size && a[i] == b[i]) ++i;
  return i;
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
      // Keys are unique and object lookup is independent of member order.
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

static kk_ndjson__json klean_document(intptr_t handle, bool compact_expressions, kk_context_t* ctx) {
  klean_reader* r = (klean_reader*)handle;
  yyjson_val* row = yyjson_doc_get_root(r->doc);
  if (compact_expressions && yyjson_obj_size(row) == 2) {
    yyjson_val* index = yyjson_obj_get(row,"ie");
    yyjson_val* app = yyjson_obj_get(row,"app");
    if (yyjson_is_int(index) && yyjson_obj_size(app) == 2) {
      yyjson_val* f = yyjson_obj_get(app,"fn");
      yyjson_val* x = yyjson_obj_get(app,"arg");
      if (yyjson_is_int(f) && yyjson_is_int(x)) {
        int64_t id = yyjson_get_sint(index);
        int64_t fn = yyjson_get_sint(f);
        int64_t arg = yyjson_get_sint(x);
        if (id >= 0 && fn >= 0 && arg >= 0) {
          return kk_ndjson__new_Application_row(kk_reuse_null,0,
            kk_integer_from_int64(id,ctx), kk_integer_from_int64(fn,ctx),
            kk_integer_from_int64(arg,ctx), ctx);
        }
      }
    }
    if (yyjson_is_int(index) && yyjson_get_sint(index) >= 0) {
      yyjson_val* binder = yyjson_obj_get(row,"forallE");
      bool product = binder != NULL;
      if (!product) binder = yyjson_obj_get(row,"lam");
      if (yyjson_obj_size(binder) == 4) {
        yyjson_val* name = yyjson_obj_get(binder,"name");
        yyjson_val* domain = yyjson_obj_get(binder,"type");
        yyjson_val* body = yyjson_obj_get(binder,"body");
        yyjson_val* info = yyjson_obj_get(binder,"binderInfo");
        if (yyjson_is_int(name) && yyjson_get_sint(name) >= 0 &&
            yyjson_is_int(domain) && yyjson_get_sint(domain) >= 0 &&
            yyjson_is_int(body) && yyjson_get_sint(body) >= 0 &&
            (yyjson_equals_str(info,"default") || yyjson_equals_str(info,"implicit") ||
             yyjson_equals_str(info,"strictImplicit") || yyjson_equals_str(info,"instImplicit"))) {
          return kk_ndjson__new_Binder_row(kk_reuse_null,0,
            kk_integer_from_int64(yyjson_get_sint(index),ctx), product,
            kk_integer_from_int64(yyjson_get_sint(name),ctx),
            kk_integer_from_int64(yyjson_get_sint(domain),ctx),
            kk_integer_from_int64(yyjson_get_sint(body),ctx), ctx);
        }
      }
    }
  }
  return klean_value(row,ctx);
}
