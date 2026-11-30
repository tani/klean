#include <errno.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <unistd.h>

static int32_t klean_check_job(kk_function_t work, uint64_t index, kk_context_t* ctx) {
  kk_function_t callback = kk_function_dup(work, ctx);
  return kk_function_call(int32_t,
    (kk_function_t, int64_t, kk_context_t*), callback, (callback, (int64_t)index, ctx), ctx);
}

static int32_t klean_worker(_Atomic uint64_t* next, uint64_t size,
                            kk_function_t work, kk_context_t* ctx) {
  // A relaxed fetch-add assigns each job to exactly one worker.
  for (;;) {
    uint64_t index = atomic_fetch_add_explicit(next, 1, memory_order_relaxed);
    if (index >= size) return 0;
    if (klean_check_job(work, index, ctx) != 0) {
      // Leave jobs already in progress alone and stop new assignments.
      atomic_store_explicit(next, size, memory_order_relaxed);
      return 1;
    }
  }
}

// Fork only after the importer has closed the input. Share queue indices;
// each child uses its inherited Koka heap for all proof evaluation.
static int32_t klean_workers(int32_t count, int64_t jobs, kk_function_t work, kk_context_t* ctx) {
  uint64_t size = (uint64_t)jobs;
  if (count == 1) {
    int32_t failed = 0;
    for (uint64_t i = 0; i < size && !failed; ++i) failed = klean_check_job(work, i, ctx);
    kk_function_drop(work, ctx);
    return failed;
  }

  _Atomic uint64_t* next = mmap(NULL, sizeof(*next), PROT_READ | PROT_WRITE,
                                MAP_SHARED | MAP_ANONYMOUS, -1, 0);
  pid_t* children = calloc((size_t)count, sizeof(*children));
  int32_t started = 0;
  if (next != MAP_FAILED && children != NULL && fflush(NULL) == 0) {
    atomic_init(next, 0);
    if (atomic_is_lock_free(next)) {
      for (; started < count; ++started) {
        pid_t pid = fork();
        if (pid == 0) _exit(klean_worker(next, size, work, ctx));
        if (pid < 0) break;
        children[started] = pid;
      }
      if (started != count) atomic_store_explicit(next, size, memory_order_relaxed);
    }
  }

  int32_t failed = started != count;
  for (int32_t i = 0; i < started; ++i) {
    int status;
    pid_t pid;
    do {
      pid = waitpid(children[i], &status, 0);
    } while (pid < 0 && errno == EINTR);
    if (pid < 0 || !WIFEXITED(status) || WEXITSTATUS(status) != 0) failed = 1;
  }
  if (next != MAP_FAILED) munmap(next, sizeof(*next));
  free(children);
  kk_function_drop(work, ctx);
  return failed;
}
