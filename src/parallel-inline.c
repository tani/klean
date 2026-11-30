#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/wait.h>
#include <unistd.h>

// Run from the single-threaded importer after its input has been closed.
static int32_t klean_workers(int32_t count, kk_function_t work, kk_context_t* ctx) {
  if (count == 1) {
    return kk_function_call(int32_t,
      (kk_function_t, int32_t, kk_context_t*), work, (work, 0, ctx), ctx);
  }
  pid_t* children = calloc((size_t)count, sizeof(*children));
  int32_t started = 0;
  if (children != NULL && fflush(NULL) == 0) {
    for (; started < count; ++started) {
      pid_t pid = fork();
      if (pid == 0) {
        int32_t status = kk_function_call(int32_t,
          (kk_function_t, int32_t, kk_context_t*), work, (work, started, ctx), ctx);
        _exit(status == 0 ? 0 : 1);
      }
      if (pid < 0) break;
      children[started] = pid;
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
  free(children);
  kk_function_drop(work, ctx);
  return failed;
}
