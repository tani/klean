CC ?= cc
KOKA ?= koka
PYTHON ?= python3
prefix ?= /usr/local
bindir ?= $(prefix)/bin
BUILD_DIR ?= build
PGO_INPUT ?= Init.ndjson
LLVM_PROFDATA ?= llvm-profdata

BIN := $(BUILD_DIR)/bin
SOURCES := $(wildcard src/*.kk src/*.c src/*.h)
YYJSON := vendor/yyjson/yyjson.c vendor/yyjson/yyjson.h
C_BACKEND = --cc="$(CC)" --ccopts="$(CPPFLAGS) $(CFLAGS)" --cclinkopts="$(LDFLAGS)"
KLEAN_BUILD = $(KOKA) -r -O3 $(KOKAFLAGS) $(C_BACKEND) -isrc --ccincdir=vendor/yyjson

.PHONY: all check install clean

all: $(BIN)/klean

$(BIN)/klean: src/klean.kk $(SOURCES) $(YYJSON) Makefile
	mkdir -p "$(@D)"
	$(KLEAN_BUILD) --builddir="$(BUILD_DIR)/.koka" -o "$@" "$<"

PGO_ROOT := $(BUILD_DIR)/.pgo
PGO_PROFILE_gcc := $(PGO_ROOT)/gcc/profile.stamp
PGO_PROFILE_clang := $(PGO_ROOT)/clang/default.profdata

ifneq ($(filter $(BIN)/kleanopt $(PGO_PROFILE_gcc) $(PGO_PROFILE_clang),$(MAKECMDGOALS)),)
PGO_COMPILER := $(shell $(CC) -dM -E -x c /dev/null | awk '$$2 == "__clang__" { clang=1 } $$2 == "__GNUC__" { gcc=1 } END { if (clang) print "clang"; else if (gcc) print "gcc" }')
ifeq ($(PGO_COMPILER),)
$(error PGO requires GCC or Clang in CC)
endif

PGO_DIR = $(abspath $(PGO_ROOT)/$(PGO_COMPILER))
PGO_WARN_gcc = -Werror=coverage-mismatch -Werror=missing-profile
PGO_WARN_clang = -Werror=profile-instr-out-of-date -Werror=profile-instr-unprofiled

empty :=
space := $(empty) $(empty)
PGO_INPUT_FILE = $(subst $(space),\$(space),$(PGO_INPUT))

# GCC uses the object paths to look up counters during the second build.
pgo-build = $(KLEAN_BUILD) --ccopts="$(1) $(2)" --cclinkopts="$(1)" \
	--outputdir="$(PGO_DIR)/obj" -o "$(PGO_DIR)/kleanopt" src/klean.kk

define pgo-instrument
$(if $(filter $(1),$(PGO_COMPILER)),,$(error $@ requires CC to select $(1)))
@test -f "$(PGO_INPUT)" && test -r "$(PGO_INPUT)" || { echo "set PGO_INPUT to a readable Lean NDJSON file" >&2; exit 1; }
$(RM) -r "$(PGO_DIR)"
mkdir -p "$(PGO_DIR)"
$(call pgo-build,-fprofile-generate=$(PGO_DIR))
endef

$(PGO_PROFILE_gcc) $(PGO_PROFILE_clang): $(PGO_INPUT_FILE) $(SOURCES) $(YYJSON) Makefile

$(PGO_PROFILE_gcc):
	$(call pgo-instrument,gcc)
	"$(PGO_DIR)/kleanopt" -J 1 -- "$(PGO_INPUT)"
	@test -n "$$(find "$(PGO_DIR)" -name '*.gcda' -type f -print -quit)"
	touch "$@"

$(PGO_PROFILE_clang):
	@"$(LLVM_PROFDATA)" --version >/dev/null || { echo "set LLVM_PROFDATA to a compatible llvm-profdata" >&2; exit 1; }
	$(call pgo-instrument,clang)
	LLVM_PROFILE_FILE="$(PGO_DIR)/run.profraw" "$(PGO_DIR)/kleanopt" -J 1 -- "$(PGO_INPUT)"
	"$(LLVM_PROFDATA)" merge -o "$@.tmp" "$(PGO_DIR)/run.profraw"
	mv -f "$@.tmp" "$@"

$(BIN)/kleanopt: $(PGO_PROFILE_$(PGO_COMPILER))
	mkdir -p "$(@D)"
	$(RM) -r "$(PGO_DIR)/obj" "$(PGO_DIR)/kleanopt"
	$(call pgo-build,-fprofile-use=$(PGO_DIR),$(PGO_WARN_$(PGO_COMPILER)))
	mv -f "$(PGO_DIR)/kleanopt" "$@"
endif

$(BIN)/%spec: tests/%spec.kk $(SOURCES) Makefile
	mkdir -p "$(@D)"
	$(KOKA) $(KOKAFLAGS) $(C_BACKEND) -isrc --builddir="$(BUILD_DIR)/.koka-tests/$*" -o "$@" "$<"

check: all $(BIN)/searchspec
	$(PYTHON) -c 'import subprocess, sys; subprocess.run([sys.argv[1]], check=True, timeout=15)' "$(BIN)/searchspec"
	$(PYTHON) tests/check.py "$(BIN)/klean"
	$(PYTHON) tests/parallel.py "$(BIN)"

install: all
	install -d "$(DESTDIR)$(bindir)"
	install -m 755 "$(BIN)/klean" "$(DESTDIR)$(bindir)"

clean:
	$(RM) -r "$(BUILD_DIR)/.koka" "$(BUILD_DIR)/.koka-tests" "$(PGO_ROOT)"
	$(RM) "$(BIN)/klean" "$(BIN)/searchspec" "$(BIN)/kleanopt"
