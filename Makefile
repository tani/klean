CC ?= cc
KOKA ?= koka
PYTHON ?= python3
prefix ?= /usr/local
bindir ?= $(prefix)/bin
BUILD_DIR ?= build

BIN := $(BUILD_DIR)/bin
SOURCES := $(wildcard src/*.kk src/*.c src/*.h)
YYJSON := vendor/yyjson/yyjson.c vendor/yyjson/yyjson.h
C_BACKEND = --cc="$(CC)" --ccopts="$(CPPFLAGS) $(CFLAGS)" --cclinkopts="$(LDFLAGS)"

.PHONY: all check install clean

all: $(BIN)/klean

$(BIN)/klean: src/klean.kk $(SOURCES) $(YYJSON) Makefile
	mkdir -p "$(@D)"
	$(KOKA) -r -O3 $(KOKAFLAGS) $(C_BACKEND) -isrc --ccincdir=vendor/yyjson \
		--builddir="$(BUILD_DIR)/.koka" -o "$@" "$<"

$(BIN)/%spec: tests/%spec.kk $(SOURCES) Makefile
	mkdir -p "$(@D)"
	$(KOKA) $(KOKAFLAGS) $(C_BACKEND) -isrc --builddir="$(BUILD_DIR)/.koka-tests/$*" -o "$@" "$<"

check: all $(BIN)/sha256spec $(BIN)/searchspec
	"$(BIN)/sha256spec"
	$(PYTHON) -c 'import subprocess, sys; subprocess.run([sys.argv[1]], check=True, timeout=15)' "$(BIN)/searchspec"
	$(PYTHON) tests/check.py "$(BIN)/klean"
	$(PYTHON) tests/parallel.py "$(BIN)"

install: all
	install -d "$(DESTDIR)$(bindir)"
	install -m 755 "$(BIN)/klean" "$(DESTDIR)$(bindir)"

clean:
	$(RM) -r "$(BUILD_DIR)/.koka" "$(BUILD_DIR)/.koka-tests"
	$(RM) "$(BIN)/klean" "$(BIN)/sha256spec" "$(BIN)/searchspec"
