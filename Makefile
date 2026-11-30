KOKA ?= koka
PYTHON ?= python3
PREFIX ?= /usr/local
BUILD_DIR ?= build
BINDIR := $(abspath $(BUILD_DIR)/bin)
SOURCES := $(wildcard src/*.kk src/*.c src/*.h)

ifeq ($(shell uname -s),Linux)
ifeq ($(origin CC),default)
CC := gcc
endif
KLEAN_CFLAGS ?= -O3 -march=native -mtune=native -flto
endif

YYJSON_DIR := $(abspath vendor/yyjson)
YYJSON_SOURCES := $(YYJSON_DIR)/yyjson.c $(YYJSON_DIR)/yyjson.h

.PHONY: all check install clean

all: $(BINDIR)/klean $(BINDIR)/klean-parallel

$(BINDIR)/klean: $(SOURCES) $(YYJSON_SOURCES) Makefile
	mkdir -p "$(BINDIR)"
	cd src && $(KOKA) -r -O3 --cc="$(CC)" --ccincdir="$(YYJSON_DIR)" \
		--ccopts="$(KLEAN_CFLAGS) $(CPPFLAGS) $(CFLAGS)" \
		--cclinkopts="$(KLEAN_CFLAGS) $(LDFLAGS)" \
		--builddir="$(abspath $(BUILD_DIR)/.koka)" -o "$@" klean.kk

$(BINDIR)/klean-parallel: src/klean-parallel
	mkdir -p "$(BINDIR)"
	install -m 755 "$<" "$@"

$(BINDIR)/%spec: tests/%spec.kk $(SOURCES) Makefile
	mkdir -p "$(BINDIR)"
	$(KOKA) -isrc --builddir="$(abspath $(BUILD_DIR)/.koka-tests)/$*" -o "$@" "$<"

check: all $(BINDIR)/sha256spec $(BINDIR)/searchspec
	"$(BINDIR)/sha256spec"
	$(PYTHON) -c 'import subprocess, sys; subprocess.run([sys.argv[1]], check=True, timeout=15)' "$(BINDIR)/searchspec"
	$(PYTHON) tests/check.py "$(BINDIR)/klean"
	$(PYTHON) tests/parallel.py "$(BINDIR)"

install: all
	install -d "$(DESTDIR)$(PREFIX)/bin"
	install -m 755 "$(BINDIR)/klean" "$(BINDIR)/klean-parallel" "$(DESTDIR)$(PREFIX)/bin"

clean:
	rm -rf "$(abspath $(BUILD_DIR)/.koka)" "$(abspath $(BUILD_DIR)/.koka-tests)"
	rm -f "$(BINDIR)/klean" "$(BINDIR)/klean-parallel" "$(BINDIR)/sha256spec" "$(BINDIR)/searchspec"
