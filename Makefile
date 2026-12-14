# GHProof — one-command build and verification.
#
#   make               # download mathlib cache, build (sequential), then verify
#   make build         # download mathlib cache and build only (sequential, ~5 GB RAM peak)
#   make build-parallel# same, letting lake parallelise (needs >= 24 GB RAM)
#   make verify        # re-run the verification scripts against the existing build.log
#   make certs         # verify the Arb certificates only
#   make clean         # remove build artefacts
#
PYTHON ?= python3
LAKE   ?= lake

.PHONY: all build build-parallel verify certs clean

all: build verify

build:
	$(LAKE) exe cache get
	bash scripts/build_sequential.sh

build-parallel:
	$(LAKE) exe cache get
	bash scripts/build_parallel.sh

verify:
	if [ ! -f build.log ]; then echo "no build.log: run 'make build' first"; exit 1; fi
	$(PYTHON) scripts/verify_build.py --log build.log
	$(PYTHON) scripts/verify_certs.py

certs:
	$(PYTHON) scripts/verify_certs.py

clean:
	$(LAKE) clean || true
	rm -f build.log
