PYTHON ?= python3
VERIFY_FLAGS ?=

.PHONY: all paper audit metadata lean controls compare replay package check-package git-bundle verify

all: audit paper

paper:
	$(PYTHON) scripts/build_paper.py

audit:
	$(PYTHON) scripts/check_sources.py
	$(PYTHON) scripts/check_math.py

metadata:
	@test -f "$(SCHEMA)" || { echo 'Set SCHEMA to the downloaded v0.4 schema path. See VERIFICATION.md.'; exit 1; }
	$(PYTHON) scripts/check_sources.py --schema "$(SCHEMA)"

lean:
	$(PYTHON) scripts/verify.py $(VERIFY_FLAGS)

controls: lean
	$(PYTHON) scripts/controls.py

compare: lean
	env -u LEAN_PATH -u LEAN_SRC_PATH lake comparator --paranoid

replay:
	$(PYTHON) scripts/verify.py $(VERIFY_FLAGS) --replay

package: all
	$(PYTHON) scripts/package.py
	$(PYTHON) scripts/build_paper.py --check-archive

check-package:
	$(PYTHON) scripts/package.py --check
	$(PYTHON) scripts/build_paper.py --check-archive

git-bundle:
	mkdir -p dist
	git bundle create dist/pierce-quarter-power.bundle HEAD refs/heads/main
	git bundle verify dist/pierce-quarter-power.bundle
	git rev-parse --verify HEAD > dist/REVISION
	sha256sum dist/pierce-quarter-power.bundle > dist/BUNDLE.sha256

verify: package
	$(PYTHON) scripts/verify.py $(VERIFY_FLAGS) --replay --comparator
	$(PYTHON) scripts/controls.py
