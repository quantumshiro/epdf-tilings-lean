LEAN_DIR := .
VERIFY := $(CURDIR)/verification
BUILD := $(CURDIR)/build
.PHONY: all check audit
all: check audit

check:
	python3 -B verification/examples.py
	python3 -B verification/review.py
	python3 -B verification/unequal_tiles.py

audit:
	lake build EPDF
	mkdir -p build
	cd "$(LEAN_DIR)" && lake env lean "$(VERIFY)/Audit.lean" > "$(BUILD)/axioms.txt"
	cd "$(LEAN_DIR)" && lake env lean -R "$(VERIFY)" -o "$(BUILD)/OddClosure.olean" "$(VERIFY)/OddClosure.lean" > "$(BUILD)/odd.log"
	cd "$(LEAN_DIR)" && lake env lean -R "$(VERIFY)" -o "$(BUILD)/Matched.olean" "$(VERIFY)/Matched.lean" > "$(BUILD)/match.log"
	cd "$(LEAN_DIR)" && lake env lean -R "$(VERIFY)" -o "$(BUILD)/TilingGap.olean" "$(VERIFY)/TilingGap.lean" > "$(BUILD)/gap10.log"
	cd "$(LEAN_DIR)" && LEAN_PATH="$(BUILD):$$LEAN_PATH" lake env lean -R "$(VERIFY)" -o "$(BUILD)/Equality.olean" "$(VERIFY)/Equality.lean" > "$(BUILD)/equality.log"
	cd "$(LEAN_DIR)" && LEAN_PATH="$(BUILD):$$LEAN_PATH" lake env lean -R "$(VERIFY)" -o "$(BUILD)/SharpCutoff.olean" "$(VERIFY)/SharpCutoff.lean" > "$(BUILD)/sharp10.log"
	cd "$(LEAN_DIR)" && lake env lean -R "$(VERIFY)" -o "$(BUILD)/GoldSelection.olean" "$(VERIFY)/GoldSelection.lean" > "$(BUILD)/gsel.log"
	cd "$(LEAN_DIR)" && lake env lean -R "$(VERIFY)" -o "$(BUILD)/Graph.olean" "$(VERIFY)/Graph.lean" > "$(BUILD)/graph.log"
	cd "$(LEAN_DIR)" && LEAN_PATH="$(BUILD):$$LEAN_PATH" lake env lean -R "$(VERIFY)" -o "$(BUILD)/Cayley.olean" "$(VERIFY)/Cayley.lean" > "$(BUILD)/cayley.log"
	cd "$(LEAN_DIR)" && LEAN_PATH="$(BUILD):$$LEAN_PATH" lake env lean -R "$(VERIFY)" -o "$(BUILD)/GraphLimit.olean" "$(VERIFY)/GraphLimit.lean" > "$(BUILD)/graphlimit.log"
	cd "$(LEAN_DIR)" && lake env lean -R "$(VERIFY)" -o "$(BUILD)/Review.olean" "$(VERIFY)/Review.lean" > "$(BUILD)/review.log"
	cd "$(LEAN_DIR)" && lake env lean -R "$(VERIFY)" -o "$(BUILD)/PlaneLimit.olean" "$(VERIFY)/PlaneLimit.lean" > "$(BUILD)/plane.log"
	cd "$(LEAN_DIR)" && LEAN_PATH="$(BUILD):$$LEAN_PATH" lake env lean -R "$(VERIFY)" -o "$(BUILD)/PeriodsLimit.olean" "$(VERIFY)/PeriodsLimit.lean" > "$(BUILD)/periods.log"
	cat build/axioms.txt build/odd.log build/match.log build/equality.log build/graph.log build/cayley.log build/graphlimit.log build/review.log build/gap10.log build/sharp10.log build/gsel.log build/plane.log build/periods.log > build/audit.txt
	diff -u verification/axioms.txt build/audit.txt
	cd "$(LEAN_DIR)" && LEAN_PATH="$(BUILD):$$LEAN_PATH" lake env lean "$(VERIFY)/Dependencies.lean" > "$(BUILD)/dependencies.md"
	diff -u verification/dependencies.md build/dependencies.md
