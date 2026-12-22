# Direct build against a prebuilt Mathlib, compiling only what changed.
#   make -j2 LEAN_PACKAGE_DIR=/path/to/.lake/packages
# Without a prebuilt Mathlib use `lake exe cache get && lake build`.
LEAN ?= $(shell command -v lean || echo $(HOME)/.elan/bin/lean)
OUT := .lake/direct
EMPTY :=
SPACE := $(EMPTY) $(EMPTY)
LIBS := $(subst $(SPACE),:,$(wildcard $(LEAN_PACKAGE_DIR)/*/.lake/build/lib/lean))
FLAGS := -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 $(if $(WERROR),-DwarningAsError=true)
SOURCES := $(wildcard DirectedGirth/*.lean)
d = $(patsubst %,$(OUT)/DirectedGirth/%.olean,$(1))

all: $(SOURCES:%.lean=$(OUT)/%.olean)
$(OUT)/%.olean: %.lean
	@test -n "$(LEAN_PACKAGE_DIR)" || { echo "set LEAN_PACKAGE_DIR"; exit 1; }
	@mkdir -p $(@D)
	@LEAN_PATH="$(OUT):$(LIBS)" "$(LEAN)" "+$$(cat lean-toolchain)" $(FLAGS) -o $@ $<
	@echo "built $*"
$(call d,Cycles ConsequencesStatement): $(call d,Statement)
$(call d,Lower Seed Words): $(call d,Cycles)
$(call d,Tuples): $(call d,Code Hits Seed Words)
$(call d,Product): $(call d,Shearer Tuples)
$(call d,Parameters): $(call d,Product)
$(call d,Rates): $(call d,Parameters)
$(call d,Consequences): $(call d,ConsequencesStatement Lower)
$(call d,Audit): $(call d,Consequences Rates)
.PHONY: all
