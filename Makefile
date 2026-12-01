.PHONY: all verify verify-memory verify-cpu verify-interrupt verify-mutations check

all: verify

verify: verify-memory verify-cpu verify-interrupt check verify-mutations

verify-memory verify-cpu verify-interrupt:
	python3 scripts/verify.py $(@:verify-%=%)

check:
	python3 scripts/check_irqchip_dispatch.py

verify-mutations:
	python3 scripts/check_dispatch_mutations.py
