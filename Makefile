.SUFFIXES:
.DELETE_ON_ERROR:

.PHONY: verify verify-core verify-math verify-readme self-test lint comply

verify:
	bash scripts/verify.sh

verify-core:
	bash scripts/verify.sh --core-only

verify-math:
	bash scripts/verify.sh --math-only

verify-readme:
	bash scripts/verify_readme.sh

self-test:
	bash scripts/verify.sh --self-test
	bash scripts/verify_readme.sh --self-test
	bash scripts/verify_contracts.sh --self-test
	bash scripts/check_kernel_bugs.sh --self-test

lint:
	bash -n scripts/verify.sh scripts/verify_readme.sh scripts/verify_contracts.sh scripts/check_kernel_bugs.sh
	shellcheck -S error scripts/verify.sh scripts/verify_readme.sh scripts/verify_contracts.sh scripts/check_kernel_bugs.sh
	bashrs lint scripts/verify.sh scripts/verify_readme.sh scripts/check_kernel_bugs.sh

comply:
	pmat comply check
