# Contributing to aprender-lean

Contributions of clean, reusable, kernel-checked Lean 4 proofs are welcome under the [MIT License](LICENSE).

## Quality Bar

Every pull request must pass the 4-layer verification pipeline (`make verify` and `make self-test`):

1. **Zero Escape Hatches & Zero Warnings**: No `sorry`, `admit`, `sorryAx`, or compiler warnings in `AprenderLeanCore` or `AprenderLeanMath`. Keep `autoImplicit = false` and `relaxedAutoImplicit = false`.
2. **100% Coverage & Axiom Audit**:
   - Register every new `theorem` in `core/Axioms.lean` or `math/Axioms.lean` (pinned strictly to `[propext, Classical.choice, Quot.sound]`).
   - Cover every public `def` with at least one theorem.
   - Exercise every tactic `macro` with a kernel-checked `example`.
3. **Selective Imports Only**: Never use umbrella `import Mathlib` or `import Cslib`; import only the minimal submodules needed.
4. **Independent Kernel Replay**: `leanexport` + `leanchecker --silent --from-export` must pass on both packages.
5. **Provable Docs**: Update `README.md`, `docs/hero.svg`, and `docs/index.html` counts and verify with `make verify-readme`.

## Local Verification

```bash
make self-test
make verify-core
make verify
make lint
```
