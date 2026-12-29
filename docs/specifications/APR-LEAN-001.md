# Specification: APR-LEAN-001 — `aprender-lean` Reusable Proof Library & Prover Corpus Roadmap

**Status:** Reconciled v1.1 | **Scope:** `paiml/aprender-lean` (`v0.1.0` → `v0.5.0`) + `aprender-contracts` (`pv`) | **Toolchain:** `leanprover/lean4:v4.38.0-rc2` (converging on `v4.38.0` stable) | **License:** MIT

This specification establishes `paiml/aprender-lean` as the shared, reusable, kernel-checked Lean 4 proof library for the Sovereign AI Stack (`aprender`, `ruchy`, `whisper.apr`, `apr code`, and `apr publish`). It eliminates duplicated proofs across repositories, enforces blocking verification gates (`PVL-F3`), prevents proof slop via independent kernel replay, and supplies standalone verified theorems for external RLVR prover corpus publishing (`paiml/apr-lean4-contracts`).

---

## 1. Architecture & Hard Boundaries

### 1.1 Dual-Package Split (Zero-Mathlib Root + Opt-In Math)
- **Root package `aprender-lean` (`AprenderLeanCore`, `core/`)**: Strictly pure Lean 4 core with **zero Mathlib**, zero `sorry`, zero `admit`, zero `sorryAx`, zero `native_decide`, zero `unsafe`, zero `@[extern]`/`@[implemented_by]`, and zero custom axioms. Clean `lake build AprenderLeanCore` must complete in **`< 15 seconds`** (currently `< 2s`).
- **Opt-in sub-package `aprender-lean-math` (`AprenderLeanMath`, `math/`)**: Real-valued ML kernel proofs (`RVec`, `Softmax`, `Attention`, `Norm`, `Rounding`, `Gauge`, `Hadamard`, `Descent`) using selective Mathlib 4.38 and selective `cslib` imports (never umbrella `import Mathlib` or `import Cslib`).
- **Distinct top-level prefixes**: `AprenderLeanCore.*` and `AprenderLeanMath.*` prevent `LEAN_PATH` shadowing when downstream repositories import both packages.

### 1.2 Hard Repository Boundaries
- **Pure Lean 4 + POSIX Shell Gates Only**: `paiml/aprender-lean` contains zero Rust crates, zero Python scripts, and zero Hugging Face HTTP/upload code.
- **Canonical Distribution**:
  - **GitHub + Lean Reservoir**: Root `lakefile.toml` exposes zero-Mathlib `AprenderLeanCore` (`MIT`). Consumer repos pin immutable release tags once `v4.38.0` stable lands.
  - **Hugging Face (`paiml/apr-lean4-contracts`)**: Exported externally by `apr publish dataset` (`APR-PUBLISH-001`) as Parquet shards with standalone `lake env lean` replay verification (`PV-LEAN-006`).

---

## 2. Four-Wave Core Library Roadmap (`AprenderLeanCore`, Zero Mathlib)

| Wave | Target | Namespace (`core/AprenderLeanCore/...`) | Reusable Abstractions | Contract IDs |
|---|---|---|---|---|
| **Wave 1** | `v0.1.0` | `Data/LinearCursor.lean` | Generalized `(epoch, shard, offset) ↔ Nat` cursor bijection & resume equivalence | `PV-PRETRAIN-001` |
| **Wave 1** | `v0.1.0` | `Config/Budget.lean` | Basis-point (`10000`) mixture conservation, `alignUp` divisibility, WSD phase bounds, diet budgets | `PV-RUCHY-ML-001/002` |
| **Wave 1** | `v0.1.0` | `State/AtomicCommit.lean` | Crash-safe `idle → tempWritten → fsynced → verified → committed` state machine | `PV-PRETRAIN-007` |
| **Wave 2** | `v0.2.0` | `Mask/CausalDoc.lean` | Causal + document-boundary zero-leakage attention mask algebra | `PV-PRETRAIN-002` |
| **Wave 2** | `v0.2.0` | `Kernel/ChunkWindow.lean` | Exact-cover GPU `ExactTileLaunch` bounds & monotonic streaming `ChunkWindow` | `PV-RUCHY-ML-004`, `PV-WAPR-003` |
| **Wave 2** | `v0.2.0` | `Optim/MuonMup.lean` | Pure-core fixed-point μP width invariance & exact integer Newton-Schulz contraction | `PV-PRETRAIN-003/004` |
| **Wave 3** | `v0.3.0` | `RLVR/BoundedReward.lean` | Universal `[0, 1000]` milli-reward verifier algebra with fail-closed zeroing | `PV-RLVR-001`, `PV-WAPR-005`, `PV-RUCHY-ML-005` |
| **Wave 3** | `v0.3.0` | `Security/ReceiptGate.lean` | Air-gap telemetry rejection, L22 byte conservation, hash & test integrity combinators | `PV-CODE-001/002/004/005`, `PV-PUB-001/004` |
| **Wave 4** | `v0.4.0`–`v0.5.0` | `Discrete/DiscreteCore.lean` | Mathlib-free modular congruence/power, GCD/divisibility, and combinatorial seed lemmas | `PV-MATH-001/002` |

These Waves extend the existing zero-Mathlib foundation (`Shape`, `Quantize`, `Indexing`, `Tile`, `Stride`, `Tactics`).

---

## 3. Blocking Verification & Falsification Matrix (`PV-LEAN-001`..`006`)

All proof checks run as **mandatory blocking CI gates** on clean-room self-hosted runners (zero advisory or `continue-on-error` Lean jobs — permanently closing `PVL-F3`).

| Contract ID | Invariant | Verification Mechanism | Jidoka Halt Condition |
|---|---|---|---|
| `PV-LEAN-001` | **Pure Core Hygiene**: Zero Mathlib/Cslib imports in `core/`; zero `sorry`, `admit`, `sorryAx`, `native_decide`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `unsafe`, `@[extern]`, `@[implemented_by]`, or custom axioms outside `{propext, Classical.choice, Quot.sound}`. | `scripts/verify.sh` static scan + `core/Axioms.lean` & `math/Axioms.lean` compile-time `apl_axioms_subset`. | Any forbidden token, axiom, or Mathlib import in `core/`. |
| `PV-LEAN-002` | **Sub-15s Core Build Budget**: Clean `lake build AprenderLeanCore` completes in `< 15,000 ms`. | Timed `lake build AprenderLeanCore` gate inside `scripts/verify.sh`. | Elapsed build time `>= 15,000 ms`. |
| `PV-LEAN-003` | **Independent Kernel Re-Verification**: Exported proof environments pass external typechecking. | Bundled `leanexport` + `leanchecker --silent --from-export` on every PR; optional `Comparator` / `con-leche` release-tag layer once upstream supports `v4.38.0` stable. | Any kernel replay discrepancy or empty export. |
| `PV-LEAN-004` | **Mandatory `pv` Theorem Pairing**: Every `contracts/pv/*.contract.yaml` `lean_theorem:` resolves to a verified theorem in `Axioms.lean`. | Zero-dep `scripts/verify_contracts.sh` (`--self-test` + anti-vacuity) in CI + external `pv lint --gate theorem-pairing`. | Missing theorem, empty contract dir, or broken pairing. |
| `PV-LEAN-005` | **Cross-Repo Pinning Determinism**: Identical `lean-toolchain` across root, `math/`, `docbuild/`, and `examples/quickstart/`; pinned `lake-manifest.json`; downstream repos pin immutable release tags. | `scripts/verify_readme.sh` toolchain parity gate + manifest pinning. | Toolchain drift or unpinned manifest. |
| `PV-LEAN-006` | **Standalone RLVR Corpus Integrity**: Every row exported externally to `paiml/apr-lean4-contracts` replays standalone via `lake env lean` with verified BLAKE3 digest. | External `apr publish dataset` standalone replay verifier (`APR-PUBLISH-001`). | Any failing proof row or digest mismatch. |

---

## 4. Phased Release Schedule (`v0.1.0` → `v0.5.0`)

| Release | Milestone | Mandatory Exit Gate |
|---|---|---|
| `v0.1.0` | Core Foundation + Reservoir root `lakefile.toml` + `LinearCursor`, `Budget`, `AtomicCommit` + `PV-LEAN-001/002/004/005` gates | Clean Core build `< 15s`, `0` warnings, `100%` axiom & contract coverage, `leanchecker` green |
| `v0.2.0` | Kernels & Numerics: `CausalDoc`, `ChunkWindow` (`ExactTileLaunch`), `MuonMup` | Imported cleanly by downstream repos via immutable tag; `leanchecker` green |
| `v0.3.0` | Verifiers & Security: `BoundedReward`, `ReceiptGate`; external export to `paiml/apr-lean4-contracts` | 100% standalone corpus replay (`PV-LEAN-006`) |
| `v0.4.0`–`v0.5.0` | Uncensored Discrete Math Pack (`DiscreteCore`) + external prover challenge harnesses | Clean Core build `< 15s`, zero Mathlib, `PV-LEAN-001..006` green |
