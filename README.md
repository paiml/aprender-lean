# aprender-lean

![aprender-lean architecture](docs/hero.svg)

[![CI](https://github.com/paiml/aprender-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/paiml/aprender-lean/actions/workflows/ci.yml)
[![Docs](https://img.shields.io/badge/docs-GitHub%20Pages-blue)](https://paiml.github.io/aprender-lean/)
[![Lean](https://img.shields.io/badge/Lean-v4.38.0--rc2-blue)](lean-toolchain)
[![Theorems](https://img.shields.io/badge/theorems-162%20kernel--checked-brightgreen)](scripts/verify.sh)
[![Coverage](https://img.shields.io/badge/axiom%20%26%20macro%20coverage-100%25-brightgreen)](scripts/verify.sh)
[![License: MIT](https://img.shields.io/badge/license-MIT-blue)](LICENSE)

Reusable, kernel-checked Lean 4 (`v4.38.0-rc2`) proof library for machine learning, numerical kernels, and systems verification across the Sovereign AI Stack.

Every numeric claim, module name, theorem count, toolchain pin, and local link in this README, [docs/hero.svg](docs/hero.svg), and [docs/index.html](docs/index.html) is mechanically verified against the live repository by [scripts/verify_readme.sh](scripts/verify_readme.sh).

## Architecture

Two independent Lake sub-packages in one repository with distinct top-level module prefixes (`AprenderLeanCore` and `AprenderLeanMath`) so downstream projects can depend on `core/` alone without Mathlib or import both without `LEAN_PATH` shadowing:

| Package | Path | Prefix | External Dependencies | Modules | Theorems | Tactic Macros |
|---|---|---|---|---:|---:|---:|
| `«aprender-lean»` | [lakefile.toml](lakefile.toml) (`srcDir = "core"`) | `AprenderLeanCore` | None (pure Lean 4) | 15 | 101 | 3 |
| `«aprender-lean-math»` | [math/lakefile.toml](math/lakefile.toml) | `AprenderLeanMath` | `aprender-lean`, Mathlib 4.38, selective `cslib` | 10 | 61 | 4 |
| **Total** | | | **Pinned Lean `v4.38.0-rc2`** | **25** | **162** | **7** |

## Verified Module Inventory

### `core/` (`AprenderLean.Core` — zero Mathlib, builds in <2s)

| Module | Theorems | Scope |
|---|---:|---|
| [AprenderLeanCore/Shape.lean](core/AprenderLeanCore/Shape.lean) | 12 | Tensor shapes, `numElements`, `ceilDiv` tiling, head-dim & GQA divisibility, broadcast compatibility |
| [AprenderLeanCore/Quantize.lean](core/AprenderLeanCore/Quantize.lean) | 7 | `Q4_0`, `Q4_K`, `Q6_K`, `FP8` block/super-block layouts, padded capacity, byte sizes, `clampInt` |
| [AprenderLeanCore/Indexing.lean](core/AprenderLeanCore/Indexing.lean) | 6 | 2D/3D flat-index bounds, 2D `div`/`mod` recovery and injectivity, slice bounds |
| [AprenderLeanCore/Tile.lean](core/AprenderLeanCore/Tile.lean) | 10 | Full-block + tail loop partitioning, bounds elision, disjoint tile injectivity, 2D tiled flat-index safety |
| [AprenderLeanCore/Stride.lean](core/AprenderLeanCore/Stride.lean) | 10 | 1D/2D strided indexing, transpose layouts, packed tile scratch-buffer bounds and disjoint-write injectivity |
| [AprenderLeanCore/Tactics.lean](core/AprenderLeanCore/Tactics.lean) | 0 | Zero-Mathlib tactic macros (`apl_ceil_div`, `apl_index_omega`, `apl_bounds`) + kernel-checked `example` smoke tests |
| [AprenderLeanCore/Data/LinearCursor.lean](core/AprenderLeanCore/Data/LinearCursor.lean) | 5 | Generalized `(epoch, shard, offset) ↔ Nat` cursor bijection and checkpoint resume equivalence (`PV-PRETRAIN-001`) |
| [AprenderLeanCore/Config/Budget.lean](core/AprenderLeanCore/Config/Budget.lean) | 7 | Basis-point (`10000`) mixture conservation, `alignUp` divisibility & tight bounds, WSD schedule cap, diet budgets (`PV-RUCHY-ML-001/002`) |
| [AprenderLeanCore/State/AtomicCommit.lean](core/AprenderLeanCore/State/AtomicCommit.lean) | 6 | Crash-safe `writeTemp → fsync → verify → atomicRename` state machine and generation recovery (`PV-PRETRAIN-007`) |
| [AprenderLeanCore/Mask/CausalDoc.lean](core/AprenderLeanCore/Mask/CausalDoc.lean) | 6 | Causal + document-boundary attention mask zero-leakage, reflexivity, transitivity (`PV-PRETRAIN-002`) |
| [AprenderLeanCore/Kernel/ChunkWindow.lean](core/AprenderLeanCore/Kernel/ChunkWindow.lean) | 6 | Exact-cover GPU `ExactTileLaunch` bounds/injectivity and streaming `ChunkWindow` progress (`PV-RUCHY-ML-004`, `PV-WAPR-003`) |
| [AprenderLeanCore/Optim/MuonMup.lean](core/AprenderLeanCore/Optim/MuonMup.lean) | 6 | Pure-core fixed-point μP width-scaling invariance and integer Newton-Schulz contraction bounds (`PV-PRETRAIN-003/004`) |
| [AprenderLeanCore/RLVR/BoundedReward.lean](core/AprenderLeanCore/RLVR/BoundedReward.lean) | 6 | Universal `[0, 1000]` milli-reward verifier algebra with fail-closed zeroing (`PV-RLVR-001`, `PV-WAPR-005`, `PV-RUCHY-ML-005`) |
| [AprenderLeanCore/Security/ReceiptGate.lean](core/AprenderLeanCore/Security/ReceiptGate.lean) | 6 | Air-gap telemetry, L22 prompt byte conservation, hash pin, and zero-skip receipt gates (`PV-CODE-001/002/004/005`, `PV-PUB-001/004`) |
| [AprenderLeanCore/Discrete/DiscreteCore.lean](core/AprenderLeanCore/Discrete/DiscreteCore.lean) | 8 | Mathlib-free modular congruence/power, GCD/divisibility, and triangular-number identities (`PV-MATH-001/002`) |

### `math/` (`AprenderLean.Math` — Mathlib 4.38 + selective `cslib`)

| Module | Theorems | Scope |
|---|---:|---|
| [AprenderLeanMath/RVec.lean](math/AprenderLeanMath/RVec.lean) | 7 | Finite real vectors (`RVec n`), `sum`, `dot`, `normSq` non-negativity and identities |
| [AprenderLeanMath/Tactics.lean](math/AprenderLeanMath/Tactics.lean) | 0 | Math tactic macros (`apl_clamp`, `apl_ratio`, `apl_weighted_bounds`, `apl_rvec_sum`) + kernel-checked `example` smoke tests |
| [AprenderLeanMath/Softmax.lean](math/AprenderLeanMath/Softmax.lean) | 8 | `softmax`, `logSoftmax`, partition of unity, positivity, `(0, 1]` bounds, shift & max-subtraction invariance, monotonicity |
| [AprenderLeanMath/Attention.lean](math/AprenderLeanMath/Attention.lean) | 8 | Scaled dot-product scores, `√d` positivity, attention weights, ALiBi bias bounds/symmetry/decay |
| [AprenderLeanMath/Norm.lean](math/AprenderLeanMath/Norm.lean) | 6 | `RMSNorm` & `LayerNorm` denominator positivity (`ε > 0`), centering, zero-mean, zero-epsilon `rmsDenom` scale homogeneity |
| [AprenderLeanMath/Rounding.lean](math/AprenderLeanMath/Rounding.lean) | 6 | `clampReal` bounds & idempotence, nearest-integer rounding error `≤ 1/2`, uniform affine quantization error `≤ s/2` |
| [AprenderLeanMath/Gauge.lean](math/AprenderLeanMath/Gauge.lean) | 9 | 2×2 RoPE centralizer & orthogonality, bilinear gauge invariance, unclipped & clipped FP16 AM-GM scale optimality |
| [AprenderLeanMath/Hadamard.lean](math/AprenderLeanMath/Hadamard.lean) | 7 | Inductive `±1` Walsh-Hadamard `H_k`, normalized orthonormal `U_k`, Euclidean norm preservation, `ℓ₁ / √2^k` incoherence |
| [AprenderLeanMath/Descent.lean](math/AprenderLeanMath/Descent.lean) | 9 | 1D quadratic optimal step, 2-block alternating Lyapunov descent, linearized RLVR `E_π[R] - R̄ = η Var_p(R)` |
| [AprenderLeanMath/CslibBridge.lean](math/AprenderLeanMath/CslibBridge.lean) | 1 | Selective `Cslib.Automata.DA` loop-state bridge (`DeterministicLoop`, `run_zero`) — never umbrella `import Cslib` |

## Install

### Depend on `aprender-lean` (Core only, zero Mathlib, Reservoir-ready)

```toml
[[require]]
name = "aprender-lean"
git = "https://github.com/paiml/aprender-lean"
rev = "main"
```

```lean
import AprenderLeanCore
```

### Depend on `math/` (includes `core/`, Mathlib 4.38, and selective `cslib`)

```toml
[[require]]
name = "aprender-lean-math"
git = "https://github.com/paiml/aprender-lean"
rev = "main"
subDir = "math"
```

```lean
import AprenderLeanMath
```

## 4-Layer Sovereign Verification & 100% Coverage

[scripts/verify.sh](scripts/verify.sh) enforces every invariant fail-closed with zero silent fallbacks:

| Gate | Requirement | Enforced By |
|---|---|---|
| 1. Build & Escape Scan | Zero warnings in `AprenderLean*`, zero `sorry` / `admit` / `sorryAx`, anti-vacuity | `lake build` + `check_lean_sources` |
| 2. 100% Coverage & Axiom Pin | 100% of theorems (162/162) audited in [core/Axioms.lean](core/Axioms.lean) & [math/Axioms.lean](math/Axioms.lean) against `[propext, Classical.choice, Quot.sound]`; 100% of tactic macros (7/7) elaborated via `example`; 100% of public `def`s covered by theorems | `check_coverage` + `lake env lean Axioms.lean` |
| 3. Independent Kernel Replay | Full export and independent typechecker replay | `leanexport` + `leanchecker --silent --from-export` |
| 4. Provable Docs | Mechanical README & hero SVG falsification (counts, toolchain, links) | [scripts/verify_readme.sh](scripts/verify_readme.sh) |

## Usage

```bash
make self-test      # Run planted-mutant self-tests for verify.sh and verify_readme.sh
make verify-core    # Verify AprenderLeanCore (zero-Mathlib, <2s)
make verify-math    # Verify AprenderLeanMath (Mathlib + selective cslib)
make verify         # Full 4-layer verification + 100% coverage + provable README
make verify-readme  # Mechanically falsify every claim in README.md and docs/hero.svg
make lint           # bash -n, shellcheck -S error, bashrs lint
make comply         # Run project compliance checks (TDG grade A+, supply chain, gate effect)
```

See [docs/specifications/APR-LEAN-001.md](docs/specifications/APR-LEAN-001.md) for the reconciled proof library roadmap, [examples/quickstart/Quickstart.lean](examples/quickstart/Quickstart.lean) for a CI-verified downstream Lake project, [CONTRIBUTING.md](CONTRIBUTING.md) for proof contribution guidelines, and [CITATION.cff](CITATION.cff) for citation metadata.

## License

[MIT](LICENSE)
