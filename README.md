# aprender-lean

Reusable, kernel-checked Lean 4 (`v4.38.0-rc2`) library for ML, numerical, and
systems verification across the sovereign AI stack.

## Architecture

Two independent Lake sub-packages in one repository:

- **`core/` (`AprenderLean.Core`)**: Zero external dependencies (pure Lean 4).
  Builds in <2s for systems repositories without downloading Mathlib.
  - `Shape`: tensor shapes, `numElements`, `ceilDiv` tiling, head-dim / GQA divisibility, broadcast rules
  - `Quantize`: `Q4_0`, `Q4_K`, `Q6_K`, `FP8` block/super-block layouts, padded capacity, byte sizes, integer clamp bounds
  - `Indexing`: 2D/3D flat-index bijections, injectivity, slice bounds
  - `Tactics`: zero-Mathlib tactic macros (`apl_ceil_div`, `apl_index_omega`, `apl_bounds`)
- **`math/` (`AprenderLean.Math`)**: Requires `core/` + pinned Mathlib 4.38 + selective `leanprover/cslib`.
  - `RVec`: finite real vectors, reductions (`sum`, `dot`, `normSq`), and Math tactic macros (`apl_clamp`, `apl_ratio`, `apl_weighted_bounds`, `apl_rvec_sum`)
  - `Softmax`: `softmax`, `logSoftmax`, partition of unity, positivity, `(0, 1]` bounds, shift & max-subtraction invariance, monotonicity
  - `Attention`: scaled dot-product scores, `1/√d` positivity, ALiBi bias bounds/symmetry/decay
  - `Norm`: `RMSNorm` & `LayerNorm` denominator positivity (`ε > 0`), centering, scale homogeneity
  - `Rounding`: real clamping, nearest-integer rounding error `≤ 1/2`, uniform affine quantization error `≤ s/2`
  - `CslibBridge`: selective `Cslib.*` automata & FLTS adapters (never umbrella `import Cslib`)

## Verification

```bash
bash scripts/verify.sh --self-test
bash scripts/verify.sh
```

Every theorem is checked with zero warnings, zero `sorry`, pinned standard
axioms (`propext`, `Classical.choice`, `Quot.sound`), and independent kernel
replay (`leanexport` + `leanchecker --silent --from-export`).
