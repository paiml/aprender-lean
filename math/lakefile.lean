import Lake
open Lake DSL

package «aprender-lean-math» where
  allowNonModules := true
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩
  ]

require «aprender-lean-core» from "../core"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "b1ee8bcf24e20512d62217107815a6c0c632dcd4"

require cslib from git
  "https://github.com/leanprover/cslib.git" @ "2fd7d7788ee10402f3598be5e1a4254e8b5dbee2"

@[default_target]
lean_lib «AprenderLeanMath» where
  roots := #[`AprenderLeanMath]
  globs := #[.one `AprenderLeanMath, .submodules `AprenderLean.Math]
