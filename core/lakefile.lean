import Lake
open Lake DSL

package «aprender-lean-core» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩
  ]

@[default_target]
lean_lib «AprenderLean» where
  roots := #[`AprenderLeanCore, `AprenderLean.Core]
