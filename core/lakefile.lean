import Lake
open Lake DSL

package «aprender-lean-core» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩
  ]

@[default_target]
lean_lib «AprenderLeanCore» where
  roots := #[`AprenderLeanCore]
