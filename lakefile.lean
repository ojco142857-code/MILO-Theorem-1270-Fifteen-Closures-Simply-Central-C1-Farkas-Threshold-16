import Lake
open Lake DSL

package «Teorema1270Cierres15SC» where
  moreServerArgs := #["-DautoImplicit=false"]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib «Teorema1270Cierres15SC» where
  roots := #[`Teorema1270Cierres15SC, `Teorema1270Cierres15SCVerificado]
