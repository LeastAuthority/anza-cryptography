import Lake

open Lake DSL

require aeneas from git
  "https://github.com/AeneasVerif/aeneas.git" @
    "3b85a8f304e41c219c058752f14c1d6c88349e4f" /
    "backends/lean"

package «secp256r1-formal-verification» where
  preferReleaseBuild := true

@[default_target]
lean_lib Secp256r1
