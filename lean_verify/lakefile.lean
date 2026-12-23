import Lake
open Lake DSL

package nfat where
  -- Pure Lean 4 core (zero external dependencies, no Mathlib required)

@[default_target]
lean_lib NFAT

lean_exe nfat_check where
  root := `Main