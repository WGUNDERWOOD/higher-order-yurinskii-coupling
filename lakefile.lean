import Lake
open Lake DSL

require "leanprover-community" / "mathlib4" @ git "v4.29.1"

package HigherOrderYurinskii

@[default_target]
lean_lib HigherOrderYurinskii
