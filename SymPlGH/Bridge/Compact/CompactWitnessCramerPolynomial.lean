module

public import SymPlGH.Bridge.Compact.CompactWitnessCramerSize
public import SymPlGH.Bridge.UniformMatrixMinorQuotientSize

@[expose] public section

attribute [local simp] Function.swap

/-!
# Uniform original-word polynomial for compact witness coefficients

The Cramer size theorem takes a selected block width `m` and a common
entry bound `B`. If both are bounded in one original input word `W`,
with `B` polynomial in `W`, its coefficient bound is polynomial in
that same original word. This avoids iterating a one-step arithmetic
bound through the compact basis search.
-/

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Complexity
open scoped Matrix

end SymPlGH.Bridge
