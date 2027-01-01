module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWBinaryDegree34NamedBridge
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSymmetricSeedBoundedActual

/-!
# Symmetric ternary seed through the bounded GW binary source

The physical ternary selector produces a symmetric two-port table,
its nonzero actual scale, and a power that escapes all four literal
GW easy equations. This module attaches the degree-three/four hard
source and the paid bounded-copy binary query to those data.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open scoped Classical

/-- A named original unary row remains the same literal row when the
left palette is replaced by bounded free equality signatures. -/
noncomputable def CaiFuNamedRightProjectiveUnary.fromBoundedCopy
    (P : Presentation 2) (weight : P.K)
    (right : CaiFuNamedRightProjectiveUnary
      (P.withPalette
        (caiFuBoundedCopyPalette P.palette.right 4)) weight) :
    CaiFuNamedRightProjectiveUnary P weight where
  label := right.label
  arityEq := by
    simpa [Presentation.withPalette, caiFuBoundedCopyPalette] using
      right.arityEq
  scalar := right.scalar
  scalar_ne_zero := right.scalar_ne_zero
  table := by
    intro state
    exact right.table state

end SymPlGH.Bridge
