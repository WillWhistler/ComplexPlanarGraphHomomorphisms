module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTernaryActualSubstitution
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualScatteredZeroCaps

/-!
# Named Cai–Fu right rows reach a costed ternary terminal

A literal right palette row is an actual planar corolla. This module
feeds its exact ordered table to the physical high-arity descent and
returns an actual non-product ternary table together with the exact
costed substitution query for that terminal row.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- The exact ordered table of a named right row is an actual
all-negative planar boundary table. -/
theorem caiFuNamedRightSource_actualBoundaryValues
    (P : Presentation 2)
    (arity : ℕ)
    (index : Fin P.palette.right.length)
    (harity : (P.palette.right.get index).arity = arity) :
    (fun bits : Fin arity → Fin 2 =>
      (P.palette.right.get index).table
        (bits ∘ Fin.cast harity)) ∈
      actualBoundaryValues P.palette arity
        (fun _ => false) := by
  let source := caiFuActualRightSourceBoundary
    P.palette index arity harity
  have htable : source.sourceValue =
      (fun bits : Fin arity → Fin 2 =>
        (P.palette.right.get index).table
          (bits ∘ Fin.cast harity)) :=
    caiFuActualRightSourceBoundary_value
      P.palette index arity harity
  rw [← htable]
  exact source.sourceValue_mem

end SymPlGH.Bridge
