module

public import SymPlGH.Problem.Ordered.OrderedNeutralUnaryMark
public import SymPlGH.Problem.Ordinary.OrdinaryScaledPlacement

/-!
# Ordinary diagonal powers from exposed loops

Every copy of the original loop meets the same exposed vertex.
The field read keeps its factor of the original interaction scale.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open scoped Matrix Classical

variable {C K : Type} [Fintype C] [Field K]

/-- The original one-port loop can be repeated without moving its
boundary or adjoining a unary label. -/
theorem ordinaryLoopPower_actual (M : Matrix C C K) (exponent : ℕ) :
    (fun pins : Fin 1 → C => M (pins 0) (pins 0)^exponent) ∈ orderedBoundaryGraphValues {M} 1 := by
  let charge : Fin 1 → ℤ := fun _ => 0
  let loop := MixedTriangles.diagonalLoopTemplate charge 0
  let powered := Matrix.of (fun i j => M i j ^ exponent)
  have read (pins : Fin 1 → C) :
      boundaryGraphValue loop.graph (fun _ => powered) (fun _ => 1) pins = M (pins 0) (pins 0)^exponent :=
    (loop.value_eq (fun _ => powered) pins).symm.trans
      (MixedTriangles.diagonalLoopTemplate_value charge (fun _ => powered) 0 pins)
  rw [← funext read]
  exact orderedBoundaryGraphValues_replicate {M} loop.graph loop.drawing
    (fun _ => M) (fun _ => rfl) (fun _ => exponent)

variable (M : Matrix C C K) (embed : K →+* ℂ) (m : ℂ) (H : Matrix C C ℂ)

end SymPlGH
