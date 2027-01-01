module

public import SymPlGH.Problem.Ordinary.OrdinaryBoundaryPowerLabels
public import SymPlGH.Problem.Ordinary.OrdinaryRectangularValue
public import SymPlGH.Problem.Ordered.OrderedGraphPrimitives

@[expose] public section

attribute [local simp] Function.swap

/-!
# The actual equality wire and cup of a symmetric Hadamard palette

The two-port path uses one source edge and its complementary
bundle. The hidden colour is summed once. Bending its rectangular
cut gives the matrix-host cup in the original field.
-/

noncomputable section

namespace SymPlGH

open SymPlGH.GHStatement (finiteOrderPhase_conjugate_eq_power)
open scoped Matrix Classical

variable {C K : Type} [Fintype C] [Field K]

/-- The edge with a fixed number of ordinary copies, using its two
existing endpoints as ports. -/
theorem ordinaryBoundaryEdgePower_actual (M : Matrix C C K) (copies : ℕ) :
    (fun p : Fin 2 → C => M (p 0) (p 1) ^ copies) ∈ orderedBoundaryGraphValues {M} 2 := by
  have actual := orderedBoundaryGraphValues_replicate {M} boundaryEdgeGraph boundaryEdgeOrderedDrawing
    (fun _ => M) (fun _ => rfl) (fun _ => copies)
  have read := funext (boundaryGraphValue_boundaryEdge (Matrix.of (fun i j => M i j ^ copies)))
  exact read ▸ actual

private def wirePower (M : Matrix C C K) (copies : ℕ) :
    Matrix (Fin 1 → C) (Fin 1 → C) K :=
  ordinaryRectangularTable (a := 1) (b := 1) (fun p => M (p 0) (p 1) ^ copies)

end SymPlGH
