module

public import SymPlGH.Paper.Section15PiecesT2_1572Coords
public import SymPlGH.Evaluation.Odd.Positions.Ranks

/-!
# Dimension of a chart domain from its signed coordinates
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

universe u

open Matrix

/-- An idempotent whose signed image has orthonormal coordinates indexed by `I`
has physical range dimension `card I` times the trace of the cut. -/
theorem chartSigned_dim {F : MatFrame.{u}} {K : CutCalc F} (ω : CutSignedCoords K) {X : F.Obj}
    {D : Type} [Fintype D] [DecidableEq D] (w : F.L X ≃ D) (P : Matrix D D ℂ)
    (hi : P * P = P) (hQ : P.submatrix w w ∈ K.maps X X)
    {I : Type} [Fintype I] [DecidableEq I] (J : Matrix (ω.S X) I ℂ)
    (hj : J * Jᴴ = ω.ω X X (P.submatrix w w)) (hiso : Jᴴ * J = 1) :
    (Module.finrank ℂ (LinearMap.range (Matrix.toLin' P)) : ℂ) = (Fintype.card I : ℂ) * K.cutTrace := by
  have hw : (P.submatrix w w).trace = P.trace := Equiv.sum_comp w (fun i => P i i)
  rw [SymPlGH.Evaluation.Odd.Positions.finrank_range_eq_trace hi, ← hw, ω.trace _ hQ,
    ← hj, Matrix.trace_mul_comm J Jᴴ, hiso, Matrix.trace_one, mul_comm]

end SymPlGH.Paper.Section15Steps
