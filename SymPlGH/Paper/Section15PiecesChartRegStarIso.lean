module

public import SymPlGH.Paper.Section15PiecesChartStandard
public import SymPlGH.Paper.Section15Lemma1572WholeListPrinted

/-!
# The adjoint of the numbering algebra preserves the norm

For every resolution of a frame the coordinate inner product is the trace
pairing on left multiplications. Cyclicity of this trace gives the
conjugate isometry of the algebra adjoint.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Evaluation.Odd.Record
open scoped Matrix

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ}
    {Cs : F.Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-- Left multiplication identifies the coordinate inner product with the trace pairing. -/
theorem chart_frob_reg_inner (a b : Fin k → ℂ) :
    star a ⬝ᵥ b = ((leftMulR (frobRegAlg R) a)ᴴ * leftMulR (frobRegAlg R) b).trace := by
  rw [frobRegAlg_leftMulR_adj, ← leftMulR_regAlgProd _ (frobRegAlg_assoc R), chart_trace_leftMul,
    regAlgProd_eq_leftMulR, ← frobRegAlg_leftMulR_adj]
  change _ = star (frobRegAlg R).unit ⬝ᵥ ((leftMulR (frobRegAlg R) a)ᴴ *ᵥ b)
  rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec,
    StepsBimoduleMaps.leftMulR_mulVec_unit _ (frobRegAlg_mul_unit R)]

/-- The algebra adjoint on the numbering coordinates is a conjugate isometry. -/
theorem chart_frob_reg_star_iso (a b : Fin k → ℂ) :
    star (regAlgStar (frobRegAlg R) a) ⬝ᵥ regAlgStar (frobRegAlg R) b = star b ⬝ᵥ a := by
  rw [chart_frob_reg_inner R, chart_frob_reg_inner R b a,
    ← frobRegAlg_leftMulR_adj, ← frobRegAlg_leftMulR_adj, Matrix.conjTranspose_conjTranspose,
    Matrix.trace_mul_comm]

end SymPlGH.Paper.Section15Steps
