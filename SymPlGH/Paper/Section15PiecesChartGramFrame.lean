module

public import SymPlGH.Paper.Section15PiecesChartGramMap
public import SymPlGH.Paper.Section15PiecesChartGramBasis
public import SymPlGH.Paper.Section15PiecesChartStandard
public import SymPlGH.Paper.Section15Lemma1572WholeListPrinted

/-!
# The Gram of the chart on a resolution of the frame
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker Matrix

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Codes
variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ}
  {C : F.Coords} {k : ℕ} (R : C.FrameResolution k)
  {Y : Type} [Fintype Y] [DecidableEq Y] (V : F.Carrier Y)

/-- Adjoints again range over the right action. -/
theorem chart_right_star (z : Fin k → ℂ) :
    ∃ w, (Record.passRightAct (frobRegAlg R) (frobRefPass R V) w)ᴴ =
      Record.passRightAct (frobRegAlg R) (frobRefPass R V) z := by
  have hF : ∀ a b c d, ∑ t, star ((frobRegAlg R).mul t (a, b)) * (frobRegAlg R).mul t (c, d) =
      ∑ q, (frobRegAlg R).mul a (c, q) * star ((frobRegAlg R).mul d (q, b)) :=
    frobMatrix_entry (C.compMul R.ι) R.frobenius.frobenius
  have hR := rightMulR_conjTranspose_star (frobRegAlg R) hF (frobRegAlg_mul_unit R) z
  refine ⟨(rightMulR (frobRegAlg R) z)ᴴ *ᵥ (frobRegAlg R).unit, ?_⟩
  rw [Record.passRightAct, Record.passRightAct, ← hR, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.conjTranspose_conjTranspose, show (frobRefPass R V).cinv = (frobRefPass R V).cᴴ from rfl,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- On every resolution of the frame, the Gram of the balanced chart
is the ordinary closure over the terminal wire. -/
theorem balancedChart_gram {H : Type} [Fintype H] [DecidableEq H]
    (B : Matrix Y (H × Y) ℂ) (G : Matrix (Fin k × Y) (Fin k × Y) ℂ)
    (hG : RightLin (frobRegAlg R) (frobRefPass R V) (frobRefPass R V) G)
    (hid : G * G = G) (hadj : Gᴴ = G)
    (hc : ∀ a, G * liftChart (frobRegAlg R) (frobRefPass R V) (placeSlice B) a =
      liftChart (frobRegAlg R) (frobRefPass R V) (placeSlice B) a * G) :
    let f := balancedChart (frobRegAlg R) (frobRefPass R V) (placeSlice B) G
    (chartLinMatrix f)ᴴ * chartLinMatrix f = chartClosedGram B G := by
  dsimp only
  ext a b
  rw [chartLinMatrix_gram]
  exact chart_gram_basis (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R)
    (chart_trace_leftMul R) (frobRefPass R V) rfl (frobRefPass_unit R V)
    (chart_right_star R V) B G hG hid hadj hc a b
end SymPlGH.Paper.Section15Steps

