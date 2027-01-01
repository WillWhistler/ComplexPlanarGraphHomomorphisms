module

public import SymPlGH.Paper.Section15PiecesChartGramColumns

/-!
# Gram entries of the balanced chart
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
variable {U H Y : Type} [Fintype U] [DecidableEq U] [Fintype Y] [DecidableEq Y]
  [Fintype H] [DecidableEq H]

variable (A : RegAlgebra U ℂ) (hA : A.Assoc)
  (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a,b) = if i = a then 1 else 0)
  (htr : ∀ z : U → ℂ, (leftMulR A z).trace = ∑ i, star (A.unit i) * z i)
  (P : RefPassage U Y ℂ) (hu : P.cinv = P.cᴴ) (hp : P.PassUnit A)
  (hr : ∀ z, ∃ w, (Record.passRightAct A P w)ᴴ = Record.passRightAct A P z)
  (B : Matrix Y (H × Y) ℂ) (G : Matrix (U × Y) (U × Y) ℂ)
  (hG : RightLin A P P G) (hid : G * G = G) (hadj : Gᴴ = G)
  (hc : ∀ a, G * liftChart A P (placeSlice B) a = liftChart A P (placeSlice B) a * G)

include hr in
private theorem chart_right_adjoint {T : Matrix (U × Y) (U × Y) ℂ} (hT : RightLin A P P T) :
    RightLin A P P Tᴴ := by
  intro z
  obtain ⟨w, hw⟩ := hr z
  have h := congrArg Matrix.conjTranspose (hT w)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hw] at h
  exact h.symm

include hA hmu htr hu hp hr hG hid hadj hc in
/-- Gram entry of the chart of a piece. The unit columns of a right-linear
operator compute the full trace and remove the balancing passages. -/
theorem chart_gram_basis (a b : U × H) :
    ((balancedChart A P (placeSlice B) G (Pi.single a 1))ᴴ *
      balancedChart A P (placeSlice B) G (Pi.single b 1)).trace =
      chartClosedGram B G a b := by
  let X := liftChart A P (placeSlice B)
  have e (x : U × H → ℂ) : balancedChart A P (placeSlice B) G x = G * X x := by
    change G * liftChart A P (placeSlice B) x * G = _
    rw [Matrix.mul_assoc, ← hc, ← Matrix.mul_assoc, hid]
  have hx (x : U × H → ℂ) : RightLin A P P (X x) :=
    balancedCore_rightLinear A hA hmu P _
  have hg := ((chart_right_adjoint A P hr (hx (Pi.single a 1))).mul hG).mul (hx (Pi.single b 1))
  rw [e, e, Matrix.conjTranspose_mul, hadj, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ G G, hid, chart_trace_of_rightLin A hA hmu htr P hu hp _ hg,
    chartClosedGram_apply]
  have hcol (v : U × H) : X (Pi.single v 1) * unitCols A = chartActionColumn B v :=
    chartLift_mul_unitCols A hmu P hp B v
  rw [← hcol a, ← hcol b, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]
end SymPlGH.Paper.Section15Steps

