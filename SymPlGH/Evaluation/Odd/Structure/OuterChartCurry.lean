module

public import SymPlGH.Evaluation.Odd.Structure.FineLeftAct
public import SymPlGH.Evaluation.Odd.Structure.OuterChartUnit
public import SymPlGH.Evaluation.Odd.Fine.ShoreHostCurry

@[expose] public section

attribute [local simp] Function.swap

/-!
# The chart `G_L` on the unit slice of `A_R` (Lemma 15.16)

Lemma 15.16 (`G_L(e_λ ⊗ e_y) := a^(1/2) P_λ Q_y`; `act(d ⊗ y) = j_L(d) y`; `A` sits in `E_p` as the left action
of the opened fine algebra).

On the unit slice `D_L ⊗ η` of the host, the chart `G_L` is the curry of the class action:
`G_L(e_λ ⊗ η) = a^(1/2) P_λ = a^(1/2) (act ⊗ 1)(e_λ ⊗ cup)`, with `cup = Σ_i e_i ⊗ e_i` the identity of
`V` and `a^(1/2) = q^(-1/2) h_R^(-1/2) q` (`outerChartL_unitSlice`). This is the chart hypothesis of
`hostMap_curry` at the support pair, which `hostMap_curry_chart` discharges.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Fine SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {I : Type} [Fintype I] [DecidableEq I] {H : Matrix I I ℂ} {S : Finset I}
  (C : MaskedHadamardClassNumbering H S)

/-- The curry of the class action against the identity of `V`, entrywise. -/
theorem classAct_curry_apply (c : I → S) (i j : I) (l : S) :
    ((classAct c ⊗ₖ (1 : Matrix I I ℂ)) * CodeFamily.Carrier.assocMat S I I *
        ((1 : Matrix S S ℂ) ⊗ₖ (coordinateCopy (C := I) * (Carrier.onesRow I)ᴴ))) (i, j) (l, ()) =
      if c i = l ∧ i = j then 1 else 0 := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [CodeFamily.Carrier.assocMat_mul_apply, kroneckerMap_apply, copy_mul_onesRowAdj,
    classAct_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single l, Finset.sum_eq_single i, Finset.sum_eq_single j]
  · by_cases h1 : c i = l <;> by_cases h2 : i = j <;> simp [h1, h2]
  · intro b _ hb
    have : j ≠ b := fun h => hb h.symm
    simp [this]
  · simp
  · intro a _ ha
    rw [Finset.sum_eq_zero]
    intro b _
    have : a ≠ i := ha
    simp [this]
  · simp
  · intro l' _ hl
    rw [Finset.sum_eq_zero]
    intro a _
    rw [Finset.sum_eq_zero]
    intro b _
    simp [hl]
  · simp

/-- **The chart `G_L` on the unit slice is `a^(1/2)` times the curry of the class action**:
`G_L (1 ⊗ η) = a^(1/2) (act ⊗ 1) a (1 ⊗ cup)`. -/
theorem outerChartL_unitSlice (had : H.IsHadamard) :
    outerChartL H (fineIncidence C) * ((1 : Matrix S S ℂ) ⊗ₖ onesCol I) =
      chartUnitScale I S • ((classAct (fun i => (C.row i).2) ⊗ₖ (1 : Matrix I I ℂ)) *
        CodeFamily.Carrier.assocMat S I I *
        ((1 : Matrix S S ℂ) ⊗ₖ (coordinateCopy (C := I) * (Carrier.onesRow I)ᴴ))) := by
  ext ⟨i, j⟩ ⟨l, u⟩
  cases u
  rw [Matrix.smul_apply, classAct_curry_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [outerChartL, onesCol, of_apply, kroneckerMap_apply, Matrix.one_apply, fineIncidence,
    submatrix_apply, hadamardClassIncidence, Equiv.refl_apply]
  rw [Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (by simp)]
  simp only [ite_true, mul_one]
  have hH := congrFun (congrFun had.mul_conjTranspose i) j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at hH
  simp only [conjTranspose_apply] at hH
  have e : ∑ y : I, hadamardClassScale I * ((if (C.row i).2 = l then
      hadamardClassScale (Fin (Fintype.card I / S.card)) else 0) * H i y * star (H j y)) =
      hadamardClassScale I * (if (C.row i).2 = l then
        hadamardClassScale (Fin (Fintype.card I / S.card)) else 0) * ∑ y : I, H i y * star (H j y) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [e, hH]
  by_cases h1 : (C.row i).2 = l <;> by_cases h2 : i = j <;> simp [h1, h2, chartUnitScale, mul_comm,
    mul_left_comm]

section Host

variable [Nonempty S]

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  (P : F.Carrier I) (Q : F.Carrier I)
  {capM : Matrix Unit (I × I) ℂ} {cupM : Matrix (I × I) Unit ℂ}
  (hcap : CodeFamily.Carrier.Hom (Q.tensor P) (CodeFamily.Carrier.unitC F) capM)
  (hcup : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC F) (P.tensor Q) cupM)
  (pP : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass P sort R.ι) (V * Vᴴ))
  (pQ : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass Q sort R.ι) (V * Vᴴ))
  (pU : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (CodeFamily.Carrier.unitC F) sort R.ι) (V * Vᴴ))
  (pPQ : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass (P.tensor Q) sort R.ι) (V * Vᴴ))
  (pQP : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass (Q.tensor P) sort R.ι) (V * Vᴴ))


variable
  (pUP : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass ((CodeFamily.Carrier.unitC F).tensor P) sort R.ι) (V * Vᴴ))
  (pPU : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (P.tensor (CodeFamily.Carrier.unitC F)) sort R.ι) (V * Vᴴ))
  (pUQ : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass ((CodeFamily.Carrier.unitC F).tensor Q) sort R.ι) (V * Vᴴ))
  (pQU : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (Q.tensor (CodeFamily.Carrier.unitC F)) sort R.ι) (V * Vᴴ))
  (pPQ_P : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass ((P.tensor Q).tensor P) sort R.ι) (V * Vᴴ))
  (pP_QP : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (P.tensor (Q.tensor P)) sort R.ι) (V * Vᴴ))
  (pQP_Q : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass ((Q.tensor P).tensor Q) sort R.ι) (V * Vᴴ))
  (pQ_PQ : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (Q.tensor (P.tensor Q)) sort R.ι) (V * Vᴴ))
  (snakeL : CodeFamily.Carrier.rightUnitorMat I * ((1 : Matrix I I ℂ) ⊗ₖ capM) *
      (CodeFamily.Carrier.assocMat I I I)ᴴ * (cupM ⊗ₖ (1 : Matrix I I ℂ)) *
      (CodeFamily.Carrier.leftUnitorMat I)ᴴ = 1)
  (snakeR : CodeFamily.Carrier.leftUnitorMat I * (capM ⊗ₖ (1 : Matrix I I ℂ)) *
      CodeFamily.Carrier.assocMat I I I * ((1 : Matrix I I ℂ) ⊗ₖ cupM) *
      (CodeFamily.Carrier.rightUnitorMat I)ᴴ = 1)
  (hcapG : capM * capMᴴ = (Fintype.card I : ℂ) • 1)
  (hcupG : cupMᴴ * cupM = (Fintype.card I : ℂ) • 1)

  (z : cornerAlg hV) (hz : ∀ a, z * a = a * z) (hidem : z * z = z) (hstar : star z = z)

variable (Dc : F.Carrier S) (Ac : F.Carrier I)
  (hact : CodeFamily.Carrier.Hom (Dc.tensor P) P (classAct fun i => (C.row i).2))
  (huA : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC F) Ac (onesCol I))
  (hGc : CodeFamily.Carrier.Hom (Dc.tensor Ac) (P.tensor Q) (outerChartL H (fineIncidence C)))
  (pD : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass Dc sort R.ι) (V * Vᴴ))
  (pA : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass Ac sort R.ι) (V * Vᴴ))
  (pDA : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass (Dc.tensor Ac) sort R.ι) (V * Vᴴ))
  (pDU : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (Dc.tensor (CodeFamily.Carrier.unitC F)) sort R.ι) (V * Vᴴ))
  (pDP : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass (Dc.tensor P) sort R.ι) (V * Vᴴ))
  (pD_PQ : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (Dc.tensor (P.tensor Q)) sort R.ι) (V * Vᴴ))
  (pDP_Q : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass ((Dc.tensor P).tensor Q) sort R.ι) (V * Vᴴ))


end Host

end SymPlGH.Evaluation.Odd
