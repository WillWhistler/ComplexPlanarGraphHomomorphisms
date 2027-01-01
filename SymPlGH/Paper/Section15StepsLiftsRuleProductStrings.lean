module

public import SymPlGH.Paper.Section15StepsLiftsRuleProduct

/-!
# Section 15.11, Lemma 15.43 (8b), rule (L2): the lift of a juxtaposition of strings

For two strings `L`, `L'` of fine classes, the passages of `L L'` through the padded strings are those of `L` after
those of `L'`, read through the unitary `stringJuxt` (`cutStringThrough_juxtPass`); so for lifts of `L`, `L'` and
`L L'` at a place, the lift of `stringJuxt` identifies the lift of `L L'` with the product of the lifts over `𝒩`
(`rule_L2_product_string`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}

section Fixed

variable {N : ℕ} {sort : Fin (N + 1) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}

/-- **The juxtaposition of two strings is unitary.** -/
theorem stringJuxt_unitary (L L' : List FineLetter) :
    (stringJuxt d L L')ᴴ * stringJuxt d L L' = 1 ∧ stringJuxt d L L' * (stringJuxt d L L')ᴴ = 1 := by
  constructor
  · ext x y
    simp only [stringJuxt, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
      apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, (stringAppendEquiv d L L').injective.eq_iff]
    by_cases h : x = y
    · simp [h]
    · simp [h, Ne.symm h]
  · ext p p'
    simp only [stringJuxt, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
      apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero]
    rw [← (stringAppendEquiv d L L').symm.sum_comp]
    simp only [Equiv.apply_symm_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases h : p = p' <;> simp [h, eq_comm]

/-- **The passages of a juxtaposition of strings** are those of the first string after those of the second, read
through `stringJuxt`. -/
theorem cutStringThrough_juxtPass (L L' : List FineLetter) :
    JuxtPass (fun T => cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) T L)
      (fun T => cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) T L')
      (fun T => cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) T (L ++ L'))
      (stringJuxt d L L') := by
  refine ⟨(stringJuxt_unitary L L').1, (stringJuxt_unitary L L').2, fun T => ?_⟩
  have hQ := returning_proj_of_finePasses FP T
  have hc := paddedFinePass_onRange (FP := FP) T
  refine passageBlock_ext_obj fun x y => ?_
  rw [passageBlock_conj_obj, cutStringThrough_block, cutBlock_append _ hc hQ L L' x y, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, passageBlock_successiveCablePassage, cutStringThrough_block, stringJuxt,
    Matrix.conjTranspose_apply, Matrix.of_apply, apply_ite star, star_one, star_zero]
  simp only [ite_mul, one_mul, zero_mul, ite_smul, one_smul, zero_smul, mul_ite, mul_one, mul_zero, Prod.ext_iff,
    ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]

end Fixed

/-- **Rule (L2), the lift of a juxtaposition of strings** (Lemma 15.43): at a place of the distinguished classes,
for lifts of `L`, `L'` and `L L'`, the lift of `stringJuxt` identifies the lift of `L L'` with the product of the
lifts over `𝒩`. -/
theorem rule_L2_product_string {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
    (hpc : IsPlace M sort pc)
    {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
    (L L' : List FineLetter) (Y₁ : LiftedString (FP := FP) L) (Y₂ : LiftedString (FP := FP) L')
    (Yw : LiftedString (FP := FP) (L ++ L')) : ∃ U, IsProductLift Y₁ Y₂ Yw (stringJuxt d L L') U := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := by
    obtain ⟨lnum, -⟩ := hpc
    exact ⟨N - 1, by have := lnum.isLt; omega⟩
  have hj := cutStringThrough_juxtPass (FP := FP) L L'
  refine ⟨prodLift (stringJuxt d L L') Y₁ Y₂ Yw, prodLift_iso hpc hj, prodLift_range hpc hj,
    fun η => prodLift_left hpc hj η, fun η => prodLift_right hpc hj η, fun T => ?_, prodLift_phi_pad hpc hj,
    prodLift_psi_pad hpc hj⟩
  rw [prodPass_eq]
  exact prodLift_passage hpc hj T

end SymPlGH.Paper.Section15Steps
