module

public import SymPlGH.Evaluation.Frames.CarrierStates
public import SymPlGH.Evaluation.Odd.Structure.OuterHostDual
public import SymPlGH.Evaluation.Odd.Structure.OuterCarrierMates
public import SymPlGH.Evaluation.Odd.Structure.OuterSeed

@[expose] public section

attribute [local simp] Function.swap

/-!
# The conjugate of the source vector is passed literally by the right carrier of grade `N − 1`
# (Theorem 15.11 and Lemma 15.16)

See Section 44.

The seed `U w₀` of the left carrier of grade one is passed literally by both outer codes
(`leftCarrier_transparent_of_cyclic`). The left carrier of grade `N − 1` is its mate: its blocks are the
transposes of the Hermitian blocks of grade one (`outerCarriers_mate`), so it passes `conj (U w₀)` literally.
The conjugate source `conj H : V_(R,N−1) → V_(L,N−1)` is natural with the scalar inverse `Hᵀ / q`, so the right
carrier of grade `N − 1` passes `conj w₀` literally (`Carrier.literal_of_hom`); this is the flat field of the
fine palette up to a scalar (`exists_fineFamilyRL_of_cyclic`).

* `OddSupportPair.conjSource_literal_of_cyclic`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Fine SymPlGH.TwoSorted
open scoped Kronecker Classical

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ}

/-- **The conjugate of the source vector is passed literally** by both outer codes on the right carrier of
grade `N − 1` (Theorem 15.11 and Lemma 15.16). -/
theorem OddSupportPair.conjSource_literal_of_cyclic
    (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))
    (charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) =
      star (D.presentation.field.complexEmbedding a))
    (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale n)
    (w₀ : Fin q → ℂ) (hS₀ : ∀ a, w₀ a ≠ 0 ↔ a ∈ pair.rightSupport)
    (hT₀ : ∀ b, (core D.presentation *ᵥ w₀) b ≠ 0 ↔ b ∈ pair.leftSupport) :
    let VR := restrictBetweenCurrentCharts charts.right.classInclusion charts.right.classInclusion
      charts.right.neutralPassage
    let VL := restrictBetweenCurrentCharts charts.left.classInclusion charts.left.classInclusion
      charts.left.neutralPassage
    let P_R := charts.right.chargedPassage
    let Q_L := charts.left.chargedPassage
    let Q_R := transportCodePassage (MaskedDoubleHadamardForm.normalizedSource (core D.presentation)ᵀ) Q_L
    ∀ (hL : SelfPassageLaws VL) (hR : SelfPassageLaws VR) (Rv : (outerCodeFamily VL VR hL hR).Carrier (Fin q)),
      Rv.pass true = carrierPowerPassage P_R (period - 1) →
      Rv.pass false = carrierPowerPassage Q_R ((period - 1) * (period - 1)) →
      Carrier.Literal Rv (Matrix.of fun a (_ : Unit) => star (w₀ a)) := by
  intro VR VL P_R Q_L Q_R hL hR Rv rvt rvf
  obtain ⟨a₀, _⟩ := pair.right.rightSupport_nonempty
  have positive : 0 < q := a₀.pos
  have hadamard := core_isHadamard_of_cyclic C positive
  obtain ⟨hL', hR', DL, AR, L1, Lv, R1, Rv', -, -, -, -, -, -, l1t, l1f, lvt, lvf, -, -, -, -, -, -,
    -, -, rvt', rvf', -, hWv, -, -, -⟩ := pair.outerConjCharts_of_cyclic C finite charts conj keep roots
  obtain ⟨hLm, hRm, V, Vd, W, Wd, -, -, -, -, w1, w2, e1, e2, -, -, mW, -⟩ :=
    pair.outerCarriers_mate C finite charts conj keep roots
  -- the carriers are determined by their passages
  have eRv : Rv' = Rv := Carrier.ext_pass (funext fun s => by
    cases s
    · exact rvf'.trans rvf.symm
    · exact rvt'.trans rvt.symm)
  subst eRv
  have hS : ∀ a, a ∉ pair.rightSupport → w₀ a = 0 := fun a ha => by
    by_contra h
    exact ha ((hS₀ a).1 h)
  have hT : ∀ b, b ∉ pair.leftSupport →
      (MaskedDoubleHadamardForm.normalizedSource (core D.presentation) *ᵥ w₀) b = 0 := fun b hb => by
    have z : (core D.presentation *ᵥ w₀) b = 0 := by
      by_contra h
      exact hb ((hT₀ b).1 h)
    rw [MaskedDoubleHadamardForm.normalizedSource, Matrix.smul_mulVec, Pi.smul_apply, z, smul_zero]
  set U := MaskedDoubleHadamardForm.normalizedSource (core D.presentation) with hU
  set u : Matrix (Fin q) Unit ℂ := Matrix.of fun b _ => (U *ᵥ w₀) b with hu
  have litL1 := pair.leftCarrier_transparent_of_cyclic C finite charts w₀ hS hT hL' hR' L1 l1t l1f
  have eW : W = L1 := Carrier.ext_pass (funext fun s => by
    cases s
    · rw [w2, l1f, Nat.mul_one]
    · exact w1.trans l1t.symm)
  have eWd : Wd = Lv := Carrier.ext_pass (funext fun s => by
    cases s
    · exact e2.trans lvf.symm
    · exact e1.trans lvt.symm)
  subst eW eWd
  -- the mate carrier passes the conjugate of the seed literally
  have litLv : Carrier.Literal Wd (u.map star) := fun s j l => by
    rw [mW s j l, Equiv.coe_refl, submatrix_id_id]
    have herm := ((W.magic s).hermitian l j).eq
    have e := litL1 s l j
    have conjT : (passageBlock (W.pass s) l j)ᵀ * u.map star =
        (passageBlock (W.pass s) l j * u).map star := by
      ext a v
      simp only [Matrix.mul_apply, transpose_apply, map_apply, star_sum, star_mul']
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk := congrFun (congrFun herm a) k
      rw [conjTranspose_apply] at hk
      rw [← hk, star_star, mul_comm]
    rw [conjT, e, hu]
    rcases eq_or_ne j l with h | h
    · rw [if_pos h.symm, if_pos h, hU]
    · rw [if_neg (Ne.symm h), if_neg h]
      exact Matrix.map_zero _ (star_zero _)
  -- the conjugate source carries `conj w₀` to a multiple of `conj u`
  have : Nonempty (Fin q) := ⟨a₀⟩
  have scale : hadamardClassScale (Fin q) ≠ 0 := hadamardClassScale_ne_zero' (Fin q)
  have eU : U *ᵥ w₀ = hadamardClassScale (Fin q) • (core D.presentation *ᵥ w₀) := by
    rw [hU, MaskedDoubleHadamardForm.normalizedSource, Matrix.smul_mulVec]
  have hv : (core D.presentation).map star * (Matrix.of fun a (_ : Unit) => star (w₀ a)) =
      (hadamardClassScale (Fin q))⁻¹ • u.map star := by
    ext a v
    rw [hu, eU]
    simp only [Matrix.mul_apply, map_apply, of_apply, Pi.smul_apply, Matrix.mulVec, dotProduct,
      smul_eq_mul, star_mul', star_sum, Matrix.smul_apply]
    rw [hadamardClassScale_adjoint, ← mul_assoc, inv_mul_cancel₀ scale, one_mul]
  have card : (Fintype.card (Fin q) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by simp; omega)
  apply Carrier.literal_of_hom hWv (core D.presentation)ᵀ _ card
    (conj_mul_transpose_of_hadamard hadamard).2 (conj_mul_transpose_of_hadamard hadamard).1
  rw [hv]
  exact litLv.smul _

end SymPlGH.Evaluation.Odd
