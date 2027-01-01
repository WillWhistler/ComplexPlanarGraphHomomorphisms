module

public import SymPlGH.Problem.WeightedColumnSupport
public import SymPlGH.Problem.TwoSorted.TwoSortedQuotientHadamard
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Hadamard quotient on a positive weighted support

The weighted column Gram and the unweighted row Gram determine both
the positive weights and the actual column class sizes. A common
product of the two Gram identities gives scalar relations between
the two diagonal weights.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical Matrix

private theorem norm_one_of_hadamard_entry
    {I : Type*} [Fintype I] [DecidableEq I]
    {M : Matrix I I ℂ} (hadamard : M.IsHadamard) (i j : I) :
    ‖M i j‖ = 1 := by
  have h := congrArg norm (Unitary.mul_star_self_of_mem (hadamard.apply_mem i j))
  simp only [norm_mul, norm_star, norm_one] at h
  exact (mul_self_inj_of_nonneg (norm_nonneg _) zero_le_one).mp (h.trans (one_mul _).symm)

private theorem scalarIdentity_rank
    {I : Type*} [Fintype I] [DecidableEq I] {c : ℂ} (nonzero : c ≠ 0) :
    (c • (1 : Matrix I I ℂ)).rank = Fintype.card I := by
  apply Matrix.rank_of_det_ne_zero
  rw [Matrix.det_smul, Matrix.det_one, mul_one]
  exact pow_ne_zero _ nonzero

/-- A finite set carrying positive total weight is nonempty. -/
theorem nonemptySupport_of_positiveMass {I : Type*}
    (T : Finset I) (w : T → ℝ) (mass : 0 < ∑ x : T, w x) : Nonempty T := by
  by_contra empty
  let _ : IsEmpty T := not_nonempty_iff.mp empty
  simp at mass

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A positive weight support whose nonzero pairings have full mass
has uniform weights and uniform proportional-column class sizes.
One representative per class gives a square Hadamard matrix. -/
theorem weightedSupport_hadamardClass_of_saturatedPairings
    (M : Matrix I I ℂ) (hadamard : M.IsHadamard)
    (T : Finset I) (w : T → ℝ) (positive : ∀ x, 0 < w x)
    (mass : 0 < ∑ x : T, w x)
    (saturated : ∀ y z, weightedSupportPairing M T w y z ≠ 0 →
      ‖weightedSupportPairing M T w y z‖ = ∑ x : T, w x) :
    let C := ProportionalRowClass (selectedSupportColumns M T)
    let classOf := proportionalRowClassOf (selectedSupportColumns M T)
    ∃ (phase : I → ℂ) (number : C ≃ T),
      (∀ y, ‖phase y‖ = 1) ∧
      (∀ (x : T) y, M x.val y = M x.val (Quotient.out (classOf y)) * phase y) ∧
      (∀ x : T, w x = (∑ x : T, w x) / (T.card : ℝ)) ∧
      (∀ c : C, Fintype.card {y : I // classOf y = c} = Fintype.card I / T.card) ∧
      (∀ y z, classOf y ≠ classOf z → ∑ x : T, M x.val y * star (M x.val z) = 0) ∧
      Matrix.IsHadamard (fun x y : T => M x.val (Quotient.out (number.symm y))) := by
  intro C classOf
  let P := selectedSupportColumns M T
  let _ : Nonempty T := nonemptySupport_of_positiveMass T w mass
  let x₀ : T := Classical.choice inferInstance
  let _ : Nonempty I := ⟨x₀.val⟩
  let K : ℝ := ∑ x : T, w x
  have Kpos : 0 < K := mass
  have Knonzero : (K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Kpos.ne'
  have rnonzero : (Fintype.card I : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_ne_zero)
  have unit (x : T) (y : I) : ‖M x.val y‖ = 1 := norm_one_of_hadamard_entry hadamard _ _
  let V : Matrix T C ℂ := fun x c => M x.val (Quotient.out c)
  let m (c : C) := Fintype.card {y : I // classOf y = c}
  let D : Matrix T T ℂ := Matrix.diagonal fun x => (w x : ℂ)
  let E : Matrix C C ℂ := Matrix.diagonal fun c => (m c : ℂ)
  have same (y : I) : FlatRowsProportional P y (Quotient.out (classOf y)) := by
    change (proportionalRowsSetoid P).r y (Quotient.out (classOf y))
    exact Quotient.eq.mp (proportionalRowClassOf_out P (classOf y)).symm
  choose phase _ phaseData using same
  have phaseRead (x : T) (y : I) : M x.val y = V x (classOf y) * phase y :=
    (phaseData y x).trans (mul_comm _ _)
  have phaseUnit (y : I) : ‖phase y‖ = 1 := by
    have h := congrArg norm (phaseRead x₀ y)
    change ‖M x₀.val y‖ = ‖M x₀.val (Quotient.out (classOf y)) * phase y‖ at h
    rw [unit, norm_mul, unit, one_mul] at h
    exact h.symm
  have phaseCancel (y : I) : phase y * star (phase y) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', phaseUnit]
    norm_num
  have off (y z : I) (different : classOf y ≠ classOf z) :
      weightedSupportPairing M T w y z = 0 :=
    weightedSupportPairing_eq_zero_of_different M T w positive unit saturated
      (fun h => different (Quotient.sound h))
  have diagonal (y : I) : weightedSupportPairing M T w y y = (K : ℂ) := by
    unfold weightedSupportPairing
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [Complex.star_def, Complex.mul_conj', unit, Complex.ofReal_one, one_pow, mul_one]
  have gram1 : Vᴴ * D * V = (K : ℂ) • (1 : Matrix C C ℂ) := by
    ext c d
    rw [Matrix.mul_apply]
    simp only [D, Matrix.mul_diagonal, Matrix.conjTranspose_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    have row : (∑ x : T, (star (V x c) * (w x : ℂ)) * V x d) =
        weightedSupportPairing M T w (Quotient.out d) (Quotient.out c) := by
      unfold weightedSupportPairing
      apply Finset.sum_congr rfl
      intro x _
      change star (M x.val (Quotient.out c)) * (w x : ℂ) * M x.val (Quotient.out d) = _
      ring
    rw [row]
    by_cases eq : c = d
    · subst d
      rw [diagonal, ite_eq_left rfl, mul_one]
    · have readClass (a : C) : classOf (Quotient.out a) = a := proportionalRowClassOf_out P a
      rw [off _ _ (by rw [readClass, readClass]; exact Ne.symm eq), ite_eq_right eq, mul_zero]
  have gram2 : V * E * Vᴴ = (Fintype.card I : ℂ) • (1 : Matrix T T ℂ) := by
    ext x z
    rw [Matrix.mul_apply]
    simp only [E, Matrix.mul_diagonal, Matrix.conjTranspose_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    have sumSplit :
        (∑ y : I, M x.val y * star (M z.val y)) =
          ∑ c : C, ∑ y : {y : I // classOf y = c},
            M x.val y.val * star (M z.val y.val) :=
      (Fintype.sum_fiberwise classOf _).symm
    have terms (c : C) (y : {y : I // classOf y = c}) :
        M x.val y.val * star (M z.val y.val) = V x c * star (V z c) := by
      rw [phaseRead, phaseRead, y.property, star_mul]
      calc
        _ = (V x c * star (V z c)) * (phase y.val * star (phase y.val)) := by ring
        _ = _ := by rw [phaseCancel, mul_one]
    have reassembled : (∑ y : I, M x.val y * star (M z.val y)) =
        ∑ c : C, (V x c * (m c : ℂ)) * star (V z c) := by
      rw [sumSplit]
      apply Finset.sum_congr rfl
      intro c _
      simp only [terms, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, m]
      ring
    rw [← reassembled]
    have h := congrFun (congrFun hadamard.mul_conjTranspose x.val) z.val
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply] at h
    simpa only [Subtype.val_inj] using h
  have common : (K : ℂ) • (E * Vᴴ) = (Fintype.card I : ℂ) • (Vᴴ * D) := by
    calc
      _ = (Vᴴ * D * V) * (E * Vᴴ) := by rw [gram1, Matrix.smul_mul, Matrix.one_mul]
      _ = (Vᴴ * D) * (V * E * Vᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [gram2, Matrix.mul_smul, Matrix.mul_one]
  have sizes (x : T) (c : C) : K * (m c : ℝ) = (Fintype.card I : ℝ) * w x := by
    have h := congrFun (congrFun common c) x
    simp only [Matrix.smul_apply, smul_eq_mul, E, D, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.conjTranspose_apply] at h
    have nonzero : star (V x c) ≠ 0 := by
      apply star_ne_zero.mpr
      exact norm_ne_zero_iff.mp ((unit x (Quotient.out c)).trans_ne one_ne_zero)
    have coe : (K : ℂ) * (m c : ℂ) = (Fintype.card I : ℂ) * (w x : ℂ) := by
      apply mul_left_cancel₀ nonzero
      calc
        _ = (K : ℂ) * ((m c : ℂ) * star (V x c)) := by ring
        _ = _ := h.trans (by ring)
    exact_mod_cast coe
  let c₀ : C := classOf x₀.val
  have weightConstant (x : T) : w x = w x₀ := by
    apply mul_left_cancel₀ (show (Fintype.card I : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    exact (sizes x c₀).symm.trans (sizes x₀ c₀)
  have multiplicity (c : C) : m c = m c₀ := by
    exact_mod_cast mul_left_cancel₀ Kpos.ne' ((sizes x₀ c).trans (sizes x₀ c₀).symm)
  have cardC : V.rank = Fintype.card C := by
    have h := Matrix.rank_mul_le_right (Vᴴ * D) V
    rw [gram1, scalarIdentity_rank Knonzero] at h
    exact le_antisymm V.rank_le_card_width h
  have cardT : V.rank = T.card := by
    have h := (Matrix.rank_mul_le_left (V * E) Vᴴ).trans (Matrix.rank_mul_le_left V E)
    rw [gram2, scalarIdentity_rank rnonzero] at h
    rw [← Fintype.card_coe T]
    exact le_antisymm V.rank_le_card_height h
  have classes : Fintype.card C = T.card := cardC.symm.trans cardT
  have product : T.card * m c₀ = Fintype.card I := by
    have h := SymPlGH.Core.uniformQuotient_card_mul (proportionalRowsSetoid P) (m c₀) multiplicity
    rwa [classes] at h
  have Tpos : 0 < T.card := by
    simpa only [Fintype.card_coe] using (Fintype.card_pos : 0 < Fintype.card T)
  have fibre (c : C) : m c = Fintype.card I / T.card := by
    rw [multiplicity]
    exact Nat.eq_div_of_mul_eq_right Tpos.ne' product
  let number : C ≃ T := Fintype.equivOfCardEq (by rw [classes, Fintype.card_coe])
  refine ⟨phase, number, phaseUnit, phaseRead, ?_, fibre, ?_, ?_⟩
  · intro x
    have Ksum : K = (T.card : ℝ) * w x₀ := by
      simp only [K, weightConstant, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    change w x = K / (T.card : ℝ)
    rw [weightConstant x, Ksum, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Tpos.ne')]
  · intro y z different
    have h := off y z different
    unfold weightedSupportPairing at h
    simp only [weightConstant, ← Finset.mul_sum] at h
    exact (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr (positive x₀).ne')
  · have phaseOne (y : I) : phase y * star (phase y) = 1 := phaseCancel y
    have horth (x z : T) :
        (∑ y : I, M x.val y * star (M z.val y)) =
          (Fintype.card I : ℂ) * (if x = z then 1 else 0) := by
      have h := congrFun (congrFun hadamard.mul_conjTranspose x.val) z.val
      simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.one_apply, Subtype.val_inj] using h
    exact classPhase_quotientHadamard T (proportionalRowsSetoid P) (m c₀)
      multiplicity classes (by simpa only [Nat.mul_comm] using product)
      Fintype.card_pos M phase phaseOne phaseRead
      (fun x c => hadamard.apply_mem x.val (Quotient.out c)) horth

end SymPlGH.TwoSorted
