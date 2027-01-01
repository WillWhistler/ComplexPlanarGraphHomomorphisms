module

public import SymPlGH.Evaluation.Odd.Structure.OuterConjCharts
public import SymPlGH.Evaluation.Frames.CarrierCable
public import SymPlGH.Problem.Masked.MaskedChargedFineCrossing
public import SymPlGH.Problem.Masked.MaskedFineEndInclusion

@[expose] public section

attribute [local simp] Function.swap

/-!
# The fine self-passage `R_L` read through the outer carriers (Lemma 15.16)

Put `c := (D_w ⊗ I) S (I ⊗ D_w^*) : D_L ⊗ Y → Y ⊗ D_L`; `j_L(e_λ)` is `|α_λ⟩⟨α_λ|` with
`α_λ(s) := a^(-1/2) conj A_(J_0)(λ, s)`, a composite of the left neutral action of `h_R^(1/2) J_L e_λ` on the left
carrier, the source and its conjugate, and the mask; and `R_L := (j_L^* ⊗ I) ĉ (I ⊗ j_L)` (Lemma 15.16).

The reference class `J_0` of the column numbering is the mask `S`; its columns give the isometry
`referenceColumns : ℂ^S → ℂ^I`. In these coordinates:

* the transport of the four-cycle `S` (`fourCycleS`) by the diagonal of a state `w` on `I`, compressed to
  the reference class, is the charged fine crossing of the library with the state `w` read on the
  reference class (`chargedFineCrossing_eq_reference`); the entries agree by the transit formula of the
  flat form (`fourCycleS_reference_apply`);
* the composite `(Hᵀ ⊗ Hᴴ) G'_L (I ⊗ v)`, with `G'_L` the conjugate left chart and `v` a state of `A_R`
  equal to one on the mask, compressed to the reference class on both legs, is a positive multiple of the
  reference end inclusion `j_L` of the library (`referenceColumns_kron_chart`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Positions SymPlGH.TwoSorted SymPlGH.TwoSorted.MaskedDoubleHadamardForm
open scoped Kronecker ComplexConjugate

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S : Finset (Fin q)}
  (C : MaskedHadamardClassNumbering H S) (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard)
  [Nonempty S]

/-- **The columns of the reference class**, `e_s ↦ e_(C.column⁻¹ (J_0, s))`. -/
def referenceColumns : Matrix (Fin q) S ℂ :=
  Matrix.of fun i s => if i = C.column.symm (C.referenceClass, s) then 1 else 0

/-- Entries of a matrix compressed by the reference columns are its entries at the reference class. -/
theorem referenceColumns_compress_apply (M : Matrix (Fin q) (Fin q) ℂ) (x b : S) :
    ((referenceColumns C)ᴴ * M * referenceColumns C) x b =
      M (C.column.symm (C.referenceClass, x)) (C.column.symm (C.referenceClass, b)) := by
  simp only [Matrix.mul_apply, conjTranspose_apply, referenceColumns, of_apply, apply_ite star,
    star_one, star_zero, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- Entries of a matrix compressed on two factors by the reference columns are its entries at the
    reference class. -/
theorem referenceColumns_kron_apply {V : Type} (M : Matrix ((Fin q) × (Fin q)) V ℂ) (x₁ x₂ : S) (v : V) :
    ((referenceColumns C ⊗ₖ referenceColumns C)ᴴ * M) (x₁, x₂) v =
      M (C.column.symm (C.referenceClass, x₁), C.column.symm (C.referenceClass, x₂)) v := by
  simp only [Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply, referenceColumns, of_apply,
    Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, apply_ite star, star_one, star_zero,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The four-cycle on the reference class is the source crossing of the reference block.** -/
theorem fourCycleS_reference_apply (x κ t b : S) :
    fourCycleS C F hadamard (C.column.symm (C.referenceClass, x), κ)
        (t, C.column.symm (C.referenceClass, b)) =
      checkerboardSourceCrossing (F.columnFactor C.referenceClass)ᵀ (x, κ) (t, b) := by
  have scale := (sFlat C F hadamard).scale
  have hc : ((sFlat C F hadamard).c : ℂ) ^ 2 * (Fintype.card (Fin (Fintype.card (Fin q) / S.card)) : ℂ) =
      (Fintype.card S : ℂ)⁻¹ := by
    have hS : (Fintype.card S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    refine eq_inv_of_mul_eq_one_left ?_
    rw [mul_assoc]
    exact scale
  simp only [fourCycleS, map_apply, transitS_apply, Equiv.apply_symm_apply, FlatForm.transit_apply,
    ite_true]
  simp only [checkerboardSourceCrossing, of_apply, checkerboardEncoderPhase_apply, transpose_apply]
  have hA : (sFlat C F hadamard).A = F.columnFactor := rfl
  rw [hA, star_mul', hc]
  simp only [star_mul', star_inv₀, star_natCast, Complex.star_def, Complex.conj_conj]
  ring

/-- **The charged fine crossing is the transported four-cycle on the reference class.** -/
theorem chargedFineCrossing_eq_reference (w : (Fin q) → ℂ) :
    F.chargedFineCrossing (fun s => w (C.column.symm (C.referenceClass, s))) =
      transportCodePassage (referenceColumns C)ᴴ
        (transportCodePassage (diagonal w) (fourCycleS C F hadamard)) := by
  ext ⟨x, κ⟩ ⟨t, b⟩
  change passageBlock (F.chargedFineCrossing _) κ t x b =
    passageBlock (transportCodePassage (referenceColumns C)ᴴ _) κ t x b
  rw [chargedFineCrossing, transportCodePassage_block, transportCodePassage_block,
    transportCodePassage_block, conjTranspose_conjTranspose]
  have e := referenceColumns_compress_apply C
    (diagonal w * passageBlock (fourCycleS C F hadamard) κ t * (diagonal w)ᴴ) x b
  simp only [Matrix.mul_assoc] at e ⊢
  rw [e]
  simp only [diagonal_conjTranspose, mul_diagonal, diagonal_mul, passageBlock,
    fourCycleS_reference_apply, Pi.star_apply]

include hadamard in
/-- The entries of `(Hᵀ ⊗ Hᴴ) G'_L`: the second leg is a Kronecker delta. -/
theorem kron_mul_conjChart_apply (J : Matrix (Fin q) S ℂ) (i₁ i₂ : (Fin q)) (l : S) (y : (Fin q)) :
    ((Hᵀ ⊗ₖ Hᴴ) * outerChartL (H.map star) J) (i₁, i₂) (l, y) =
      hadamardClassScale (Fin q) * (∑ k, H k i₁ * J k l * star (H k y)) *
        (if i₂ = y then (Fintype.card (Fin q) : ℂ) else 0) := by
  have had := congrFun (congrFun hadamard.conjTranspose_mul i₂) y
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero] at had
  rw [← had, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₂ _ => ?_
  simp only [kroneckerMap_apply, transpose_apply, conjTranspose_apply, outerChartL, of_apply, map_apply,
    star_star]
  ring

/-- The state `v` inserted on the second leg. -/
theorem mul_stateRight_apply {V : Type} (M : Matrix V (S × (Fin q)) ℂ) (v : (Fin q) → ℂ) (p : V) (l : S) :
    (M * (((1 : Matrix S S ℂ) ⊗ₖ Matrix.of fun i (_ : Unit) => v i) *
      (Carrier.rightUnitorMat S)ᴴ)) p l = ∑ y, M p (l, y) * v y := by
  have inner : ∀ (l' : S) (y : Fin q), (((1 : Matrix S S ℂ) ⊗ₖ Matrix.of fun i (_ : Unit) => v i) *
      (Carrier.rightUnitorMat S)ᴴ) (l', y) l = if l' = l then v y else 0 := by
    intro l' y
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single l]
    · simp [Carrier.rightUnitorMat, Matrix.one_apply]
    · intro a _ ha
      simp [Carrier.rightUnitorMat, ha]
    · simp
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single l]
  · simp only [inner, ite_true]
  · intro l' _ hl
    simp only [inner, hl, ite_false, mul_zero, Finset.sum_const_zero]
  · intro h
    exact absurd (Finset.mem_univ l) h

include hadamard in
/-- **The fine classes read the reference block.** -/
theorem fine_reference_sum (x₁ x₂ l : S) :
    ∑ k, H k (C.column.symm (C.referenceClass, x₁)) * fineIncidence C k l *
        star (H k (C.column.symm (C.referenceClass, x₂))) =
      hadamardClassScale (Fin (Fintype.card (Fin q) / S.card)) * Fintype.card (Fin (Fintype.card (Fin q) / S.card)) *
        (F.columnFactor C.referenceClass l x₁ * star (F.columnFactor C.referenceClass l x₂)) := by
  have value : ∀ k (x : S), H k (C.column.symm (C.referenceClass, x)) =
      H k C.anchor.val * F.columnFactor C.referenceClass (C.row k).2 x := by
    intro k x
    rw [F.exactValue, Equiv.apply_symm_apply, F.anchor, one_mul]
  have unit : ∀ k, H k C.anchor.val * star (H k C.anchor.val) = 1 := fun k =>
    Unitary.mul_star_self_of_mem (hadamard.apply_mem k C.anchor.val)
  rw [← C.row.symm.sum_comp, Fintype.sum_prod_type]
  have term : ∀ r l', H (C.row.symm (r, l')) (C.column.symm (C.referenceClass, x₁)) *
      fineIncidence C (C.row.symm (r, l')) l * star (H (C.row.symm (r, l'))
        (C.column.symm (C.referenceClass, x₂))) =
      if l' = l then hadamardClassScale (Fin (Fintype.card (Fin q) / S.card)) *
        (F.columnFactor C.referenceClass l x₁ * star (F.columnFactor C.referenceClass l x₂)) else 0 := by
    intro r l'
    rw [value, value]
    simp only [fineIncidence, submatrix_apply, hadamardClassIncidence, of_apply, Equiv.refl_apply,
      Equiv.apply_symm_apply]
    split_ifs with h
    · subst h
      have u := unit (C.row.symm (r, l'))
      rw [star_mul']
      linear_combination (hadamardClassScale (Fin (Fintype.card (Fin q) / S.card)) *
        F.columnFactor C.referenceClass l' x₁ * star (F.columnFactor C.referenceClass l' x₂)) * u
    · simp
  simp only [term, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  ring

/-- The reference columns are real. -/
theorem referenceColumns_real : (referenceColumns C).map star = referenceColumns C := by
  ext i s
  simp only [map_apply, referenceColumns, of_apply, apply_ite star, star_one, star_zero]

/-- **A state vanishing off the mask is kept by the mask projection.** -/
theorem referenceColumns_mask_diagonal (w : Fin q → ℂ)
    (off : ∀ i, (C.column i).1 ≠ C.referenceClass → w i = 0) :
    referenceColumns C * (referenceColumns C)ᴴ * diagonal w = diagonal w := by
  ext i j
  rw [mul_diagonal, Matrix.mul_apply]
  simp only [conjTranspose_apply, referenceColumns, of_apply, apply_ite star, star_one, star_zero,
    mul_ite, mul_one, mul_zero]
  by_cases h : (C.column j).1 = C.referenceClass
  · have hj : j = C.column.symm (C.referenceClass, (C.column j).2) := by
      rw [Equiv.eq_symm_apply, ← h]
    rw [Finset.sum_eq_single (C.column j).2]
    · rw [← hj, diagonal_apply]
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
    · intro s _ hs
      have hne : j ≠ C.column.symm (C.referenceClass, s) := fun e => hs (by rw [e]; simp)
      simp [hne]
    · simp
  · rw [off j h, mul_zero, diagonal_apply]
    split_ifs with hij
    · subst hij
      exact (off _ h).symm
    · rfl

include hadamard in
/-- The library end inclusion against the pulled-back composite chart. -/
theorem referenceColumns_kron_chart (v : Fin q → ℂ)
    (hv : ∀ s, v (C.column.symm (C.referenceClass, s)) = 1) :
    (referenceColumns C ⊗ₖ referenceColumns C)ᴴ * ((Hᵀ ⊗ₖ Hᴴ) * (outerChartL (H.map star) (fineIncidence C) *
      (((1 : Matrix S S ℂ) ⊗ₖ Matrix.of fun i (_ : Unit) => v i) * (Carrier.rightUnitorMat S)ᴴ))) =
      (hadamardClassScale (Fin q) * Fintype.card (Fin q) *
        (hadamardClassScale (Fin (Fintype.card (Fin q) / S.card)) *
          Fintype.card (Fin (Fintype.card (Fin q) / S.card))) * Fintype.card S) •
        F.referenceSourceEndInclusion := by
  ext ⟨x₁, x₂⟩ l
  rw [referenceColumns_kron_apply, ← Matrix.mul_assoc, mul_stateRight_apply]
  rw [Finset.sum_eq_single (C.column.symm (C.referenceClass, x₂))]
  · simp only [kron_mul_conjChart_apply hadamard, ite_true]
    rw [hv, fine_reference_sum C F hadamard, Matrix.smul_apply, referenceSourceEndInclusion_apply,
      smul_eq_mul]
    simp only [referenceSourceBasis, Matrix.smul_apply, conjTranspose_apply, smul_eq_mul, star_mul',
      star_star, hadamardClassScale_adjoint]
    have h2 := hadamardClassScale_mul_self (D := S)
    have hS : (Fintype.card S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have h3 : hadamardClassScale S * hadamardClassScale S * Fintype.card S = 1 := by
      rw [h2, inv_mul_cancel₀ hS]
    linear_combination (-(hadamardClassScale (Fin q) * Fintype.card (Fin q) *
      (hadamardClassScale (Fin (Fintype.card (Fin q) / S.card)) *
        Fintype.card (Fin (Fintype.card (Fin q) / S.card))) *
      (F.columnFactor C.referenceClass l x₁ * star (F.columnFactor C.referenceClass l x₂)))) * h3
  · intro y _ hy
    rw [kron_mul_conjChart_apply hadamard]
    simp [Ne.symm hy]
  · simp

include hadamard in
/-- **The library `R_L` is the compression of the cable of the transported four-cycle** through the
pulled-back composite chart. -/
theorem fineSelfPassage_eq_cable (w : Fin q → ℂ)
    (off : ∀ i, (C.column i).1 ≠ C.referenceClass → w i = 0)
    (v : Fin q → ℂ) (hv : ∀ s, v (C.column.symm (C.referenceClass, s)) = 1) (κ : ℂ) (hκ : κ ≠ 0)
    (scale : κ = hadamardClassScale (Fin q) * Fintype.card (Fin q) *
        (hadamardClassScale (Fin (Fintype.card (Fin q) / S.card)) *
          Fintype.card (Fin (Fintype.card (Fin q) / S.card))) * Fintype.card S) :
    restrictProbePassage F.referenceSourceEndInclusion (reverseEndPassage (checkerboardMatePassage
        (F.chargedFineCrossing fun s => w (C.column.symm (C.referenceClass, s))))) =
      restrictProbePassage (κ⁻¹ • ((Hᵀ ⊗ₖ Hᴴ) * (outerChartL (H.map star) (fineIncidence C) *
        (((1 : Matrix S S ℂ) ⊗ₖ Matrix.of fun i (_ : Unit) => v i) * (Carrier.rightUnitorMat S)ᴴ))))
        (successiveCarrierPassage (transportCodePassage (diagonal w) (fourCycleS C F hadamard))
          (checkerboardMatePassage (transportCodePassage (diagonal w) (fourCycleS C F hadamard)))) := by
  have hc : transportCodePassage (diagonal w) (fourCycleS C F hadamard) =
      transportCodePassage (referenceColumns C) (F.chargedFineCrossing
        fun s => w (C.column.symm (C.referenceClass, s))) := by
    rw [chargedFineCrossing_eq_reference C F hadamard, ← transportCodePassage_comp,
      ← transportCodePassage_comp, referenceColumns_mask_diagonal C w off]
  rw [hc, checkerboardMatePassage_transport, referenceColumns_real, successiveCarrierPassage_transport,
    restrictProbePassage_transport, Matrix.mul_smul, referenceColumns_kron_chart C F hadamard v hv,
    ← scale, smul_smul, inv_mul_cancel₀ hκ, one_smul, reverseEndPassage, checkerboardMatePassage_mate]

end SymPlGH.Evaluation.Odd
