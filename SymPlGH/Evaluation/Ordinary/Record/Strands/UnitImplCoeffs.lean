module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.UnitImplBlocks

/-!
# The implementer of a unital system of matrix units given by its coefficients

See Lemma 17.27.

Let `C i p q j r s` be the coefficients of the images of the matrix units of a sum of `B × B` matrix blocks in the same
units: a unital system of matrix units (`hmul`, `hsum`), closed under the adjoint (`hstar`), with an invertible
coefficient matrix. The linear map they define (`coeffMap`) is a unital star algebra automorphism of the sum of the
blocks, so it has an implementer (`coeffImpl`): combining any family by the coefficients is conjugating it by the
implementer (`coeffImpl_spec`), and the implementer has algebraic entries when the coefficients are algebraic
(`coeffImpl_alg`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open Matrix
open scoped BigOperators

section Coeffs

variable {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  (C : Blk → Fin B → Fin B → Blk → Fin B → Fin B → ℂ)

/-- The image of a matrix unit read from its coefficients. -/
def coeffImg (i : Blk) (p q : Fin B) : BlockAlg Blk B := fun j => Matrix.of fun r s => C i p q j r s

/-- **The linear map of a coefficient system**, carrying each matrix unit to the combination of the units by its
coefficients. -/
def coeffMap : BlockAlg Blk B →ₗ[ℂ] BlockAlg Blk B where
  toFun x := ∑ i, ∑ p, ∑ q, x i p q • coeffImg C i p q
  map_add' x y := by
    simp only [Pi.add_apply, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

/-- The coefficient map sends `x` to the block element with entries `∑ i, ∑ p, ∑ q, x i p q * C i p
    q j r s`. -/
theorem coeffMap_apply (x : BlockAlg Blk B) (j : Blk) (r s : Fin B) :
    coeffMap C x j r s = ∑ i, ∑ p, ∑ q, x i p q * C i p q j r s := by
  simp [coeffMap, coeffImg, Finset.sum_apply, Matrix.sum_apply]

/-- The coefficient map of a matrix unit is its image. -/
theorem coeffMap_single (i : Blk) (p q : Fin B) :
    coeffMap C (Pi.single i (Matrix.single p q 1)) = coeffImg C i p q := by
  ext j r s
  rw [coeffMap_apply, Finset.sum_eq_single i (fun b _ hb => by simp [Pi.single_apply, hb]) (by simp)]
  simp [Matrix.single_apply, coeffImg, ite_and]

variable {C}

/-- The coefficient images multiply as matrix units. -/
theorem coeffImg_mul
    (hmul : ∀ i p q i' p' q' j r s', ∑ s, C i p q j r s * C i' p' q' j s s' =
      if i = i' ∧ q = p' then C i p q' j r s' else 0) (i : Blk) (p q : Fin B) (i' : Blk) (p' q' : Fin B) :
    coeffImg C i p q * coeffImg C i' p' q' = if i = i' ∧ q = p' then coeffImg C i p q' else 0 := by
  ext j r s'
  simp only [Pi.mul_apply, Matrix.mul_apply, coeffImg, Matrix.of_apply]
  rw [hmul]
  by_cases h : i = i' ∧ q = p'
  · simp only [h, and_self, ite_true, coeffImg, Matrix.of_apply]
  · simp only [h, ite_false, Pi.zero_apply, Matrix.zero_apply]

/-- The coefficient map is multiplicative. -/
theorem coeffMap_mul
    (hmul : ∀ i p q i' p' q' j r s', ∑ s, C i p q j r s * C i' p' q' j s s' =
      if i = i' ∧ q = p' then C i p q' j r s' else 0) (x y : BlockAlg Blk B) :
    coeffMap C (x * y) = coeffMap C x * coeffMap C y := by
  have inner : ∀ i p q, (x i p q • coeffImg C i p q) * (∑ i', ∑ p', ∑ q', y i' p' q' • coeffImg C i' p' q') =
      ∑ q', (x i p q * y i q q') • coeffImg C i p q' := by
    intro i p q
    rw [Finset.mul_sum, Finset.sum_eq_single i, Finset.mul_sum, Finset.sum_eq_single q]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q' _ => ?_
      rw [smul_mul_smul_comm, coeffImg_mul hmul, ite_eq_left ⟨rfl, rfl⟩]
    · intro b _ hb
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun q' _ => ?_
      rw [smul_mul_smul_comm, coeffImg_mul hmul, ite_eq_right (fun h => hb h.2.symm), smul_zero]
    · simp
    · intro b _ hb
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun p' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun q' _ => ?_
      rw [smul_mul_smul_comm, coeffImg_mul hmul, ite_eq_right (fun h => hb h.1.symm), smul_zero]
    · simp
  change ∑ i, ∑ p, ∑ q, (x * y) i p q • coeffImg C i p q =
    (∑ i, ∑ p, ∑ q, x i p q • coeffImg C i p q) * (∑ i, ∑ p, ∑ q, y i p q • coeffImg C i p q)
  simp only [Finset.sum_mul, inner]
  simp only [Pi.mul_apply, Matrix.mul_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]

/-- The coefficient map preserves `1`. -/
theorem coeffMap_one (hsum : ∀ j r s, ∑ i, ∑ p, C i p p j r s = if r = s then 1 else 0) :
    coeffMap C 1 = 1 := by
  ext j r s
  rw [coeffMap_apply]
  simp only [Pi.one_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  exact hsum j r s

/-- The coefficient map preserves the star. -/
theorem coeffMap_star (hstar : ∀ i p q j r s, C i q p j s r = star (C i p q j r s)) (x : BlockAlg Blk B) :
    coeffMap C (star x) = star (coeffMap C x) := by
  ext j r s
  rw [coeffMap_apply]
  simp only [Pi.star_apply, Matrix.star_apply, coeffMap_apply, star_sum, star_mul']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  congr 1
  exact hstar i p q j s r

/-- The coefficient matrix over the matrix units. -/
def coeffMat (C : Blk → Fin B → Fin B → Blk → Fin B → Fin B → ℂ) :
    Matrix (Blk × Fin B × Fin B) (Blk × Fin B × Fin B) ℂ :=
  fun t w => C t.1 t.2.1 t.2.2 w.1 w.2.1 w.2.2

/-- An invertible coefficient matrix gives an injective coefficient map. -/
theorem coeffMap_injective {C' : Matrix (Blk × Fin B × Fin B) (Blk × Fin B × Fin B) ℂ}
    (hinv : C' * coeffMat C = 1) : Function.Injective (coeffMap C) := by
  have hinv' : coeffMat C * C' = 1 := mul_eq_one_comm.mp hinv
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have hw : ∀ w : Blk × Fin B × Fin B, ∑ t : Blk × Fin B × Fin B, x t.1 t.2.1 t.2.2 * coeffMat C t w = 0 := by
    intro w
    have h := congrFun (congrFun (congrFun hx w.1) w.2.1) w.2.2
    rw [coeffMap_apply] at h
    simpa only [coeffMat, Fintype.sum_prod_type, Pi.zero_apply, Matrix.zero_apply] using h
  ext i p q
  have key : x i p q = ∑ t : Blk × Fin B × Fin B, x t.1 t.2.1 t.2.2 * (coeffMat C * C') t (i, p, q) := by
    rw [hinv']
    simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [key]
  simp only [Matrix.mul_apply, Finset.mul_sum, ← _root_.mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, hw, zero_mul, Finset.sum_const_zero, Pi.zero_apply, Matrix.zero_apply]

variable (hmul : ∀ i p q i' p' q' j r s', ∑ s, C i p q j r s * C i' p' q' j s s' =
      if i = i' ∧ q = p' then C i p q' j r s' else 0)
  (hsum : ∀ j r s, ∑ i, ∑ p, C i p p j r s = if r = s then 1 else 0)
  (hstar : ∀ i p q j r s, C i q p j s r = star (C i p q j r s))
  {C' : Matrix (Blk × Fin B × Fin B) (Blk × Fin B × Fin B) ℂ} (hinv : C' * coeffMat C = 1)

/-- **The automorphism of a coefficient system.** -/
def coeffAut : BlockAlg Blk B ≃ₐ[ℂ] BlockAlg Blk B :=
  AlgEquiv.ofBijective (AlgHom.ofLinearMap (coeffMap C) (coeffMap_one hsum) (coeffMap_mul hmul))
    ⟨coeffMap_injective hinv, LinearMap.injective_iff_surjective.mp (coeffMap_injective hinv)⟩

/-- The coefficient automorphism is the coefficient map. -/
theorem coeffAut_apply (x : BlockAlg Blk B) : coeffAut hmul hsum hinv x = coeffMap C x := rfl

include hstar in
/-- The coefficient automorphism preserves the star. -/
theorem coeffAut_star (x : BlockAlg Blk B) :
    coeffAut hmul hsum hinv (star x) = star (coeffAut hmul hsum hinv x) :=
  coeffMap_star hstar x

/-- **The implementer of a coefficient system** (Lemma 17.27). -/
def coeffImpl (hB : 0 < B) : UnitImpl Blk B :=
  blockAutImpl (coeffAut hmul hsum hinv) hB (coeffAut_star hmul hsum hstar hinv)

omit [Fintype Blk] in
/-- Conjugating the matrix units by an implementer `I` gives `I.W i r p * I.Wi i q s` when `I.blk i
    = j`, and `0` otherwise. -/
theorem UnitImpl.conj_single_apply [Fintype Blk] (I : UnitImpl Blk B) (i : Blk) (p q : Fin B) (j : Blk)
    (r s : Fin B) :
    I.conj (fun j r s => (Pi.single j (Matrix.single r s 1) : BlockAlg Blk B)) i p q j r s =
      if I.blk i = j then I.W i r p * I.Wi i q s else 0 := by
  unfold UnitImpl.conj
  simp only [Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply, Matrix.smul_apply]
  by_cases hj : I.blk i = j
  · subst hj
    simp [Matrix.single_apply, ite_and]
  · simp [Pi.single_apply, Ne.symm hj, hj]

/-- **Combining a family by the coefficients is conjugating it by the implementer.** -/
theorem coeffImpl_spec (hB : 0 < B) {M : Type} [AddCommMonoid M] [Module ℂ M] (m : Blk → Fin B → Fin B → M)
    (i : Blk) (p q : Fin B) :
    ∑ j, ∑ r, ∑ s, C i p q j r s • m j r s = (coeffImpl hmul hsum hstar hinv hB).conj m i p q := by
  have hC : ∀ j r s, C i p q j r s = if (coeffImpl hmul hsum hstar hinv hB).blk i = j then
      (coeffImpl hmul hsum hstar hinv hB).W i r p * (coeffImpl hmul hsum hstar hinv hB).Wi i q s else 0 := by
    intro j r s
    have h := congrFun (congrFun (congrFun (blockAutImpl_spec (coeffAut hmul hsum hinv) hB
      (coeffAut_star hmul hsum hstar hinv) i p q) j) r) s
    rw [coeffAut_apply, coeffMap_single] at h
    exact h.trans (UnitImpl.conj_single_apply _ i p q j r s)
  simp only [hC, ite_smul, zero_smul]
  rw [Finset.sum_eq_single ((coeffImpl hmul hsum hstar hinv hB).blk i) (fun b _ hb => by simp [Ne.symm hb])
    (by simp)]
  simp [UnitImpl.conj]

end Coeffs

end SymPlGH.Evaluation.Ordinary.TypedRecord
