module

public import SymPlGH.Hardness.Ordinary.Channel.Factor

/-!
# The disc values of a lift

Lemma 33.6 for the crossed tests of
Section 32: at a lift `T ⊗ I_W` the disc values of the level
are those of the factor, with unimodular phases. Precisely

* `nestedVec_lift`: `v^H_z(y) = g(y) g(z) W(w_y, w_z) v^U_{p_z}(p_y)`;
* `nestedUnary_lift`: the even unary of the odd path is `|W|` times that of
  the factor;
* `nestedNorm_lift`, `nestedProfile_lift`: the norms agree and the profile
  Gram is `|W|` times that of the factor, at the lifted relation
  `X ⊗ (= on W)` (`Factor.liftSetoid`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Channel

open Matrix SymPlGH.TwoSorted SymPlGH.Core
open scoped BigOperators Matrix Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Factor

variable {Top : ChannelLevel ι} {α : Type} [Fintype α] [DecidableEq α] (F : Factor Top α)

/-- The lifted relation `X ⊗ (= on W)`. -/
def liftSetoid (X : Setoid α) : Setoid ι where
  r y y' := X (F.form.φ y).1 (F.form.φ y').1 ∧ (F.form.φ y).2 = (F.form.φ y').2
  iseqv := ⟨fun _ => ⟨X.refl _, rfl⟩, fun h => ⟨X.symm h.1, h.2.symm⟩,
    fun h h' => ⟨X.trans h.1 h'.1, h.2.trans h'.2⟩⟩

/-- Two points are related by the lifted relation exactly when their first coordinates are related
    and their second coordinates agree. -/
theorem liftSetoid_r (X : Setoid α) (y y' : ι) :
    F.liftSetoid X y y' ↔ X (F.form.φ y).1 (F.form.φ y').1 ∧ (F.form.φ y).2 = (F.form.φ y').2 :=
  Iff.rfl

/-- The nested vector of the lift is the nested vector of the factor times unimodular signs and
    phases. -/
theorem nestedVec_lift [Nonempty α] (T : Matrix α α ℝ) (z y : ι) :
    nestedVec Top.H (F.lift T) z y = F.form.g y * F.form.g z *
      F.form.V (F.form.φ y).2 (F.form.φ z).2 * nestedVec F.form.U T (F.form.φ z).1 (F.form.φ y).1 := by
  simp only [nestedVec, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, nestedEdge]
  rw [← F.form.φ.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rw [Finset.sum_eq_single (F.form.φ y).2]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p' _ => ?_
    simp only [lift_apply, Equiv.apply_symm_apply, ite_true, F.form.formula, F.W_diag, mul_one,
      star_mul', F.form.star_g]
    have h1 := F.form.g_sq (F.form.φ.symm (p', (F.form.φ y).2))
    simp only [Complex.star_def, Complex.conj_ofReal]
    linear_combination (F.form.g y * F.form.g z * F.form.V (F.form.φ y).2 (F.form.φ z).2 *
      ((starRingEnd ℂ) (F.form.U p' (F.form.φ y).1) * (T p' (F.form.φ y).1 : ℂ) *
        F.form.U p' (F.form.φ z).1)) * h1
  · intro w _ hw
    refine Finset.sum_eq_zero fun p' _ => ?_
    simp [lift_apply, hw]
  · simp

/-- The squared modulus of the nested vector of the lift is that of the factor. -/
theorem normSq_nestedVec_lift [Nonempty α] (T : Matrix α α ℝ) (z y : ι) :
    Complex.normSq (nestedVec Top.H (F.lift T) z y) =
      Complex.normSq (nestedVec F.form.U T (F.form.φ z).1 (F.form.φ y).1) := by
  obtain ⟨hW, -⟩ := F.w_props
  rw [F.nestedVec_lift, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_mul]
  have g1 : ∀ x, Complex.normSq (F.form.g x) = 1 := fun x => by
    rcases F.form.g_sign x with h | h <;> rw [h] <;> simp
  have w1 : Complex.normSq (F.form.V (F.form.φ y).2 (F.form.φ z).2) = 1 := by
    have h := Unitary.star_mul_self_of_mem (hW.apply_mem (F.form.φ y).2 (F.form.φ z).2)
    rw [Complex.star_def] at h
    have e := Complex.normSq_eq_conj_mul_self (z := F.form.V (F.form.φ y).2 (F.form.φ z).2)
    rw [h] at e
    exact_mod_cast e
  rw [g1, g1, w1, one_mul, one_mul, one_mul]

/-- **The even unary of the odd path at a lift.** -/
theorem nestedUnary_lift [Nonempty α] (T : Matrix α α ℝ) (z : ι) :
    nestedUnary Top.H (F.lift T) z = Fintype.card F.W * nestedUnary F.form.U T (F.form.φ z).1 := by
  simp only [nestedUnary, F.normSq_nestedVec_lift]
  rw [← F.form.φ.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Equiv.apply_symm_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The phase relating the disc values of a lift to those of the factor. -/
def liftPhase (y₀ z z' : ι) : ℂ :=
  star (F.form.g z * F.form.V (F.form.φ y₀).2 (F.form.φ z).2) *
    (F.form.g z' * F.form.V (F.form.φ y₀).2 (F.form.φ z').2)

/-- The nested entry of the lift is the nested entry of the factor times a lifted phase. -/
theorem nestedEntry_lift [Nonempty α] (X : Setoid α) (T : Matrix α α ℝ) (y₀ z z' : ι) :
    nestedEntry Top.H (F.liftSetoid X) (F.lift T) y₀ z z' =
      F.liftPhase y₀ z z' * nestedEntry F.form.U X T (F.form.φ y₀).1 (F.form.φ z).1 (F.form.φ z').1 := by
  simp only [nestedEntry]
  rw [← F.form.φ.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rw [Finset.sum_eq_single (F.form.φ y₀).2]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [liftSetoid_r, Equiv.apply_symm_apply, and_true]
    split_ifs with h
    · rw [F.nestedVec_lift, F.nestedVec_lift]
      simp only [Equiv.apply_symm_apply, liftPhase, star_mul', F.form.star_g]
      have h1 := F.form.g_sq (F.form.φ.symm (p, (F.form.φ y₀).2))
      linear_combination (star (F.form.V (F.form.φ y₀).2 (F.form.φ z).2) * F.form.g z *
        (F.form.g z' * F.form.V (F.form.φ y₀).2 (F.form.φ z').2) *
        (star (nestedVec F.form.U T (F.form.φ z).1 p) * nestedVec F.form.U T (F.form.φ z').1 p)) * h1
    · rw [mul_zero]
  · intro w _ hw
    refine Finset.sum_eq_zero fun p _ => ?_
    simp only [liftSetoid_r, Equiv.apply_symm_apply]
    rw [ite_eq_right (fun h => hw h.2.symm)]
  · simp

/-- Every diagonal sign of the tensor form has unit modulus. -/
theorem normSq_g (x : ι) : Complex.normSq (F.form.g x) = 1 := by
  rcases F.form.g_sign x with h | h <;> rw [h] <;> simp

/-- Every entry of the second tensor factor has unit modulus. -/
theorem normSq_V [Nonempty α] (a b : F.W) : Complex.normSq (F.form.V a b) = 1 := by
  obtain ⟨hW, -⟩ := F.w_props
  have h := Unitary.star_mul_self_of_mem (hW.apply_mem a b)
  rw [Complex.star_def] at h
  have e := Complex.normSq_eq_conj_mul_self (z := F.form.V a b)
  rw [h] at e
  exact_mod_cast e

/-- Every lifted phase has unit modulus. -/
theorem liftPhase_normSq [Nonempty α] (y₀ z z' : ι) : Complex.normSq (F.liftPhase y₀ z z') = 1 := by
  simp only [liftPhase, Complex.normSq_mul, Complex.star_def, Complex.normSq_conj, F.normSq_g,
    F.normSq_V, mul_one]

/-- The lifted phase on the diagonal is one. -/
theorem liftPhase_self [Nonempty α] (y₀ z : ι) : F.liftPhase y₀ z z = 1 := by
  simp only [liftPhase]
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_mul, F.normSq_g,
    F.normSq_V]
  simp

/-- The disc values of the lift are those of the factor. -/
theorem nestedNorm_lift [Nonempty α] (X : Setoid α) (T : Matrix α α ℝ) (y₀ z z' : ι) :
    nestedNorm Top.H (F.liftSetoid X) (F.lift T) y₀ z z' =
      nestedNorm F.form.U X T (F.form.φ y₀).1 (F.form.φ z).1 (F.form.φ z').1 := by
  simp only [nestedNorm, F.nestedEntry_lift, Complex.normSq_mul, F.liftPhase_normSq, one_mul]

/-- The real part of a diagonal nested entry of the lift is that of the factor. -/
theorem nestedEntry_self_lift [Nonempty α] (X : Setoid α) (T : Matrix α α ℝ) (y₀ z : ι) :
    (nestedEntry Top.H (F.liftSetoid X) (F.lift T) y₀ z z).re =
      (nestedEntry F.form.U X T (F.form.φ y₀).1 (F.form.φ z).1 (F.form.φ z).1).re := by
  rw [F.nestedEntry_lift, F.liftPhase_self, one_mul]

/-- The nested profile of the lift is the size of the second factor times that of the factor. -/
theorem nestedProfile_lift [Nonempty α] (X : Setoid α) (T : Matrix α α ℝ) (z z' : ι) :
    nestedProfile Top.H (F.liftSetoid X) (F.lift T) z z' =
      Fintype.card F.W * nestedProfile F.form.U X T (F.form.φ z).1 (F.form.φ z').1 := by
  simp only [nestedProfile, F.nestedEntry_self_lift]
  rw [← F.form.φ.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Equiv.apply_symm_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **The rank-one equation descends from a lift.** -/
theorem localRankOne_norm_of_lift [Nonempty α] (X : Setoid α) (T : Matrix α α ℝ) (p₀ : α)
    (h : LocalRankOne (nestedNorm Top.H (F.liftSetoid X) (F.lift T)
      (F.form.φ.symm (p₀, Classical.arbitrary F.W)))) :
    LocalRankOne (nestedNorm F.form.U X T p₀) := by
  intro i j hij
  set w := Classical.arbitrary F.W
  have := h (F.form.φ.symm (i, w)) (F.form.φ.symm (j, w))
  simp only [F.nestedNorm_lift, Equiv.apply_symm_apply] at this
  exact this hij

/-- If the nested profile of the lifted relation and matrix at the level is local rank one, so is
    the nested profile at the factor. See Lemma 33.6. -/
theorem localRankOne_profile_of_lift [Nonempty α] (X : Setoid α) (T : Matrix α α ℝ)
    (h : LocalRankOne (nestedProfile Top.H (F.liftSetoid X) (F.lift T))) :
    LocalRankOne (nestedProfile F.form.U X T) := by
  intro i j hij
  set w := Classical.arbitrary F.W
  have c0 : (Fintype.card F.W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have := h (F.form.φ.symm (i, w)) (F.form.φ.symm (j, w))
  simp only [F.nestedProfile_lift, Equiv.apply_symm_apply] at this
  have h2 := this (mul_ne_zero c0 hij)
  have e : (Fintype.card F.W : ℝ) ^ 2 * (nestedProfile F.form.U X T i j ^ 2 -
      nestedProfile F.form.U X T i i * nestedProfile F.form.U X T j j) = 0 := by
    linear_combination h2
  have := (mul_eq_zero.mp e).resolve_left (pow_ne_zero 2 c0)
  linarith

end Factor

end SymPlGH.Hardness.Ordinary.Channel
