module

public import SymPlGH.Paper.Section14StepsDisplacementChannel

/-!
# The coefficients of a Kraus family in the normal form (Section 14.6, Lemmas 14.17 and 14.18)

Let a channel have the normal form `Φ(X) = ∑_k W E'_k X E'_k W^*` and the Kraus family `G_l`. The matrices
`W E'_k` are linearly independent and span the matrices of `Φ`; so `G_l = ∑_k c_{lk} W E'_k`, and, both
expressions giving `Φ`, `∑_l c_{lk} conj(c_{lk'}) = [k = k']`.

* `Ep_ne_zero` : the minimal projections `E'_k` are not zero.
* `exists_coeffs` : the coefficients `c_{lk}` and their orthonormality.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsCommutant

open Matrix SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsChannel
open scoped ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r d : ℕ} [NeZero r]
variable (A : SideAlgebra ι r d) (B : Set (Matrix ι ι ℂ))

theorem Ep_ne_zero [Nonempty ι] (k : Cls A B) : Ep A B k ≠ 0 := by
  intro h
  obtain ⟨g, rfl⟩ := Quotient.exists_rep k
  have e : comb A (ind A B (Quotient.mk _ g)) = comb A 0 := by
    rw [← Ep, h]; simp [comb]
  have := congrFun (comb_injective A e) g
  simp [ind] at this

theorem exists_entry_ne_zero {M : Matrix ι ι ℂ} (h : M ≠ 0) : ∃ p q, M p q ≠ 0 := by
  by_contra hall
  push_neg at hall
  exact h (Matrix.ext hall)

theorem comb_sandwich (W X : Matrix ι ι ℂ) (e d : Cls A B → ℂ) :
    (∑ k, e k • (W * Ep A B k)) * X * (∑ k, d k • (W * Ep A B k))ᴴ =
      ∑ k, ∑ k', (e k * conj (d k')) • (W * Ep A B k * X * Ep A B k' * Wᴴ) := by
  simp only [conjTranspose_sum, conjTranspose_smul, conjTranspose_mul, Ep_herm, Finset.sum_mul,
    Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
  rw [show star (d k') = conj (d k') from rfl, mul_comm (conj (d k'))]
  simp only [Matrix.mul_assoc]

variable {L : Type} [Fintype L] (G : L → Matrix ι ι ℂ)

/-- **The coefficients of a Kraus family in the normal form** and their orthonormality. -/
theorem exists_coeffs [Nonempty ι] {W : Matrix ι ι ℂ} (hU : W * Wᴴ = 1)
    (hform : ∀ X, kraus G X = ∑ k : Cls A B, W * Ep A B k * X * Ep A B k * Wᴴ) :
    ∃ c : L → Cls A B → ℂ, (∀ l, G l = ∑ k, c l k • (W * Ep A B k)) ∧
      ∀ k k', ∑ l, c l k * conj (c l k') = if k = k' then 1 else 0 := by
  classical
  have WW : Wᴴ * W = 1 := mul_eq_one_comm.mp hU
  have hspan : Submodule.span ℂ (Set.range G) = Submodule.span ℂ (Set.range fun k : Cls A B => W * Ep A B k) :=
    kraus_span_eq _ _ fun X => by
      rw [hform]; simp only [kraus, conjTranspose_mul, Ep_herm, Matrix.mul_assoc]
  have mem : ∀ l, ∃ c : Cls A B → ℂ, ∑ k, c k • (W * Ep A B k) = G l := fun l => by
    have : G l ∈ Submodule.span ℂ (Set.range G) := Submodule.subset_span ⟨l, rfl⟩
    rw [hspan] at this
    exact (Submodule.mem_span_range_iff_exists_fun ℂ).mp this
  choose c hc using mem
  refine ⟨c, fun l => (hc l).symm, fun a b => ?_⟩
  set Mab : Cls A B → Cls A B → ℂ := fun k k' => ∑ l, c l k * conj (c l k')
  -- the two expressions of `Φ`, sandwiched
  have expand : ∀ X, kraus G X = ∑ k, ∑ k', Mab k k' • (W * Ep A B k * X * Ep A B k' * Wᴴ) := fun X => by
    simp only [kraus, ← hc, comb_sandwich, Mab, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
  have sand : ∀ X : Matrix ι ι ℂ, ∀ k k',
      Ep A B a * (Wᴴ * (W * Ep A B k * X * Ep A B k' * Wᴴ) * W) * Ep A B b =
        (Ep A B a * Ep A B k) * X * (Ep A B k' * Ep A B b) := fun X k k' => by
    have : Wᴴ * (W * Ep A B k * X * Ep A B k' * Wᴴ) * W = (Wᴴ * W) * Ep A B k * X * Ep A B k' * (Wᴴ * W) := by
      simp only [Matrix.mul_assoc]
    rw [this, WW, Matrix.one_mul, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  have e1 : ∀ X : Matrix ι ι ℂ, Ep A B a * (Wᴴ * kraus G X * W) * Ep A B b = Mab a b • (Ep A B a * X * Ep A B b) :=
    fun X => by
    rw [expand]
    simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, sand, Ep_mul]
    rw [Finset.sum_eq_single a (fun k _ hk => Finset.sum_eq_zero fun k' _ => by simp [Ne.symm hk]) (by simp),
      Finset.sum_eq_single b (fun k' _ hk => by simp [hk]) (by simp)]
    simp
  have e2 : ∀ X : Matrix ι ι ℂ, Ep A B a * (Wᴴ * kraus G X * W) * Ep A B b =
      if a = b then Ep A B a * X * Ep A B b else 0 := fun X => by
    rw [hform]
    simp only [Matrix.sum_mul, Matrix.mul_sum, sand, Ep_mul]
    rw [Finset.sum_eq_single a (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  have key : ∀ X : Matrix ι ι ℂ, Mab a b • (Ep A B a * X * Ep A B b) =
      if a = b then Ep A B a * X * Ep A B b else 0 := fun X => (e1 X).symm.trans (e2 X)
  obtain ⟨p, i, hpi⟩ := exists_entry_ne_zero (Ep_ne_zero A B a)
  obtain ⟨j, q, hjq⟩ := exists_entry_ne_zero (Ep_ne_zero A B b)
  have entry : (Ep A B a * (Matrix.single i j 1 : Matrix ι ι ℂ) * Ep A B b) p q = Ep A B a p i * Ep A B b j q := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · congr 1
      rw [Matrix.mul_apply, Finset.sum_eq_single i (fun x _ hx => by simp [Matrix.single_apply, Ne.symm hx]) (by simp)]
      simp
    · intro x _ hx
      rw [Matrix.mul_apply, Finset.sum_eq_zero fun y _ => by simp [Matrix.single_apply, Ne.symm hx], zero_mul]
    · simp
  have := congrFun (congrFun (key (Matrix.single i j 1)) p) q
  rw [Matrix.smul_apply, entry, smul_eq_mul] at this
  have hne : Ep A B a p i * Ep A B b j q ≠ 0 := mul_ne_zero hpi hjq
  by_cases hab : a = b
  · rw [if_pos hab, entry] at this
    rw [if_pos hab]
    exact mul_right_cancel₀ hne (this.trans (one_mul _).symm)
  · rw [if_neg hab, Matrix.zero_apply] at this
    rw [if_neg hab]
    exact (mul_eq_zero.mp this).resolve_right hne

end SymPlGH.Paper.StepsCommutant
