module

public import SymPlGH.Algebra.SuperStar.CentreColumn
public import SymPlGH.Algebra.SuperStar.GradingGenerator

/-!
# The odd central involution of a superalgebra of queer type

Lemma 17.27 (for type Q, left and right multiplication by the two odd generators are commuting odd involutions
`l`, `r`; a transported odd central involution is the target one times a sign, since the odd ordinary centre is
a line), Lemma 17.19 (the graded blocks of the neutral part).

Every graded block `z` of a finite `*`-superalgebra is minimal among the even central projections
(`evenBlock_minimal`), so it is of matrix or of queer type (`block_type`). When no block is minimal among all central
projections, every block is `p + γ p` with `p` a self-adjoint central projection, and the sum over the blocks of
`p - γ p` is an odd central self-adjoint element squaring to the unit (`exists_oddInvolution_of_queer`): the odd
generator of the neutral part of type Q.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra

open Matrix

variable {A : FinSuperStarAlgebra}

/-- Scalars agreeing on a nonzero vector are equal. -/
theorem smul_eq_smul_of_ne_zero {x : Fin A.N → ℂ} (hx : x ≠ 0) {c c' : ℂ} (h : c • x = c' • x) : c = c' :=
  smul_left_injective ℂ hx h

/-- **A graded block is minimal among the even central projections.** -/
theorem evenBlock_minimal (Zb : A.EvenBlocks) (l : Fin Zb.r) (e : Fin A.N → ℂ) (he : A.EvenCentral e)
    (hee : A.mul e e = e) (hez : A.mul e (Zb.z l) = e) : e = 0 ∨ e = Zb.z l := by
  obtain ⟨c, hc⟩ := Zb.span e he
  have hmulz : ∀ k, A.mul (∑ j, c j • Zb.z j) (Zb.z k) = c k • Zb.z k := fun k => by
    rw [sum_mul, Finset.sum_eq_single k]
    · rw [smul_mul, Zb.orth]; simp
    · intro j _ hj; rw [smul_mul, Zb.orth]; simp [hj]
    · simp
  have hel : e = c l • Zb.z l := by rw [← hez, hc, hmulz]
  have hcc : c l * c l = c l := by
    have h := hee
    simp only [hel, smul_mul, mul_smul, Zb.orth, ↓reduceIte, smul_smul] at h
    exact smul_eq_smul_of_ne_zero (Zb.ne l) h
  have h01 : c l = 0 ∨ c l = 1 := by
    have : c l * (c l - 1) = 0 := by linear_combination hcc
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  rcases h01 with h | h
  · left; rw [hel, h, zero_smul]
  · right; rw [hel, h, one_smul]

/-- Central elements are closed under sums. -/
theorem central_add {s t : Fin A.N → ℂ} (hs : A.Central s) (ht : A.Central t) : A.Central (s + t) := fun y => by
  rw [mul_add, add_mul, hs y, ht y]

/-- Central elements are closed under differences. -/
theorem central_sub {s t : Fin A.N → ℂ} (hs : A.Central s) (ht : A.Central t) : A.Central (s - t) := fun y => by
  rw [mul_sub, sub_mul, hs y, ht y]

/-- Central elements are closed under finite sums. -/
theorem central_sum {κ : Type} (s : Finset κ) (f : κ → Fin A.N → ℂ) (hf : ∀ k, A.Central (f k)) :
    A.Central (∑ k ∈ s, f k) := fun y => by
  rw [mul_sum, sum_mul]
  exact Finset.sum_congr rfl fun k _ => hf k y

/-- **The odd generator of a superalgebra of queer type** (Lemma 17.27, type Q): when no graded block is minimal among
all central projections, there is an odd central self-adjoint element squaring to the unit. -/
theorem exists_oddInvolution_of_queer (Zb : A.EvenBlocks) (hq : ∀ l, ¬ A.MinimalCentral (Zb.z l)) :
    ∃ c : Fin A.N → ℂ, A.γ *ᵥ c = -c ∧ A.Central c ∧ A.mul c c = A.u ∧ A.sstar c = c := by
  have hbt : ∀ l, ∃ p, A.Central p ∧ A.mul p p = p ∧ A.γ *ᵥ p ≠ p ∧ A.mul p (A.γ *ᵥ p) = 0 ∧
      p + A.γ *ᵥ p = Zb.z l ∧ A.MinimalCentral p := fun l => by
    have hzz : A.mul (Zb.z l) (Zb.z l) = Zb.z l := by simp only [Zb.orth, ↓reduceIte]
    rcases block_type (Zb.central l) hzz (Zb.ne l) (evenBlock_minimal Zb l) with h | ⟨p, h1, h2, h3, h4, h5, h6, -⟩
    · exact absurd h (hq l)
    · exact ⟨p, h1, h2, h3, h4, h5, h6⟩
  choose p hpc hpp hpne horth hsum hpmin using hbt
  have hp0 : ∀ l, p l ≠ 0 := fun l h => hpne l (by rw [h, mulVec_zero])
  have hsa : ∀ l, A.sstar (p l) = p l := fun l => sstar_eq_of_minimalCentral (hpc l) (hpp l) (hp0 l) (hpmin l)
  set cl : Fin Zb.r → Fin A.N → ℂ := fun l => p l - A.γ *ᵥ p l with hcl
  have hcl' : ∀ l, cl l = p l - A.γ *ᵥ p l := fun l => rfl
  have hclc : ∀ l, A.Central (cl l) := fun l => central_sub (hpc l) (central_γ (hpc l))
  have hgp : ∀ l, A.mul (A.γ *ᵥ p l) (p l) = 0 := fun l => by rw [hpc l (A.γ *ᵥ p l), horth]
  have hcz : ∀ l, A.mul (cl l) (Zb.z l) = cl l := fun l => by
    rw [hcl' l, ← hsum, mul_add, sub_mul, sub_mul, hpp, horth, hgp, γ_idem (hpp l)]
    abel
  have hcc : ∀ l l', A.mul (cl l) (cl l') = if l = l' then Zb.z l else 0 := fun l l' => by
    split_ifs with h
    · subst h
      rw [hcl' l, ← hsum, mul_sub, sub_mul, sub_mul, hpp, horth, hgp, γ_idem (hpp l)]
      abel
    · rw [← hcz l, ← hcz l', mul_assoc', ← mul_assoc' (Zb.z l), hclc l' (Zb.z l), mul_assoc']
      simp only [Zb.orth, h, ↓reduceIte, mul_zero]
  refine ⟨∑ l, cl l, ?_, central_sum _ _ hclc, ?_, ?_⟩
  · rw [mulVec_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hcl' l, mulVec_sub, γ_γ, neg_sub]
  · rw [sum_mul, ← Zb.sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_sum, Finset.sum_eq_single l (fun l' _ h => by simp only [hcc, Ne.symm h, ↓reduceIte])
      (by simp)]
    simp only [hcc, ↓reduceIte]
  · rw [sstar_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hcl' l, sstar_sub, ← γ_sstar, hsa]

end SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra
