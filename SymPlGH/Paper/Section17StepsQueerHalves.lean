module

public import SymPlGH.Algebra.SuperStar.SuperMatrixUnitsTyped

/-!
# Matrix units of the two halves of the Clifford summands (type Q)

When every graded block of a finite super star algebra has dimension `2 B²`, each block is `p + γ p` with `p (γ p) = 0`
(`exists_queerMatrixBlock`). The matrix units `f_{ab}` of the corner of `p` and their images `γ f_{ab}` are matrix
units of `2 r` summands of size `B`, the two halves of the Clifford summands kept apart: `u_{(l,0)} = f_l`,
`u_{(l,1)} = γ f_l`. The parity exchanges the two halves of a summand, the diagonal units of the two halves of the
block `l` sum to its unit, and no summand has zero diagonal (`exists_queerHalfUnits`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra

open Matrix SymPlGH.Algebra.Super
open scoped BigOperators

variable {A : FinSuperStarAlgebra}

/-- **The matrix units of the two halves of the Clifford summands**: for graded blocks of dimension `2 B²`, matrix
units `u_{(l,h)}` of `2 r` summands of size `B` (the index `(l, h)` read through `finProdFinEquiv`), with
`γ u_{(l,h)} = u_{(l,h+1)}`, the diagonal units of the two halves of `l` summing to the block unit `z_l`, and no summand
with zero diagonal. -/
theorem exists_queerHalfUnits (Z : A.EvenBlocks) {B : ℕ} (hB : 0 < B) (hk : ∀ l, Z.k l = 2 * B ^ 2) :
    ∃ u : Fin (Z.r * 2) → Fin B → Fin B → Fin A.N → ℂ, StarMatrixUnits A u ∧
      (∀ l h p q, A.γ *ᵥ u (finProdFinEquiv (l, h)) p q = u (finProdFinEquiv (l, h + 1)) p q) ∧
      (∀ l, ∑ p, u (finProdFinEquiv (l, 0)) p p + ∑ p, u (finProdFinEquiv (l, 1)) p p = Z.z l) ∧
      ∀ i, ∑ p, u i p p ≠ 0 := by
  choose P hP hPP hPs horth hsum f hf1 hf2 hf3 hfP hfc using fun l => exists_queerMatrixBlock Z l hB (hk l)
  let g : Fin Z.r × Fin 2 → Fin B → Fin B → Fin A.N → ℂ := fun x p q =>
    if x.2 = 0 then f x.1 p q else A.γ *ᵥ f x.1 p q
  have g0 : ∀ l p q, g (l, 0) p q = f l p q := fun l p q => if_pos rfl
  have g1 : ∀ l p q, g (l, 1) p q = A.γ *ᵥ f l p q := fun l p q => if_neg (show ¬ ((1 : Fin 2) = 0) by decide)
  have hPz : ∀ l, A.mul (P l) (Z.z l) = P l := fun l => by
    rw [← hsum l, mul_add, hPP, horth, add_zero]
  have hz : ∀ x p q, A.mul (g x p q) (Z.z x.1) = g x p q := fun ⟨l, h⟩ p q => by
    fin_cases h
    · show A.mul (g (l, 0) p q) _ = g (l, 0) p q
      rw [g0, ← hfP l p q, mul_assoc', hPz]
    · show A.mul (g (l, 1) p q) _ = g (l, 1) p q
      rw [g1]
      conv_lhs => rw [← (Z.central l).1]
      rw [← γ_mul, ← hfP l p q, mul_assoc', hPz]
  have hz' : ∀ x p q, A.mul (Z.z x.1) (g x p q) = g x p q := fun x p q => by
    rw [← (Z.central x.1).2, hz]
  have gmul : ∀ x y p q p' q', A.mul (g x p q) (g y p' q') = if x = y ∧ q = p' then g x p q' else 0 := by
    rintro ⟨l, h⟩ ⟨l', h'⟩ p q p' q'
    by_cases hl : l = l'
    · subst hl
      fin_cases h <;> fin_cases h'
      · show A.mul (g (l, 0) p q) (g (l, 0) p' q') = if (l, (0 : Fin 2)) = (l, 0) ∧ q = p' then g (l, 0) p q' else 0
        rw [g0, g0, g0, hf1]
        by_cases hq : q = p' <;> simp [hq]
      · show A.mul (g (l, 0) p q) (g (l, 1) p' q') = if (l, (0 : Fin 2)) = (l, 1) ∧ q = p' then g (l, 0) p q' else 0
        rw [g0, g1, if_neg (by simp)]
        exact queer_orth (horth l) (hfP l p q) (queer_γP_mul_γ (hP l) (hfP l p' q'))
      · show A.mul (g (l, 1) p q) (g (l, 0) p' q') = if (l, (1 : Fin 2)) = (l, 0) ∧ q = p' then g (l, 1) p q' else 0
        rw [g1, g0, if_neg (by simp)]
        exact queer_orth' (hP l) (horth l) (queer_γ_mul_γP (hfP l p q)) (queer_P_mul (hP l) (hfP l p' q'))
      · show A.mul (g (l, 1) p q) (g (l, 1) p' q') = if (l, (1 : Fin 2)) = (l, 1) ∧ q = p' then g (l, 1) p q' else 0
        rw [g1, g1, g1, ← γ_mul, hf1]
        by_cases hq : q = p' <;> simp [hq]
    · rw [if_neg fun e => hl (congrArg Prod.fst e.1)]
      have e1 := hz (l, h) p q
      have e2 := hz' (l', h') p' q'
      calc A.mul (g (l, h) p q) (g (l', h') p' q')
          = A.mul (A.mul (g (l, h) p q) (Z.z l)) (A.mul (Z.z l') (g (l', h') p' q')) := by rw [e1, e2]
        _ = A.mul (g (l, h) p q) (A.mul (A.mul (Z.z l) (Z.z l')) (g (l', h') p' q')) := by
          rw [mul_assoc', mul_assoc']
        _ = 0 := by rw [Z.orth, if_neg hl, zero_mul, mul_zero]
  have gstar : ∀ x p q, A.sstar (g x p q) = g x q p := fun ⟨l, h⟩ p q => by
    fin_cases h
    · show A.sstar (g (l, 0) p q) = g (l, 0) q p
      rw [g0, g0, hf2]
    · show A.sstar (g (l, 1) p q) = g (l, 1) q p
      rw [g1, g1, ← γ_sstar, hf2]
  have gsum : ∀ l, ∑ p, g (l, 0) p p + ∑ p, g (l, 1) p p = Z.z l := fun l => by
    simp only [g0, g1]
    rw [← mulVec_sum, hf3, hsum]
  have hP0 : ∀ l, P l ≠ 0 := fun l h0 => by
    have := hsum l
    rw [h0, mulVec_zero, add_zero] at this
    exact Z.ne l this.symm
  refine ⟨fun i => g (finProdFinEquiv.symm i), ⟨fun i p q i' p' q' => ?_, fun i p q => gstar _ p q, ?_⟩,
    fun l h p q => ?_, fun l => ?_, fun i => ?_⟩
  · show A.mul (g _ p q) (g _ p' q') = _
    rw [gmul]
    exact if_congr (by rw [Equiv.apply_eq_iff_eq]) rfl rfl
  · rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply, Fin.sum_univ_two]
    rw [Finset.sum_congr rfl fun l _ => gsum l, Z.sum]
  · simp only [Equiv.symm_apply_apply]
    fin_cases h
    · show A.γ *ᵥ g (l, 0) p q = g (l, 0 + 1) p q
      rw [g0, show (0 : Fin 2) + 1 = 1 from rfl, g1]
    · show A.γ *ᵥ g (l, 1) p q = g (l, 1 + 1) p q
      rw [g1, show (1 : Fin 2) + 1 = 0 from rfl, g0, γ_γ]
  · simp only [Equiv.symm_apply_apply]
    exact gsum l
  · obtain ⟨⟨l, h⟩, rfl⟩ := finProdFinEquiv.surjective i
    simp only [Equiv.symm_apply_apply]
    fin_cases h
    · show ∑ p, g (l, 0) p p ≠ 0
      simp only [g0]
      rw [hf3]
      exact hP0 l
    · show ∑ p, g (l, 1) p p ≠ 0
      simp only [g1]
      rw [← mulVec_sum, hf3]
      intro h0
      have := congrArg (A.γ *ᵥ ·) h0
      simp only [γ_γ, mulVec_zero] at this
      exact hP0 l this

end SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra
