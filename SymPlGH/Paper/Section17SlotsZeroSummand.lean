module

public import SymPlGH.Paper.Section17Slots

/-!
# Section 17.6, Lemma 17.21: a summand missed by the colour wire

The permutation multiplicities of the colour wire need the product `μ : P ⊗ P' → A_0^a` to be onto every summand of
`A_0^a`. With the face labels `(c, s)` of the regular fibre in the fermionic case this fails when a summand of
`A_0^a` acts as zero on `P`: for `γ = 0` and `P` the part `C_0(a, (c, true))` reached through the fermion (the odd
part), a summand with zero odd part is such a summand. Then:

* `not_surj_of_zero_summand`: `μ` is not onto the unit of that summand;
* `corner_eq_bot_of_zero_summand`: every multiplicity space of that summand is zero;
* `not_exists_perm_of_zero_summand`: there is no bijection `σ` with `dim Q_{jj'} = [σ j = j']`.

So the permutation statement holds with the face labels the pairs, not at each label `(c, s)`, unless every summand
of `A_0^a` acts nontrivially on `P`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17

open Module Matrix

variable {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J]
  {I' J' : Type} [Fintype I'] [DecidableEq I'] [DecidableEq J']
  {blk : I → J} {base : J → I} {blk' : I' → J'} {base' : J' → I'}
  {P P' : Type} [AddCommGroup P] [Module ℂ P] [AddCommGroup P'] [Module ℂ P']
  (S : Units P blk) (T : Units P blk')

/-- **A product that is a left module map is not onto the unit of a summand acting as zero**: if the diagonal unit
`e_{base j, base j}` acts as zero on `P` and `μ(e ξ, ζ) = e μ(ξ, ζ)` for the units of that summand, no sum of products
`μ(ξ_k, ζ_k)` is the unit `e_{base j, base j}`. -/
theorem not_surj_of_zero_summand (μ : P →ₗ[ℂ] P' →ₗ[ℂ] Matrix I I ℂ)
    (μL : ∀ a b, blk a = blk b → ∀ ξ ζ, μ (S.E a b ξ) ζ = single a b 1 * μ ξ ζ) (j : J)
    (hz : ∀ v : P, S.E (base j) (base j) v = 0) :
    ¬ ∃ (m : ℕ) (ξ : Fin m → P) (ζ : Fin m → P'), ∑ k, μ (ξ k) (ζ k) = single (base j) (base j) 1 := by
  rintro ⟨m, ξ, ζ, h⟩
  have e : single (base j) (base j) (1 : ℂ) = 0 := by
    calc single (base j) (base j) (1 : ℂ) = single (base j) (base j) 1 * single (base j) (base j) 1 := by
          rw [single_mul_single_same, one_mul]
      _ = single (base j) (base j) 1 * ∑ k, μ (ξ k) (ζ k) := by rw [h]
      _ = ∑ k, single (base j) (base j) 1 * μ (ξ k) (ζ k) := Finset.mul_sum _ _ _
      _ = ∑ k, μ (S.E (base j) (base j) (ξ k)) (ζ k) :=
          Finset.sum_congr rfl fun k _ => (μL _ _ rfl _ _).symm
      _ = 0 := Finset.sum_eq_zero fun k _ => by rw [hz, map_zero, LinearMap.zero_apply]
  have := congrFun (congrFun e (base j)) (base j)
  simp at this

variable {S T}

/-- **Every multiplicity space of a summand acting as zero is zero.** -/
theorem corner_eq_bot_of_zero_summand {j : J} (hz : ∀ v : P, S.E (base j) (base j) v = 0) (j' : J') :
    corner S T base base' j j' = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  rw [mem_corner] at hv
  rw [Submodule.mem_bot, ← hv, hz]

/-- **No permutation multiplicity matrix when a summand acts as zero**: there is no bijection `σ` from the blocks of
`A_0^a` to those of `A_0^b` with `dim Q_{jj'} = [σ j = j']`. -/
theorem not_exists_perm_of_zero_summand {j : J} (hz : ∀ v : P, S.E (base j) (base j) v = 0) :
    ¬ ∃ σ : J ≃ J', ∀ j j', finrank ℂ (corner S T base base' j j') = if σ j = j' then 1 else 0 := by
  rintro ⟨σ, hσ⟩
  have h1 := hσ j (σ j)
  rw [if_pos rfl, corner_eq_bot_of_zero_summand hz, finrank_bot] at h1
  exact zero_ne_one h1

end SymPlGH.Paper.Section17
