module

public import Mathlib

/-!
# The matchings of the numbered parts are bijections (proof of Lemma 14.32, "The matching is a bijection")

Let the simple summands `γ` of an algebra of numberings have the sizes `δ_γ > 0`, and let a wire of
dimension `m` be the sum of `m` single numbered parts, the `i`th of which matches summands on its
left with summands on its right by a partial injective map `λ_i` (`λ i γ = some γ'`: the part joins
`γ` to `γ'`). If, for every summand `γ`, `∑_{i : γ matched by λ_i} δ_{λ_i(γ)} = m δ_γ` (the count of
the multiplicities of the simple module of `γ` in the free module `N ⊗ X`), then every `λ_i` is
defined everywhere, preserves the sizes, and is a bijection of the set of all summands
(`matching_bijective`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsNumberedParts

variable {G I : Type} [Fintype G] [DecidableEq G] [Fintype I]

/-- The size of the summand that a partial matching gives, `0` where it is not defined. -/
def matchedSize (δ : G → ℕ) (o : Option G) : ℕ := o.elim 0 δ

theorem matchedSize_le_of_not_mem (δ : G → ℕ) (d : ℕ) (o : Option G)
    (h : ∀ γ', o = some γ' → δ γ' ≤ d) : matchedSize δ o ≤ d := by
  cases o with
  | none => simp [matchedSize]
  | some γ' => exact h γ' rfl

/-- **The matchings are bijections**: partial injective matchings `λ_i`, `i` ranging over the `m`
numbers, with `∑_i δ_{λ_i(γ)} = m δ_γ` for every summand `γ`, are defined everywhere, preserve the
sizes, and are bijections. -/
theorem matching_total (δ : G → ℕ) (hδ : ∀ γ, 0 < δ γ) (lam : I → G → Option G)
    (inj : ∀ i γ₁ γ₂ γ', lam i γ₁ = some γ' → lam i γ₂ = some γ' → γ₁ = γ₂)
    (count : ∀ γ, ∑ i, matchedSize δ (lam i γ) = Fintype.card I * δ γ) :
    ∀ i γ, ∃ γ', lam i γ = some γ' ∧ δ γ' = δ γ := by
  by_contra hne
  push_neg at hne
  -- a counterexample of the largest size
  set bad : Finset G := Finset.univ.filter fun γ => ∃ i, ∀ γ', lam i γ = some γ' → δ γ' ≠ δ γ with hbad
  have hbadne : bad.Nonempty := by
    obtain ⟨i, γ, h⟩ := hne
    exact ⟨γ, by simp [hbad]; exact ⟨i, h⟩⟩
  obtain ⟨γ, hγbad, hγmax⟩ := bad.exists_max_image δ hbadne
  -- above the size of `γ` every matching is total and size preserving
  have good : ∀ γ₁, δ γ < δ γ₁ → ∀ i, ∃ γ', lam i γ₁ = some γ' ∧ δ γ' = δ γ₁ := by
    intro γ₁ h₁ i
    by_contra h
    push_neg at h
    have : γ₁ ∈ bad := by
      simp only [hbad, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨i, h⟩
    exact absurd (hγmax γ₁ this) (by omega)
  -- the matchings map the summands above the size of `γ` onto themselves
  have onto : ∀ i γ₂, δ γ < δ γ₂ → ∃ γ₁, δ γ < δ γ₁ ∧ lam i γ₁ = some γ₂ := by
    intro i γ₂ h₂
    set U : Finset G := Finset.univ.filter fun γ₁ => δ γ < δ γ₁
    have mapsto : ∀ γ₁ ∈ U, ∃ γ' ∈ U, lam i γ₁ = some γ' := by
      intro γ₁ hγ₁
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hγ₁
      obtain ⟨γ', h', hδ'⟩ := good γ₁ hγ₁ i
      exact ⟨γ', by simp [U]; omega, h'⟩
    choose! fU hfU hfU' using mapsto
    have injU : Set.InjOn fU U := by
      intro a ha b hb hab
      exact inj i a b (fU a) (hfU' a ha) (by rw [hab]; exact hfU' b hb)
    have surjU : Set.SurjOn fU U U := by
      have := Finset.surj_on_of_inj_on_of_card_le (s := U) (t := U) (fun a ha => fU a)
        (fun a ha => hfU a ha) (fun a b ha hb h => injU ha hb h) le_rfl
      intro b hb
      obtain ⟨a, ha, hab⟩ := this b hb
      exact ⟨a, ha, hab.symm⟩
    have hU : γ₂ ∈ U := by simp [U]; omega
    obtain ⟨γ₁, hγ₁, rfl⟩ := surjU hU
    exact ⟨γ₁, by simpa [U] using hγ₁, hfU' γ₁ hγ₁⟩
  -- so each matched summand of `γ` has size at most `δ γ`
  have le : ∀ i, matchedSize δ (lam i γ) ≤ δ γ := by
    intro i
    apply matchedSize_le_of_not_mem
    intro γ' h'
    by_contra hlt
    push_neg at hlt
    obtain ⟨γ₁, hγ₁, h₁⟩ := onto i γ' hlt
    have := inj i γ γ₁ γ' h' h₁
    subst this
    omega
  -- and the count forces equality everywhere
  have eq : ∀ i, matchedSize δ (lam i γ) = δ γ := by
    intro i
    by_contra hne'
    have hlt : matchedSize δ (lam i γ) < δ γ := lt_of_le_of_ne (le i) hne'
    have : ∑ j, matchedSize δ (lam j γ) < ∑ _j : I, δ γ :=
      Finset.sum_lt_sum (fun j _ => le j) ⟨i, Finset.mem_univ _, hlt⟩
    rw [count, Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
    exact lt_irrefl _ this
  simp only [hbad, Finset.mem_filter, Finset.mem_univ, true_and] at hγbad
  obtain ⟨i, hi⟩ := hγbad
  have := eq i
  cases h : lam i γ with
  | none =>
    rw [h] at this
    simp [matchedSize] at this
    exact absurd this (Nat.pos_iff_ne_zero.mp (hδ γ)).symm
  | some γ' =>
    rw [h] at this
    exact hi γ' h this

/-- **The matchings are bijections of the set of all summands**, preserving the sizes. -/
theorem matching_bijective (δ : G → ℕ) (hδ : ∀ γ, 0 < δ γ) (lam : I → G → Option G)
    (inj : ∀ i γ₁ γ₂ γ', lam i γ₁ = some γ' → lam i γ₂ = some γ' → γ₁ = γ₂)
    (count : ∀ γ, ∑ i, matchedSize δ (lam i γ) = Fintype.card I * δ γ) (i : I) :
    ∃ e : G ≃ G, ∀ γ, lam i γ = some (e γ) ∧ δ (e γ) = δ γ := by
  have tot := matching_total δ hδ lam inj count i
  choose f hf hfδ using tot
  have finj : Function.Injective f := fun a b hab => inj i a b (f a) (hf a) (by rw [hab]; exact hf b)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp finj), fun γ => ⟨hf γ, hfδ γ⟩⟩

end SymPlGH.Paper.StepsNumberedParts
