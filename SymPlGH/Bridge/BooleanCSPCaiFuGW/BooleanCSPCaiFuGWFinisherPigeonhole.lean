module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWDiagonalInterpolationMatrix

/-!
# Finisher-colour pigeonhole step

Kowalczyk's Lemma 49 uses three rank-two finishers. If any two
distinct symmetric starter signatures remain projectively distinct
under at least one finisher, then one finisher has many projective
output classes. This file isolates the finite counting step. The
linear-algebra proof of pair separation from the row-space condition
and the physical starter/finisher printers remain separate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical

/-- Three colourings that jointly distinguish every input have at
least as many colour triples as inputs. The image cardinalities are
literal finite-set counts, so no ambient finiteness of the colour
types is required. -/
theorem guoWilliams_threeColor_card_bound
    {A C₀ C₁ C₂ : Type*} [Fintype A]
    (colour₀ : A → C₀) (colour₁ : A → C₁)
    (colour₂ : A → C₂)
    (hsep : Function.Injective
      (fun a => (colour₀ a, colour₁ a, colour₂ a))) :
    Fintype.card A ≤
      (Finset.univ.image colour₀).card *
        (Finset.univ.image colour₁).card *
          (Finset.univ.image colour₂).card := by
  classical
  let lift : A →
      ↥(Finset.univ.image colour₀) ×
        ↥(Finset.univ.image colour₁) ×
          ↥(Finset.univ.image colour₂) :=
    fun a => (⟨colour₀ a, Finset.mem_image.mpr
      ⟨a, Finset.mem_univ a, rfl⟩⟩,
      ⟨colour₁ a, Finset.mem_image.mpr
        ⟨a, Finset.mem_univ a, rfl⟩⟩,
      ⟨colour₂ a, Finset.mem_image.mpr
        ⟨a, Finset.mem_univ a, rfl⟩⟩)
  have hinj : Function.Injective lift := by
    intro a b h
    apply hsep
    exact congrArg (fun p => (p.1.1, p.2.1.1, p.2.2.1)) h
  have hcard := Fintype.card_le_of_injective lift hinj
  simpa only [Fintype.card_prod, Fintype.card_coe,
    mul_assoc] using hcard

/-- From `(n+1)^3+1` jointly distinguished starters, at least one
of three finishers has `n+2` or more projective output classes. -/
theorem guoWilliams_threeFinisher_largeImage
    {C₀ C₁ C₂ : Type*} (n : ℕ)
    (colour₀ : Fin ((n + 1) ^ 3 + 1) → C₀)
    (colour₁ : Fin ((n + 1) ^ 3 + 1) → C₁)
    (colour₂ : Fin ((n + 1) ^ 3 + 1) → C₂)
    (hsep : Function.Injective
      (fun a => (colour₀ a, colour₁ a, colour₂ a))) :
    n + 2 ≤ (Finset.univ.image colour₀).card ∨
      n + 2 ≤ (Finset.univ.image colour₁).card ∨
        n + 2 ≤ (Finset.univ.image colour₂).card := by
  classical
  let c₀ := (Finset.univ.image colour₀).card
  let c₁ := (Finset.univ.image colour₁).card
  let c₂ := (Finset.univ.image colour₂).card
  have hcard := guoWilliams_threeColor_card_bound
    colour₀ colour₁ colour₂ hsep
  have hcard' : (n + 1) ^ 3 + 1 ≤ c₀ * c₁ * c₂ := by
    simpa only [Fintype.card_fin, c₀, c₁, c₂] using hcard
  by_contra hnone
  push Not at hnone
  obtain ⟨h₀, h₁, h₂⟩ := hnone
  have h₀' : c₀ ≤ n + 1 := by omega
  have h₁' : c₁ ≤ n + 1 := by omega
  have h₂' : c₂ ≤ n + 1 := by omega
  have hprod : c₀ * c₁ * c₂ ≤
      (n + 1) * (n + 1) * (n + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul h₀' h₁') h₂'
  have hpow : (n + 1) * (n + 1) * (n + 1) =
      (n + 1) ^ 3 := by ring
  omega

end SymPlGH.Bridge
