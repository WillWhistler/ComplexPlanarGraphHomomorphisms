module

public import SymPlGH.Paper.Section14PlusDiscFamilySyncEntry

/-!
# The cap of a pairing after the cups placed later (Section 14.10, Lemma 14.47)

A cup placed inside the front of a pairing goes into the disc and into one of the parts beside the pairing; the pairing
stays, its atom at the same path. So an entry of the atom of the pairing stays an entry, at the same path, after the
cups placed inside the front (`DiscInnerE.pairCap_entry`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Paper.Section14Record

variable {W A : Type} {K : Kinds W A} {π : Type} {isDisc : π → Bool}
  {splitAt : ℕ → π → Option (π × π)} {cutAt : ℕ → ℕ → π → Option (π × π)}

local notation "𝓔" => List (List Step × List W × (List Step × ℕ × π))

variable {e : List Step × List W × (List Step × ℕ × π)} {Y : List W} {pp : A} {d : Disc W A} {L R : List W}

/-- An entry at a path that a cup placed at `n` does not move stays an entry. -/
theorem underE_insEL_static {D : Disc W A} {n : ℕ} {Z : List W} {k : List Step × ℕ × π} {E : 𝓔}
    (he : UnderE [] e E)
    (ht : D.insT K n Z (e.1 ++ e.2.2.1) = e.1 ++ e.2.2.1)
    (hi : D.insId K n Z (e.1 ++ e.2.2.1) = none)
    (hc : D.insCut K n Z (e.1 ++ e.2.2.1) = none) :
    UnderE [] e (insEL K isDisc splitAt cutAt D n Z k E) := by
  obtain ⟨e₀, hm, h1, h2, h3⟩ := he
  have hs : insEnt K isDisc splitAt cutAt D n Z e₀ =
      [(e.1 ++ e.2.2.1, e.2.1, [], e.2.2.2)] := by
    by_cases hd : isDisc e.2.2.2.2 = true <;> simp [insEnt, h1, h2, h3, ht, hi, hc, hd]
  refine ⟨(e.1 ++ e.2.2.1, e.2.1, [], e.2.2.2), ?_, by simp, rfl, rfl⟩
  exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨e₀, hm, by rw [hs]; exact List.mem_cons_self⟩)

/-- **The entries of the atom of a pairing stay** after cups placed inside its front, the disc staying a pairing. -/
theorem DiscInnerE.pairCap_entry {E₀ : 𝓔} (he : UnderE [] e E₀)
    (hq : e.1 ++ e.2.2.1 = [Step.compR, Step.tens_r, Step.tens_l]) :
    ∀ {D : Disc W A} {E : 𝓔} {σ : ℕ → ℕ},
      DiscInnerE K isDisc splitAt cutAt (.pairing d L Y R pp) E₀ D E σ →
      (∃ b L' R', D = .pairing b L' Y R' pp) ∧ UnderE [] e E
  | _, _, _, .refl _ _ => ⟨⟨_, L, R, rfl⟩, he⟩
  | _, _, _, .cup n Z k h _ h₀ hn _ => by
    obtain ⟨⟨b, L', R', rfl⟩, hb⟩ := DiscInnerE.pairCap_entry he hq h
    have h₁ := Nat.not_le.mpr hn
    by_cases h₂ : n ≤ L'.length
    · refine ⟨⟨_, _, _, by rw [Disc.insertCup, if_neg h₀, if_neg h₁, if_pos h₂]⟩, underE_insEL_static hb ?_ ?_ ?_⟩ <;>
        simp [hq, Disc.insT, Disc.insId, Disc.insCut, h₀, h₁, h₂]
    · refine ⟨⟨_, _, _, by rw [Disc.insertCup, if_neg h₀, if_neg h₁, if_neg h₂]⟩, underE_insEL_static hb ?_ ?_ ?_⟩ <;>
        simp [hq, Disc.insT, Disc.insId, Disc.insCut, h₀, h₁, h₂]

end SymPlGH.Paper.Section14Composite
