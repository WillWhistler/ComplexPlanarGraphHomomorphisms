module

public import SymPlGH.Core.Physical.PhysicalExchangeRepresentation

/-!
# The placed exchange read on the first wire and on the rest

Section 13: crossings extend to words by cabling, and interchanging disjoint crossings, the braid relations
and inverse cancellations give the permutation laws.

The exchange `R` placed on the wires `j, j + 1` of `n + 1` wires, read in entries: on the wires `0, 1` it is
`R` on the first two wires with the identity on the others (`placedExchange_zero_apply`); on the wires
`j + 1, j + 2` it is the identity on the first wire with the exchange placed on `j, j + 1` of the others
(`placedExchange_succ_apply`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical

variable {C K : Type*} [Fintype C] [DecidableEq C] [CommSemiring K]

/-- The adjacent wire ports start at `j`. -/
theorem adjacentWirePorts_val {n : ℕ} (j : Fin n) (p : Fin 2) : ((adjacentWirePorts j p : Fin (n + 1)) : ℕ) = j + p :=
  rfl

/-- The exchange placed at a later position is zero unless the first letters agree, and otherwise
    is the exchange placed one position earlier on the tails. -/
theorem placedExchange_succ_apply {n : ℕ} (R : Matrix (Fin 2 → C) (Fin 2 → C) K) (j : Fin n)
    (a b : Fin (n + 2) → C) :
    placedExchange R j.succ a b = if a 0 = b 0 then placedExchange R j (Fin.tail a) (Fin.tail b) else 0 := by
  unfold placedExchange
  rw [localizeMatrix_apply, localizeMatrix_apply]
  have hpt : ∀ p : Fin 2, adjacentWirePorts j.succ p = (adjacentWirePorts j p).succ := fun p => by
    ext
    rw [adjacentWirePorts_val, Fin.val_succ, Fin.val_succ, adjacentWirePorts_val]
    omega
  have hport : ∀ c : Fin (n + 2) → C, c ∘ adjacentWirePorts j.succ = Fin.tail c ∘ adjacentWirePorts j := by
    intro c
    funext p
    simp only [Function.comp_apply, Fin.tail, hpt]
  have hoff : EqualOffPorts (adjacentWirePorts j.succ) a b ↔
      a 0 = b 0 ∧ EqualOffPorts (adjacentWirePorts j) (Fin.tail a) (Fin.tail b) := by
    constructor
    · intro h
      refine ⟨h 0 ?_, fun k hk => h k.succ ?_⟩
      · rintro ⟨p, hp⟩
        rw [hpt] at hp
        exact Fin.succ_ne_zero _ hp
      · rintro ⟨p, hp⟩
        rw [hpt] at hp
        exact hk ⟨p, Fin.succ_injective _ hp⟩
    · rintro ⟨h0, h⟩ k hk
      refine Fin.cases (fun _ => h0) (fun k hk => h k ?_) k hk
      rintro ⟨p, hp⟩
      exact hk ⟨p, by rw [hpt, hp]⟩
  rw [hport, hport]
  by_cases h0 : a 0 = b 0
  · simp only [h0, true_and, ite_true, hoff]
  · simp [hoff, h0]

/-- The exchange placed at the first position is `R` on the first two letters when the remaining
    letters agree, and zero otherwise. -/
theorem placedExchange_zero_apply {n : ℕ} (R : Matrix (Fin 2 → C) (Fin 2 → C) K) (a b : Fin (n + 2) → C) :
    placedExchange R (0 : Fin (n + 1)) a b =
      if (∀ j : Fin n, a j.succ.succ = b j.succ.succ) then R ![a 0, a 1] ![b 0, b 1] else 0 := by
  unfold placedExchange
  rw [localizeMatrix_apply]
  have hport : ∀ c : Fin (n + 2) → C, c ∘ adjacentWirePorts (0 : Fin (n + 1)) = ![c 0, c 1] := by
    intro c
    funext p
    fin_cases p <;> rfl
  have hoff : EqualOffPorts (adjacentWirePorts (0 : Fin (n + 1))) a b ↔ ∀ j : Fin n, a j.succ.succ = b j.succ.succ := by
    constructor
    · intro h j
      refine h _ ?_
      rintro ⟨p, hp⟩
      have e1 : ((adjacentWirePorts (0 : Fin (n + 1)) p : Fin (n + 2)) : ℕ) = p := by
        rw [adjacentWirePorts_val]; simp
      have e2 : ((j.succ.succ : Fin (n + 2)) : ℕ) = j + 2 := by simp
      have e3 := congrArg Fin.val hp
      rw [e1, e2] at e3
      have := p.isLt
      omega
    · intro h k hk
      refine Fin.cases ?_ (fun k hk => Fin.cases ?_ (fun j _ => h j) k hk) k hk
      · exact fun hk => absurd ⟨0, rfl⟩ hk
      · exact fun hk => absurd ⟨1, rfl⟩ hk
  rw [hport, hport]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hoff.mp h1) h2
  · exact absurd (hoff.mpr h2) h1
  · rfl

end SymPlGH.CopyPartition
