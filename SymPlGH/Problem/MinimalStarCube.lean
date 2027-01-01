module

public import SymPlGH.Problem.Flat.FlatStarCube

/-!
# Minimal flat star cubes

A least nontrivial cube has saturated internal stars on a side
closed under stars. A second nontrivial cube in that side would
give two disjoint sides of at least the same size.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped BigOperators Classical

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ}

namespace FlatStarCube

/-- Every nonzero nonsaturated entry is in a nontrivial flat cube. -/
def Covers (H : Matrix (Fin q) (Fin q) ℂ) : Prop :=
  ∀ a b c, universalStar H a b c ≠ 0 → ‖universalStar H a b c‖ ≠ 1 →
    ∃ Q : FlatStarCube H, a ∈ Q.first ∧ b ∈ Q.middle ∧ c ∈ Q.last

private theorem exists_live_star_entry
    (hadamard : H.IsHadamard) (period : ℕ) (positive : 0 < period)
    (torsion : ∀ i j, H i j ^ period = 1) (a b : Fin q) :
    ∃ c, universalStar H a b c ≠ 0 := by
  by_contra! allZero
  have total := sum_norm_sq_universalStar_last H hadamard period positive torsion a b
  simp [allZero] at total

/-- A nonmonomial row produces a least nontrivial cube when the
nonzero nonsaturated entries have a flat cube cover. -/
theorem exists_least_of_unsaturated_row
    (hadamard : H.IsHadamard) (period : ℕ) (positive : 0 < period)
    (torsion : ∀ i j, H i j ^ period = 1) (cover : Covers H)
    (unsaturated : ∃ a b, ∀ c, ‖universalStar H a b c‖ ≠ 1) :
    ∃ Q : FlatStarCube H, ∀ D : FlatStarCube H, Q.first.card ≤ D.first.card := by
  obtain ⟨a, b, noUnit⟩ := unsaturated
  obtain ⟨c, live⟩ := exists_live_star_entry hadamard period positive torsion a b
  obtain ⟨D, _, _, _⟩ := cover a b c live (noUnit c)
  have widths : ∃ n, ∃ Q : FlatStarCube H, Q.first.card = n := ⟨D.first.card, D, rfl⟩
  obtain ⟨Q, size⟩ := Nat.find_spec widths
  exact ⟨Q, fun D => size ▸ Nat.find_min' widths ⟨D, rfl⟩⟩

/-- A cube-sized set that contains all outputs of its internal stars
has a unit-modulus output for every pair of internal colours. -/
theorem saturated_on_closed_side
    (hadamard : H.IsHadamard) (period : ℕ) (odd : Odd period)
    (torsion : ∀ i j, H i j ^ period = 1) (cover : Covers H)
    (Q : FlatStarCube H) (least : ∀ D : FlatStarCube H, Q.first.card ≤ D.first.card)
    (side : Finset (Fin q)) (size : side.card = Q.first.card)
    (closed : ∀ a ∈ side, ∀ b ∈ side, ∀ c, universalStar H a b c ≠ 0 → c ∈ side)
    (a : Fin q) (aIn : a ∈ side) (b : Fin q) (bIn : b ∈ side) :
    ∃ c ∈ side, ‖universalStar H a b c‖ = 1 := by
  by_contra! noUnit
  obtain ⟨c, live⟩ := exists_live_star_entry hadamard period odd.pos torsion a b
  have cIn := closed a aIn b bIn c live
  obtain ⟨D, first, middle, last⟩ := cover a b c live (noUnit c cIn)
  have lastSubset : D.last ⊆ side := fun d dIn => closed a aIn b bIn d (D.live first middle dIn)
  have firstSubset : D.first ⊆ side := by
    intro d dIn
    apply closed c cIn b bIn d
    rw [universalStar_swap_outer H c b d]
    exact D.live dIn middle last
  have unionSize := Finset.card_le_card (Finset.union_subset firstSubset lastSubset)
  rw [Finset.card_union_of_disjoint (D.disjoint_first_last hadamard period odd torsion),
    D.lastCard, size] at unionSize
  have minimum := least D
  have nontrivial := D.nontrivial
  omega

end FlatStarCube

end SymPlGH.TwoSorted
