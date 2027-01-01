module

public import SymPlGH.Problem.Flat.FlatStarCubeLocalSupport
public import SymPlGH.Problem.MinimalStarCubeSubgroup

/-!
# Subgroup charts for the three sides of a least star cube

Internal star support and minimality make each side a translate
of a subgroup of the ambient character row group.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FlatStarCube

open scoped Classical

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ}
variable {G : Type*} [AddCommGroup G]

/-- The row colours of a side are exactly the labels in a translated
subgroup chart. -/
structure SubgroupSide (coord : Fin q ↪ G) (side : Finset (Fin q)) where
  base : Fin q
  baseIn : base ∈ side
  subgroup : AddSubgroup G
  row : subgroup ↪ Fin q
  translated : ∀ u, coord (row u) = coord base + u.val
  covers : ∀ i, i ∈ side ↔ i ∈ Set.range row

/-- A least nontrivial flat cube has three subgroup sides when the
physical star entries have a flat-cube support cover. -/
theorem exists_subgroupSides [Finite G] (coord : Fin q ↪ G) (column : Fin q → AddChar G ℂ)
    (entry : ∀ i j, H i j = column j (coord i))
    (separates : Function.Injective (fun g j => column j g))
    (hadamard : H.IsHadamard) (period : ℕ) (odd : Odd period) (ambientPeriod : ∀ g : G, period • g = 0)
    (torsion : ∀ i j, H i j ^ period = 1)
    (j₀ : Fin q) (dephased : ∀ i, H i j₀ = 1)
    (cover : FlatStarCube.Covers H)
    (Q : FlatStarCube H) (least : ∀ D : FlatStarCube H, Q.first.card ≤ D.first.card) :
    Nonempty (SubgroupSide coord Q.first) ∧ Nonempty (SubgroupSide coord Q.middle) ∧
      Nonempty (SubgroupSide coord Q.last) := by
  have make (side : Finset (Fin q)) (nonempty : side.Nonempty) (size : side.card = Q.first.card)
      (closed : ∀ a ∈ side, ∀ b ∈ side, ∀ c, universalStar H a b c ≠ 0 → c ∈ side) :
      Nonempty (SubgroupSide coord side) := by
    obtain ⟨base, baseIn⟩ := nonempty
    obtain ⟨L, row, translated, covers⟩ := Q.exists_subgroupSide_of_closed coord column entry separates
      hadamard period odd ambientPeriod torsion j₀ dephased cover least side size closed base baseIn
    exact ⟨⟨base, baseIn, L, row, translated, covers⟩⟩
  exact ⟨make Q.first Q.first_nonempty rfl (fun _ aIn _ bIn _ =>
      Q.first_closed_under_stars coord column entry hadamard period odd torsion aIn bIn),
    make Q.middle Q.middle_nonempty Q.middleCard (fun _ aIn _ bIn _ =>
      Q.middle_closed_under_stars coord column entry hadamard period odd torsion aIn bIn),
    make Q.last Q.last_nonempty Q.lastCard (fun _ aIn _ bIn _ =>
      Q.last_closed_under_stars coord column entry hadamard period odd torsion aIn bIn)⟩

end SymPlGH.TwoSorted.FlatStarCube
