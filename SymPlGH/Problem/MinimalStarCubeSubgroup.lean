module

public import SymPlGH.Problem.MinimalStarCube

/-!
# Subgroup rows of a minimal star cube

A saturated star gives the reflected row exactly at a dephased
column. On a closed side of a least nontrivial cube, the translated
row labels therefore form a subgroup.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ}
variable {G : Type*} [AddCommGroup G]

/-- An internal saturated star on every pair of colours gives an
exact subgroup parametrization of the side. -/
theorem exists_subgroupRows_of_saturated_star_side
    (coord : Fin q ↪ G) (column : Fin q → AddChar G ℂ)
    (entry : ∀ i j, H i j = column j (coord i))
    (separates : Function.Injective (fun g j => column j g))
    (period : ℕ) (odd : Odd period) (ambientPeriod : ∀ g : G, period • g = 0)
    (torsion : ∀ i j, H i j ^ period = 1)
    (j₀ : Fin q) (dephased : ∀ i, H i j₀ = 1)
    (side : Finset (Fin q)) (base : Fin q) (baseIn : base ∈ side)
    (saturated : ∀ a ∈ side, ∀ b ∈ side, ∃ c ∈ side, ‖universalStar H a b c‖ = 1) :
    ∃ (L : AddSubgroup G) (rows : L ↪ Fin q),
      (∀ u, coord (rows u) = coord base + u.val) ∧
      (∀ i, i ∈ side ↔ i ∈ Set.range rows) := by
  let labels : Set G := {g | ∃ i ∈ side, coord i = coord base + g}
  have reflects (x : G) (xIn : x ∈ labels) (y : G) (yIn : y ∈ labels) :
      2 • y - x ∈ labels := by
    obtain ⟨a, aIn, xRead⟩ := xIn
    obtain ⟨b, bIn, yRead⟩ := yIn
    obtain ⟨c, cIn, unit⟩ := saturated a aIn b bIn
    have reflected : coord c = 2 • coord b - coord a := by
      apply separates
      funext j
      change column j (coord c) = column j (2 • coord b - coord a)
      rw [AddChar.map_sub_eq_div, AddChar.map_nsmul_eq_pow, ← entry c j, ← entry b j, ← entry a j]
      exact reflectedRow_of_universalStar_norm_eq_one H period odd.pos torsion j₀ dephased a b c unit j
    refine ⟨c, cIn, ?_⟩
    rw [reflected, xRead, yRead, nsmul_add]
    abel
  obtain ⟨L, carrier⟩ := exists_addSubgroup_of_oddPeriod_reflections labels
    ⟨base, baseIn, (add_zero _).symm⟩ odd (fun g _ => ambientPeriod g) reflects
  let offset (i : {i // i ∈ side}) : L := ⟨coord i.val - coord base, by
    change coord i.val - coord base ∈ (L : Set G)
    rw [carrier]
    exact ⟨i.val, i.property, by abel⟩⟩
  have offsetInjective : Function.Injective offset := by
    intro x y eq
    apply Subtype.ext
    apply coord.injective
    have subtract := congrArg (fun u : L => u.val) eq
    change coord x.val - coord base = coord y.val - coord base at subtract
    exact (sub_left_inj).mp subtract
  have offsetSurjective : Function.Surjective offset := by
    intro u
    have inside : u.val ∈ labels := by rw [← carrier]; exact u.property
    obtain ⟨j, jIn, read⟩ := inside
    refine ⟨⟨j, jIn⟩, Subtype.ext ?_⟩
    change coord j - coord base = u.val
    rw [read]
    abel
  let e := Equiv.ofBijective offset ⟨offsetInjective, offsetSurjective⟩
  let rows : L ↪ Fin q := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨L, rows, ?_, ?_⟩
  · intro u
    have offsetValue := congrArg (fun g : L => g.val) (e.apply_symm_apply u)
    change coord (rows u) - coord base = u.val at offsetValue
    exact ((sub_eq_iff_eq_add).mp offsetValue).trans (add_comm _ _)
  · intro i
    constructor
    · intro iIn
      refine ⟨e ⟨i, iIn⟩, ?_⟩
      change (e.symm (e ⟨i, iIn⟩)).val = i
      rw [Equiv.symm_apply_apply]
    · rintro ⟨u, rfl⟩
      exact (e.symm u).property

/-- A side of a least nontrivial cube gives subgroup rows once it
contains every output of its internal stars. -/
theorem FlatStarCube.exists_subgroupSide_of_closed
    (coord : Fin q ↪ G) (column : Fin q → AddChar G ℂ)
    (entry : ∀ i j, H i j = column j (coord i))
    (separates : Function.Injective (fun g j => column j g))
    (hadamard : H.IsHadamard) (period : ℕ) (odd : Odd period) (ambientPeriod : ∀ g : G, period • g = 0)
    (torsion : ∀ i j, H i j ^ period = 1)
    (j₀ : Fin q) (dephased : ∀ i, H i j₀ = 1)
    (cover : FlatStarCube.Covers H)
    (Q : FlatStarCube H) (least : ∀ D : FlatStarCube H, Q.first.card ≤ D.first.card)
    (side : Finset (Fin q)) (size : side.card = Q.first.card)
    (closed : ∀ a ∈ side, ∀ b ∈ side, ∀ c, universalStar H a b c ≠ 0 → c ∈ side)
    (base : Fin q) (baseIn : base ∈ side) :
    ∃ (L : AddSubgroup G) (rows : L ↪ Fin q),
      (∀ u, coord (rows u) = coord base + u.val) ∧
      (∀ i, i ∈ side ↔ i ∈ Set.range rows) :=
  exists_subgroupRows_of_saturated_star_side coord column entry separates period odd ambientPeriod torsion
    j₀ dephased side base baseIn (Q.saturated_on_closed_side hadamard period odd torsion cover least side size closed)

end SymPlGH.TwoSorted
