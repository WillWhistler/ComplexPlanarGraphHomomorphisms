module

public import SymPlGH.Paper.Example.Defs

/-!
# Basic facts on the degree-two elimination

The two edge occurrences at `z` are distinct, they avoid every other edge
occurrence's endpoints, and the neighbours `u`, `v` lie on the shore opposite
to `z`, so identifying them keeps the shore assignment proper.
-/

@[expose] public section

namespace SymPlGH.Paper.Example

open PlanarCounting.Statement

variable {V E : Type} {G : MultiGraph V E} {z u v : V} {e₁ e₂ : E}

theorem edges_ne_of_joins (h₁ : Joins G e₁ z u) (h₂ : Joins G e₂ z v)
    (hu : u ≠ z) (hv : v ≠ z) (huv : u ≠ v) : e₁ ≠ e₂ := by
  rintro rfl
  rcases h₁ with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases h₂ with ⟨a2, b2⟩ | ⟨a2, b2⟩
  · exact huv (b1.symm.trans b2)
  · exact hv (a2.symm.trans a1)
  · exact hu (a1.symm.trans a2)
  · exact huv (a1.symm.trans a2)

theorem src_ne_of_mergeAt (hinc : ∀ e, (G.src e = z ∨ G.dst e = z) → e = e₁ ∨ e = e₂)
    (x : {e : E // e ≠ e₁ ∧ e ≠ e₂}) : G.src x.1 ≠ z :=
  fun h => (hinc x.1 (Or.inl h)).elim x.2.1 x.2.2

theorem dst_ne_of_mergeAt (hinc : ∀ e, (G.src e = z ∨ G.dst e = z) → e = e₁ ∨ e = e₂)
    (x : {e : E // e ≠ e₁ ∧ e ≠ e₂}) : G.dst x.1 ≠ z :=
  fun h => (hinc x.1 (Or.inr h)).elim x.2.1 x.2.2

theorem side_ne_of_joins {side : V → Bool} (hside : G.ProperSide side) {e : E}
    (h : Joins G e z u) : side u ≠ side z := by
  have := hside e
  rcases h with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rw [a1, b1] at this
  · exact this.symm
  · exact this

/-- The two neighbours of `z` lie on one shore. -/
theorem side_eq_of_joins {side : V → Bool} (hside : G.ProperSide side)
    (h₁ : Joins G e₁ z u) (h₂ : Joins G e₂ z v) : side u = side v := by
  have hsu := side_ne_of_joins hside h₁
  have hsv := side_ne_of_joins hside h₂
  revert hsu hsv
  cases side u <;> cases side v <;> cases side z <;> simp

theorem side_mergeVertex {side : V → Bool} (hsuv : side u = side v) (hu : u ≠ z)
    (huv : u ≠ v) (y : V) (hy : y ≠ z) : side (mergeVertex hu huv y hy).1 = side y := by
  unfold mergeVertex
  split_ifs with h
  · rw [h]; exact hsuv
  · rfl

/-- The shore assignment survives the degree-two elimination. -/
theorem properSide_mergeAt {side : V → Bool} (hside : G.ProperSide side)
    (h₁ : Joins G e₁ z u) (h₂ : Joins G e₂ z v)
    (hinc : ∀ e, (G.src e = z ∨ G.dst e = z) → e = e₁ ∨ e = e₂)
    (hu : u ≠ z) (huv : u ≠ v) :
    (mergeAt G hinc hu huv).ProperSide fun x => side x.1 := by
  intro x
  have hs := src_ne_of_mergeAt hinc x
  have hd := dst_ne_of_mergeAt hinc x
  have hsuv := side_eq_of_joins hside h₁ h₂
  change side (mergeVertex hu huv _ hs).1 ≠ side (mergeVertex hu huv _ hd).1
  rw [side_mergeVertex hsuv, side_mergeVertex hsuv]
  exact hside x.1

end SymPlGH.Paper.Example
