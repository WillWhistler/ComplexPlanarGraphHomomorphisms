module

public import SymPlGH.Paper.Example.Euler
public import SymPlGH.Paper.Example.Planarity

/-!
# The Euler reduction never gets stuck

On a plane bipartite multigraph with all degrees even, one of the three rules
always applies until the graph is empty: delete a parallel pair if there is
one, else an isolated vertex if there is one; otherwise Euler's formula gives a
vertex of degree below four, hence of degree two. Each rule keeps the graph
plane and bipartite with even degrees, and lowers the number of vertices plus
edge occurrences.
-/

@[expose] public section

namespace SymPlGH.Paper.Example

open PlanarCounting.Statement

theorem card_ne_add_one {α : Type} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card {x : α // x ≠ a} + 1 = Fintype.card α := by
  rw [Fintype.card_subtype, Finset.filter_ne' Finset.univ a,
    Finset.card_erase_add_one (Finset.mem_univ a), Finset.card_univ]

theorem card_ne_and_ne_add_two {α : Type} [Fintype α] [DecidableEq α] {a b : α}
    (h : a ≠ b) : Fintype.card {x : α // x ≠ a ∧ x ≠ b} + 2 = Fintype.card α := by
  have hset : (Finset.univ.filter fun x : α => x ≠ a ∧ x ≠ b) =
      (Finset.univ.erase a).erase b := by
    ext x
    simp [and_comm]
  have h1 := Finset.card_erase_add_one (Finset.mem_univ a)
  have h2 := Finset.card_erase_add_one (s := Finset.univ.erase a)
    (Finset.mem_erase.mpr ⟨h.symm, Finset.mem_univ b⟩)
  rw [Fintype.card_subtype, hset, Finset.card_univ] at *
  omega

variable {V E : Type}

theorem exists_eulerReduction_of_card_le (n : ℕ) :
    ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (G : MultiGraph V E) (side : V → Bool),
      Fintype.card V + Fintype.card E ≤ n → G.IsPlane → G.ProperSide side →
      (∀ v, Even (degree G v)) → ∃ r c, EulerReduction G r c := by
  induction n with
  | zero =>
    intro V E _ _ _ _ G side hcard _ _ _
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp (by omega)
    exact ⟨0, 0, .empty G this⟩
  | succ n ih =>
    intro V E _ _ _ _ G side hcard hplane hside heven
    by_cases hV : IsEmpty V
    · exact ⟨0, 0, .empty G hV⟩
    by_cases hpar : ∃ e f, e ≠ f ∧ Joins G f (G.src e) (G.dst e)
    · obtain ⟨e, f, hef, hsame⟩ := hpar
      have hcardE := card_ne_and_ne_add_two hef
      obtain ⟨r, c, h⟩ := ih (deleteTwo G e f) side (by omega)
        (isPlane_deleteTwo hplane e f) (fun x => hside x.1) (fun w => by
          have h := heven w
          rw [degree_deleteTwo G hef hsame w] at h
          exact (Nat.even_add.mp h).mpr (even_two_mul _))
      exact ⟨r, c, .parallel G e f hef hsame h⟩
    by_cases hiso : ∃ z, degree G z = 0
    · obtain ⟨z, hz⟩ := hiso
      have hz' := (degree_eq_zero_iff G z).mp hz
      have hcardV := card_ne_add_one z
      obtain ⟨r, c, h⟩ := ih (deleteVertex G z hz') (fun x => side x.1) (by omega)
        (isPlane_deleteVertex hplane z hz') (fun e => hside e) (fun w => by
          rw [degree_deleteVertex]
          exact heven w.1)
      exact ⟨r, c + 1, .isolated G z hz' h⟩
    push Not at hpar hiso
    have : Nonempty V := not_isEmpty_iff.mp hV
    have hdeg : ∀ v, 2 ≤ degree G v := by
      intro v
      obtain ⟨k, hk⟩ := heven v
      have := hiso v
      omega
    obtain ⟨z, hz⟩ := exists_degree_lt_four hplane hside
      (fun e f hef => hpar e f hef) hdeg
    have hz2 : degree G z = 2 := by
      obtain ⟨k, hk⟩ := heven z
      have := hdeg z
      omega
    obtain ⟨u, v, e₁, e₂, h₁, h₂, hinc, hu, hv, huv⟩ :=
      exists_degreeTwo_data hside (fun e f hef => hpar e f hef) hz2
    have he := edges_ne_of_joins h₁ h₂ hu hv huv
    have hcardV := card_ne_and_ne_add_two (Ne.symm hv)
    have hcardE := card_ne_and_ne_add_two he
    obtain ⟨r, c, h⟩ := ih (mergeAt G hinc hu huv) (fun x => side x.1) (by omega)
      (isPlane_mergeAt hplane h₁ h₂ hinc hu hv huv)
      (properSide_mergeAt hside h₁ h₂ hinc hu huv) (fun w => by
        have hw := degree_mergeAt G h₁ h₂ hinc hu hv huv w
        by_cases hwu : w.1 = u
        · rw [ite_eq_left hwu, ite_eq_left hwu] at hw
          have h1 := heven w.1
          have h2 := heven v
          obtain ⟨a, ha⟩ := h1
          obtain ⟨b, hb⟩ := h2
          exact ⟨a + b - 1, by have := hdeg v; omega⟩
        · rw [ite_eq_right hwu, ite_eq_right hwu, add_zero, add_zero] at hw
          rw [hw]
          exact heven w.1)
    exact ⟨r + 1, c, .degreeTwo G z u v e₁ e₂ h₁ h₂ hinc hu hv huv h⟩

/-- On a finite plane bipartite multigraph with all degrees even, the Euler
reduction can be run to the empty graph. -/
theorem exists_eulerReduction [Fintype V] [DecidableEq V] [Fintype E]
    {G : MultiGraph V E} (hplane : G.IsPlane) (hbip : Bipartite G)
    (heven : ∀ v, Even (degree G v)) : ∃ r c, EulerReduction G r c := by
  classical
  obtain ⟨side, hside⟩ := hbip
  exact exists_eulerReduction_of_card_le _ G side le_rfl hplane hside heven

end SymPlGH.Paper.Example
