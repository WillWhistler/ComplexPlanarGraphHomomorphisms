module

public import SymPlGH.Paper.Section14PlusDiscFamilyPlace

/-! Ports and token counts for nested cup insertions in a symbolic disc. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct SymPlGH.NativeOwner

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- Inserting a cup changes the front but preserves the symbolic port. -/
theorem sInsertCup_port : ∀ (d : SDisc P) (n : ℕ) (X : List SItem),
    (sInsertCup Cat ws d n X).port = d.port
  | .local _ _ _, _, _ => by rw [sInsertCup]; split_ifs <;> rfl
  | .wrap _ _ _ _, _, _ => by rw [sInsertCup]; split_ifs <;> rfl
  | .bend _, _, _ => by rw [sInsertCup]; split_ifs <;> rfl
  | .pairing d _ _ _ _, _, X => by
      rw [sInsertCup]
      split_ifs
      · rfl
      · rfl
      · exact sInsertCup_port d _ X
      · exact sInsertCup_port d _ X
  | .bendFront _ _ _, _, _ => by rw [sInsertCup]; split_ifs <;> rfl

mutual
/-- At a boundary one cup adds a local disc, two body steps, a bend and a terminator. -/
theorem sInsertCup_count : ∀ (d : SDisc P) (n : ℕ) (X : List SItem),
    (Disc.stoks Cat ws (sInsertCup Cat ws d n X)).length ≤ (Disc.stoks Cat ws d).length + 5
  | .local p lam b, n, X => by
      have ih := sBodyInsertCup_count b n X
      cases lam <;> rw [sInsertCup] <;> split_ifs <;>
        simp only [Disc.stoks, Body.stoks, List.length_cons, List.length_append, List.length_nil] <;> omega
  | .wrap p Y chi d, n, X => by
      have ih := sInsertCup_count d (n - sWLen Cat ws Y) X
      rw [sInsertCup]
      split_ifs <;> simp only [Disc.stoks, Body.stoks, List.length_cons, List.length_append, List.length_nil] <;> omega
  | .bend Y, n, X => by
      rw [sInsertCup]
      split_ifs <;> simp only [Disc.stoks, Body.stoks, Term.stoks, List.length_cons, List.length_append,
        List.length_nil] <;> omega
  | .pairing d L Y R pp, n, X => by
      have ih₁ := sInsertCup_count d n X
      have ih₂ := sInsertCup_count d (n + 2 * sWLen Cat ws Y) X
      rw [sInsertCup]
      split_ifs <;> simp only [Disc.stoks, Body.stoks, List.length_cons, List.length_append, List.length_nil] <;> omega
  | .bendFront q d Y, n, X => by
      have ih := sInsertCup_count d n X
      rw [sInsertCup]
      split_ifs <;> simp only [Disc.stoks, Body.stoks, List.length_cons, List.length_append, List.length_nil] <;> omega

theorem sBodyInsertCup_count : ∀ (b : SBody P) (n : ℕ) (X : List SItem),
    (Body.stoks Cat ws (sBodyInsertCup Cat ws b n X)).length ≤ (Body.stoks Cat ws b).length + 5
  | .nil, _, _ => by simp [sBodyInsertCup, Disc.stoks, Body.stoks]
  | .disc d r, n, X => by
      have ih₁ := sInsertCup_count d n X
      have ih₂ := sBodyInsertCup_count r (n - sFrontLen Cat ws d) X
      rw [sBodyInsertCup]
      split_ifs <;> simp only [Body.stoks, List.length_cons, List.length_append] <;> omega
  | .leg w r, n, X => by
      have ih := sBodyInsertCup_count r (n - sWLen Cat ws w) X
      rw [sBodyInsertCup]
      split_ifs <;> simp only [Body.stoks, Disc.stoks, List.length_cons, List.length_append, List.length_nil] <;> omega
end

/-- The overhead for a list of nested cups is at most five tokens per block. -/
theorem sInsertCups_count (d : SDisc P) (n : ℕ) (Xs : List (List SItem)) :
    (Disc.stoks Cat ws (sInsertCups Cat ws d n Xs)).length ≤ (Disc.stoks Cat ws d).length + 5 * Xs.length := by
  induction Xs generalizing d n with
  | nil => simp [sInsertCups]
  | cons X Xs ih =>
    rw [sInsertCups, List.length_cons]
    refine (ih _ _).trans ?_
    have h := sInsertCup_count Cat ws d n X
    omega


end SymPlGH.Paper.Section14Record
