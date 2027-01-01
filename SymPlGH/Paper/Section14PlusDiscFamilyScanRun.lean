module

public import SymPlGH.Paper.Section14PlusDiscFamilyScanRules

/-! Inserting a cup by descending a single path through the prefix encoding (Lemma 14.36). -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (PB RB)
open SymPlGH.Record.Direct.CoreProg (wordLens word_length)


open SymPlGH.Paper.Section14Composite
variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)


variable (X : List SItem)

set_option maxHeartbeats 1200000 in
mutual
/-- A complete descent in a symbolic disc. -/
theorem cupWrite_disc : ∀ (d : SDisc P) (n : ℕ),
    CupWrites Cat ws X n (Disc.stoks Cat ws d) (Disc.stoks Cat ws (sInsertCup Cat ws d n X))
  | .local p lam b, n => by
    by_cases h : n = 0 ∨ sFrontLen Cat ws (.local p lam b) ≤ n
    · exact cupWrite_boundary Cat ws X _ _ h
    have ⟨h₀,h₁⟩ := not_or.mp h
    rw [sInsertCup, ite_eq_right h₀, ite_eq_right h₁]
    cases lam with
    | none =>
      change ¬ (sBodyFrontLen Cat ws b ≤ n) at h₁
      rw [Disc.stoks, Disc.stoks, sBodyInsertCup_frontLen]
      apply cupWrite_cons (cupWrite_body b n)
      intro u
      simp [cupEdit, cupInterior, h₀, h₁]
    | some l =>
      change ¬ (sBodyFrontLen Cat ws b ≤ n) at h₁
      rw [Disc.stoks, Disc.stoks, sBodyInsertCup_frontLen]
      apply cupWrite_skip (cupWrite_body b n) (Term.stoks l)
      intro u
      simp [cupEdit, cupInterior, h₀, h₁, takeDTrees_term]
  | .wrap p Y chi d, n => by
    by_cases h : n = 0 ∨ sFrontLen Cat ws (.wrap p Y chi d) ≤ n
    · exact cupWrite_boundary Cat ws X _ _ h
    have ⟨h₀,h₁⟩ := not_or.mp h
    have hl := sInsertCup_frontLen Cat ws (.wrap p Y chi d) n X
    rw [sInsertCup, ite_eq_right h₀, ite_eq_right h₁] at hl ⊢
    rw [Disc.stoks, Disc.stoks, hl]
    apply cupWrite_skip (cupWrite_disc d (n - sWLen Cat ws Y)) (Term.stoks chi)
    intro u
    simp [cupEdit, cupInterior, h₀, h₁, takeDTrees_term]
  | .bend Y, n => by
    by_cases h : n = 0 ∨ sFrontLen Cat ws (.bend Y) ≤ n
    · exact cupWrite_boundary Cat ws X _ _ h
    have ⟨h₀,h₁⟩ := not_or.mp h
    have hl := sInsertCup_frontLen Cat ws (.bend Y) n X
    rw [sInsertCup, ite_eq_right h₀, ite_eq_right h₁] at hl ⊢
    rw [Disc.stoks, Disc.stoks, hl]
    apply cupWrite_done
    intro u
    simp [cupEdit, cupInterior, h₀, h₁, Term.stoks, Disc.stoks, cupBendTok,
      show sFrontLen Cat ws (.bend X) = 2 * sWLen Cat ws X by rw [sFrontLen, two_mul]]

  | .pairing d L Y R pp, n => by
    by_cases h : n = 0 ∨ sFrontLen Cat ws (.pairing d L Y R pp) ≤ n
    · exact cupWrite_boundary Cat ws X _ _ h
    have ⟨h₀,h₁⟩ := not_or.mp h
    rw [sInsertCup, ite_eq_right h₀, ite_eq_right h₁]
    change ¬ (sWLen Cat ws L + sWLen Cat ws R ≤ n) at h₁
    split
    · rename_i hl
      rw [Disc.stoks, Disc.stoks, sInsertCup_port]
      apply cupWrite_cons (cupWrite_disc d n)
      intro u
      simp [cupEdit, cupInterior, h₀, h₁, hl, cupReplace]
    · rename_i hl
      rw [Disc.stoks, Disc.stoks, sInsertCup_port]
      apply cupWrite_cons (cupWrite_disc d (n + 2 * sWLen Cat ws Y))
      intro u
      simp [cupEdit, cupInterior, h₀, h₁, hl, cupReplace]
  | .bendFront p d Y, n => by
    by_cases h : n = 0 ∨ sFrontLen Cat ws (.bendFront p d Y) ≤ n
    · exact cupWrite_boundary Cat ws X _ _ h
    have ⟨h₀,h₁⟩ := not_or.mp h
    have hl := sInsertCup_frontLen Cat ws (.bendFront p d Y) n X
    rw [sInsertCup, ite_eq_right h₀, ite_eq_right h₁] at hl ⊢
    rw [Disc.stoks, Disc.stoks, hl]
    apply cupWrite_cons (cupWrite_disc d n)
    intro u
    simp [cupEdit, cupInterior, h₀, h₁]

/-- A complete descent in a body. -/
theorem cupWrite_body : ∀ (r : SBody P) (n : ℕ),
    CupWrites Cat ws X n (Body.stoks Cat ws r) (Body.stoks Cat ws (sBodyInsertCup Cat ws r n X))
  | .nil, n => by
    rw [sBodyInsertCup, Body.stoks]
    apply cupWrite_done
    intro u
    simp [cupEdit, cupBodyEdit, cupBlank, cupBendTok, Disc.stoks, Body.stoks, sFrontLen, two_mul]
  | .disc d r, n => by
    rw [sBodyInsertCup]
    split
    · rename_i hn
      rw [Body.stoks, Body.stoks]
      apply cupWrite_cons (CupWrites.more Cat ws X (cupWrite_disc d n) (Body.stoks Cat ws r))
      intro u
      simp only [cupEdit, cupBodyEdit, List.append_assoc, cup_disc_head, hn, ↓reduceIte]
      rfl
    · rename_i hn
      rw [Body.stoks, Body.stoks]
      apply cupWrite_skip (cupWrite_body r (n - sFrontLen Cat ws d)) (Disc.stoks Cat ws d)
      intro u
      simp only [cupEdit, cupBodyEdit, cup_disc_head, takeDTrees_disc, hn, ↓reduceIte]
      rfl
  | .leg w r, n => by
    rw [sBodyInsertCup]
    split
    · rename_i hn
      rw [Body.stoks]
      apply cupWrite_done
      intro u
      simp only [cupEdit, cupBodyEdit, cup_body_head, show [w].getD 0 [] = w from rfl, hn, ↓reduceIte, Disc.stoks, Body.stoks, cupBendTok,
        sFrontLen, two_mul, List.cons_append, List.nil_append]
      rfl
    · rename_i hn
      rw [Body.stoks, Body.stoks]
      apply cupWrite_cons (cupWrite_body r (n - sWLen Cat ws w))
      intro u
      simp only [cupEdit, cupBodyEdit, cup_body_head, show [w].getD 0 [] = w from rfl, hn, ↓reduceIte]
      rfl
end

/-- The input list itself clocks a complete traversal. -/
theorem cupTick_inserts (Cat : PlusCatalogue P) (ws : WordProgram) (d : SDisc P) (n : ℕ) (X : List SItem) :
    (cupTick Cat ws X)^[(Disc.stoks Cat ws d).length] ([], Disc.stoks Cat ws d, n) =
      (Disc.stoks Cat ws (sInsertCup Cat ws d n X), [], 0) := by
  simpa only [List.append_nil, List.nil_append] using cupWrite_disc Cat ws X d n [] [] _ le_rfl


end SymPlGH.Paper.Section14Record
