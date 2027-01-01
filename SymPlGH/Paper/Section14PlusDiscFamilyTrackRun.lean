module

public import SymPlGH.Paper.Section14PlusDiscFamilyTrackRules

/-! Tracing the displacement of positions during cup insertion (Lemma 14.36). -/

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


set_option maxHeartbeats 1200000 in
mutual
theorem traced_disc : ∀ (d : SDisc P) (n : ℕ),
    TracesTo Cat ws n (Disc.stoks Cat ws d) (sInsTrace Cat ws d n)
  | .local p lam b, n => by
    by_cases h : n = 0 ∨ sFrontLen Cat ws (.local p lam b) ≤ n
    · exact traced_boundary Cat ws _ _ h
    have ⟨h₀,h₁⟩ := not_or.mp h
    change ¬ (sBodyFrontLen Cat ws b ≤ n) at h₁
    cases lam with
    | none =>
      rw [sInsTrace, ite_eq_right h₀, sFrontLen, ite_eq_right h₁, Disc.stoks]
      exact traced_step [] (traced_body b n) le_rfl (by intro u; simp [cupEdit, cupInterior, h₀, h₁])
        (by intro u; simp [cupFragment, h₀, h₁])
    | some l =>
      rw [sInsTrace, ite_eq_right h₀, sFrontLen, ite_eq_right h₁, Disc.stoks]
      exact traced_step [Step.compR] (traced_body b n) (by simp)
        (by intro u; simp [cupEdit, cupInterior, h₀, h₁, takeDTrees_term])
        (by intro u; simp [cupFragment, h₀, h₁])
  | .wrap p Y chi d, n => by
    by_cases h : n = 0 ∨ sFrontLen Cat ws (.wrap p Y chi d) ≤ n
    · exact traced_boundary Cat ws _ _ h
    have ⟨h₀,h₁⟩ := not_or.mp h
    rw [sInsTrace, ite_eq_right h₀, ite_eq_right h₁, Disc.stoks]
    exact traced_step wrapStepsT (traced_disc d (n - sWLen Cat ws Y)) (by simp)
      (by intro u; simp [cupEdit, cupInterior, h₀, h₁, takeDTrees_term])
      (by intro u; simp [cupFragment, h₀, h₁])
  | .bend Y, n => by
    by_cases h : n = 0 ∨ sFrontLen Cat ws (.bend Y) ≤ n
    · exact traced_boundary Cat ws _ _ h
    have ⟨h₀,h₁⟩ := not_or.mp h
    rw [sInsTrace, ite_eq_right h₀, ite_eq_right h₁, Disc.stoks]
    exact traced_stop (by intro u; simp [cupEdit, cupInterior, h₀, h₁])
      (by intro u; simp [cupFragment, h₀, h₁])
  | .pairing d L Y R pp, n => by
    by_cases h : n = 0 ∨ sFrontLen Cat ws (.pairing d L Y R pp) ≤ n
    · exact traced_boundary Cat ws _ _ h
    have ⟨h₀,h₁⟩ := not_or.mp h
    rw [sInsTrace, ite_eq_right h₀, ite_eq_right h₁, Disc.stoks]
    change ¬ (sWLen Cat ws L + sWLen Cat ws R ≤ n) at h₁
    split
    · rename_i hl
      exact traced_step [Step.compL] (traced_disc d n) le_rfl
        (by intro u; simp [cupEdit, cupInterior, h₀, h₁, hl])
        (by intro u; simp [cupFragment, h₀, h₁])
    · rename_i hl
      exact traced_step [Step.compL] (traced_disc d (n + 2 * sWLen Cat ws Y)) le_rfl
        (by intro u; simp [cupEdit, cupInterior, h₀, h₁, hl])
        (by intro u; simp [cupFragment, h₀, h₁])
  | .bendFront p d Y, n => by
    by_cases h : n = 0 ∨ sFrontLen Cat ws (.bendFront p d Y) ≤ n
    · exact traced_boundary Cat ws _ _ h
    have ⟨h₀,h₁⟩ := not_or.mp h
    rw [sInsTrace, ite_eq_right h₀, ite_eq_right h₁, Disc.stoks]
    exact traced_step [Step.compR, Step.tens_l] (traced_disc d n) le_rfl
      (by intro u; simp [cupEdit, cupInterior, h₀, h₁])
      (by intro u; simp [cupFragment, h₀, h₁])

theorem traced_body : ∀ (r : SBody P) (n : ℕ),
    TracesTo Cat ws n (Body.stoks Cat ws r) (sBodyInsTrace Cat ws r n)
  | .nil, n => by
    rw [sBodyInsTrace, Body.stoks]
    exact traced_stop (by intro u; rfl) (by intro u; rfl)
  | .disc d r, n => by
    rw [sBodyInsTrace, Body.stoks]
    split
    · rename_i hn
      refine traced_step [Step.tens_l] ((traced_disc d n).more (Body.stoks Cat ws r)) le_rfl ?_ ?_
      · intro u
        simp only [cupEdit, cupBodyEdit, List.append_assoc, cup_disc_head, hn, ↓reduceIte]
        rfl
      · intro u
        simp only [cupFragment, List.append_assoc, cup_disc_head, hn, ↓reduceIte]
        rfl
    · rename_i hn
      refine traced_step [Step.tens_r] (traced_body r (n - sFrontLen Cat ws d)) (by simp) ?_ ?_
      · intro u
        simp only [cupEdit, cupBodyEdit, List.append_assoc, cup_disc_head, takeDTrees_disc, hn, ↓reduceIte]
        rfl
      · intro u
        simp only [cupFragment, List.append_assoc, cup_disc_head, hn, ↓reduceIte]
        rfl
  | .leg w r, n => by
    rw [sBodyInsTrace, Body.stoks]
    split
    · rename_i hn
      apply traced_stop
      · intro u
        simp only [cupEdit, cupBodyEdit, cup_body_head, show [w].getD 0 [] = w from rfl, hn, ↓reduceIte]
        rfl
      · intro u
        simp only [cupFragment, cup_body_head, show [w].getD 0 [] = w from rfl, hn, ↓reduceIte]
        rfl
    · rename_i hn
      refine traced_step [Step.tens_r] (traced_body r (n - sWLen Cat ws w)) le_rfl ?_ ?_
      · intro u
        simp only [cupEdit, cupBodyEdit, cup_body_head, show [w].getD 0 [] = w from rfl, hn, ↓reduceIte]
        rfl
      · intro u
        simp only [cupFragment, cup_body_head, show [w].getD 0 [] = w from rfl, hn, ↓reduceIte]
        rfl
end

theorem trackedTick_inserts (d : SDisc P) (n : ℕ) :
    ((trackedTick Cat ws)^[(Disc.stoks Cat ws d).length] (([], Disc.stoks Cat ws d, n), [], 0)).2 =
      sInsTrace Cat ws d n := by
  simpa only [List.append_nil, List.nil_append, Prod.mk.eta] using traced_disc Cat ws d n [] [] [] 0 _ le_rfl


end SymPlGH.Paper.Section14Record
