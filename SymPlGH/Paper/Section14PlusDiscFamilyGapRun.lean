module

public import SymPlGH.Paper.Section14PlusDiscFamilyGapRules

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
theorem gap_disc : ∀ (d : SDisc P) (n : ℕ),
    GapDecides Cat ws n (Disc.stoks Cat ws d) (sPlaceable Cat ws d n)
  | .local p lam b, n => by
    by_cases h : n = 0 ∨ sFrontLen Cat ws (.local p lam b) ≤ n
    · exact gap_boundary Cat ws _ _ h
    have ⟨h₀,h₁⟩ := not_or.mp h
    simp only [sPlaceable, h₀, h₁, decide_false, Bool.false_or]
    change ¬ (sBodyFrontLen Cat ws b ≤ n) at h₁
    cases lam with
    | none =>
      rw [Disc.stoks]
      exact gap_continue (gap_body b n) le_rfl (by intro u; simp [cupEdit, cupInterior, h₀, h₁])
        (by intro u; simp [gapPass, h₀, h₁])
    | some l =>
      rw [Disc.stoks]
      exact gap_continue (gap_body b n) (by simp)
        (by intro u; simp [cupEdit, cupInterior, h₀, h₁, takeDTrees_term])
        (by intro u; simp [gapPass, h₀, h₁])
  | .wrap p Y chi d, n => by
    by_cases h : n = 0 ∨ sFrontLen Cat ws (.wrap p Y chi d) ≤ n
    · exact gap_boundary Cat ws _ _ h
    have ⟨h₀,h₁⟩ := not_or.mp h
    simp only [sPlaceable, h₀, h₁, decide_false, Bool.false_or]
    rw [Disc.stoks]
    exact gap_step _ (gap_disc d (n - sWLen Cat ws Y)) (by simp)
      (by intro u; simp [cupEdit, cupInterior, h₀, h₁, takeDTrees_term])
      (by
        intro u
        simp [gapPass, h₀, h₁]
        rw [sFrontLen]
        simp [← Nat.add_assoc])
  | .bend Y, n => by
    by_cases h : n = 0 ∨ sFrontLen Cat ws (.bend Y) ≤ n
    · exact gap_boundary Cat ws _ _ h
    have ⟨h₀,h₁⟩ := not_or.mp h
    simp only [sPlaceable, h₀, h₁, decide_false, Bool.false_or]
    rw [Disc.stoks]
    exact gap_stop (by intro u; simp [cupEdit, cupInterior, h₀, h₁])
      (by intro u; simp [gapPass, h₀, h₁])
  | .pairing d L Y R pp, n => by
    by_cases h : n = 0 ∨ sFrontLen Cat ws (.pairing d L Y R pp) ≤ n
    · exact gap_boundary Cat ws _ _ h
    have ⟨h₀,h₁⟩ := not_or.mp h
    simp only [sPlaceable, h₀, h₁, decide_false, Bool.false_or]
    rw [Disc.stoks]
    change ¬ (sWLen Cat ws L + sWLen Cat ws R ≤ n) at h₁
    by_cases hl : n ≤ sWLen Cat ws L
    · have hnl := Nat.not_lt.mpr hl
      simp only [hl, hnl, decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.or_false]
      exact gap_continue (gap_disc d n) le_rfl
        (by intro u; simp [cupEdit, cupInterior, h₀, h₁, hl])
        (by intro u; simp [gapPass, h₀, h₁])
    · have hnl := Nat.lt_of_not_ge hl
      simp only [hl, hnl, decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.false_or]
      exact gap_continue (gap_disc d (n + 2 * sWLen Cat ws Y)) le_rfl
        (by intro u; simp [cupEdit, cupInterior, h₀, h₁, hl])
        (by intro u; simp [gapPass, h₀, h₁])
  | .bendFront p d Y, n => by
    by_cases h : n = 0 ∨ sFrontLen Cat ws (.bendFront p d Y) ≤ n
    · exact gap_boundary Cat ws _ _ h
    have ⟨h₀,h₁⟩ := not_or.mp h
    simp only [sPlaceable, h₀, h₁, decide_false, Bool.false_or]
    rw [Disc.stoks]
    exact gap_step _ (gap_disc d n) le_rfl
      (by intro u; simp [cupEdit, cupInterior, h₀, h₁])
      (by
        intro u
        simp only [gapPass, h₀, h₁, cup_disc_head, ↓reduceIte]
        rfl)

theorem gap_body : ∀ (r : SBody P) (n : ℕ),
    GapDecides Cat ws n (Body.stoks Cat ws r) (sBodyPlaceable Cat ws r n)
  | .nil, n => by
    rw [sBodyPlaceable, Body.stoks]
    exact gap_stop (by intro u; rfl) (by intro u; simp [gapPass])
  | .disc d r, n => by
    rw [sBodyPlaceable, Body.stoks]
    by_cases hn : n ≤ sFrontLen Cat ws d
    · simp only [hn, Nat.not_lt.mpr hn, decide_true, decide_false, Bool.true_and,
        Bool.false_and, Bool.or_false]
      refine gap_continue ((gap_disc d n).more (Body.stoks Cat ws r)) le_rfl ?_ ?_
      · intro u
        simp only [cupEdit, cupBodyEdit, List.append_assoc, cup_disc_head, hn, ↓reduceIte]
        rfl
      · intro u; simp [gapPass]
    · simp only [hn, Nat.lt_of_not_ge hn, decide_false, decide_true, Bool.true_and,
        Bool.false_and, Bool.false_or]
      refine gap_continue (gap_body r (n - sFrontLen Cat ws d)) (by simp) ?_ ?_
      · intro u
        simp only [cupEdit, cupBodyEdit, List.append_assoc, cup_disc_head, takeDTrees_disc, hn, ↓reduceIte]
        rfl
      · intro u; simp [gapPass]
  | .leg w r, n => by
    rw [sBodyPlaceable, Body.stoks]
    by_cases hn : n < sWLen Cat ws w ∨ (n = sWLen Cat ws w ∧ r.headLeg)
    · have hc : (decide (n < sWLen Cat ws w) || (decide (n = sWLen Cat ws w) && r.headLeg)) = true := by
        simpa only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using hn
      rw [hc, Bool.true_or]
      apply gap_stop
      · intro u
        simp only [cupEdit, cupBodyEdit, cup_body_head, show [w].getD 0 [] = w from rfl, hn, ↓reduceIte]
        rfl
      · intro u; simp [gapPass]
    · have hc : (decide (n < sWLen Cat ws w) || (decide (n = sWLen Cat ws w) && r.headLeg)) = false := by
        rw [← Bool.not_eq_true]
        simpa only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using hn
      rw [hc, Bool.false_or, Bool.not_false, Bool.true_and]
      refine gap_continue (gap_body r (n - sWLen Cat ws w)) le_rfl ?_ ?_
      · intro u
        simp only [cupEdit, cupBodyEdit, cup_body_head, show [w].getD 0 [] = w from rfl, hn, ↓reduceIte]
        rfl
      · intro u; simp [gapPass]
end

theorem gapTick_placeable (d : SDisc P) (n : ℕ) :
    ((gapTick Cat ws)^[(Disc.stoks Cat ws d).length] (([], Disc.stoks Cat ws d, n), true)).2 =
      sPlaceable Cat ws d n := by
  simpa only [List.append_nil, Bool.true_and] using gap_disc Cat ws d n [] [] true _ le_rfl


end SymPlGH.Paper.Section14Record
