module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacCanonTrees
public import SymPlGH.Decision.Even.Open.StateVisitStep

/-!
# The trees and fringes of a host visit commute with the cleaning (proof of Theorem 14.10)

The strips of a host visit are grafted at corner leaves (`visitStrip`, a strip over the leaf), put above a root
(`rootVisit`) or above a fringe tree (`replayFringes`); a stack of strips over a leaf is grafted back at the leaf of
the deleted corner. None of these is a ghost, so the removal of the ghost children commutes with them
(`CTree.gclean_substMany`, `CTree.ghosts_substMany`), and so does making the marks trivial
(`CTree.stripMarks_substMany`). Fringes without ghosts stay without ghosts when they are replayed
(`replayFringes_noGhost`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-! ## Grafts that are no ghosts -/

/-- **A graft that is clean**: no ghost, its own cleaned tree, without ghosts, and without the marks as leaves. -/
def CleanGraft (X : CTree) : Prop :=
  X.isGhost = false ∧ X.gclean = X ∧ X.ghosts = [] ∧ markOne ∉ X.leaves ∧ markTwo ∉ X.leaves

theorem CTree.gclean_substMany : ∀ (t : CTree) (σ : List (ℕ × CTree)), (∀ p ∈ σ, CleanGraft p.2) →
    (t.substMany σ).gclean = t.gclean.substMany σ
  | t, [], _ => rfl
  | t, p :: σ, h => by
      have hp := h p List.mem_cons_self
      show ((t.substAt p.1 p.2).substMany σ).gclean = (t.gclean.substAt p.1 p.2).substMany σ
      rw [CTree.gclean_substMany _ σ fun q hq => h q (List.mem_cons_of_mem _ hq),
        CTree.gclean_substAt p.1 hp.1 hp.2.1]

theorem CTree.ghosts_substMany : ∀ (t : CTree) (σ : List (ℕ × CTree)), (∀ p ∈ σ, CleanGraft p.2) →
    (t.substMany σ).ghosts = t.ghosts
  | t, [], _ => rfl
  | t, p :: σ, h => by
      have hp := h p List.mem_cons_self
      show ((t.substAt p.1 p.2).substMany σ).ghosts = _
      rw [CTree.ghosts_substMany _ σ fun q hq => h q (List.mem_cons_of_mem _ hq),
        CTree.ghosts_substAt p.1 hp.1 hp.2.1 hp.2.2.1]

theorem CTree.stripMarks_substMany : ∀ (t : CTree) (σ : List (ℕ × CTree)), (∀ p ∈ σ, CleanGraft p.2) →
    (∀ p ∈ σ, p.1 ≠ markOne ∧ p.1 ≠ markTwo) → (t.substMany σ).stripMarks = t.stripMarks.substMany σ
  | t, [], _, _ => rfl
  | t, p :: σ, h, hk => by
      have hp := h p List.mem_cons_self
      have hkp := hk p List.mem_cons_self
      show ((t.substAt p.1 p.2).substMany σ).stripMarks = (t.stripMarks.substAt p.1 p.2).substMany σ
      rw [CTree.stripMarks_substMany _ σ (fun q hq => h q (List.mem_cons_of_mem _ hq))
          (fun q hq => hk q (List.mem_cons_of_mem _ hq)),
        CTree.substAt_stripMarks_comm t p.2 p.1 hkp.1 hkp.2 hp.2.2.2.1 hp.2.2.2.2]

theorem visitStrip_clean (W : Word) (x y : List ℕ) {k : ℕ} (h₁ : k ≠ markOne) (h₂ : k ≠ markTwo) :
    CleanGraft (visitStrip W x y k) :=
  ⟨rfl, rfl, rfl, by simp [visitStrip, CTree.leaves, Ne.symm h₁], by simp [visitStrip, CTree.leaves, Ne.symm h₂]⟩

theorem stackOn_leaf_clean (ps : StripStack) {k : ℕ} (h₁ : k ≠ markOne) (h₂ : k ≠ markTwo) :
    CleanGraft (stackOn ps (.leaf k)) := by
  induction ps with
  | nil => exact ⟨rfl, rfl, rfl, by simp [stackOn, CTree.leaves, Ne.symm h₁], by
      simp [stackOn, CTree.leaves, Ne.symm h₂]⟩
  | cons x ps ih =>
      obtain ⟨a, b, c, d, e⟩ := ih
      refine ⟨a, ?_, c, d, e⟩
      show CTree.strip x.1 x.2.1 x.2.2 (stackOn ps (.leaf k)).gclean = _
      rw [b]; rfl

/-- **A tree with a clean graft at a leaf other than the marks, cleaned**, is the cleaned tree with the graft. -/
theorem CTree.canon_substAt (T X : CTree) {k : ℕ} (h₁ : k ≠ markOne) (h₂ : k ≠ markTwo) (hX : CleanGraft X) :
    (T.substAt k X).stripMarks.gclean = T.stripMarks.gclean.substAt k X := by
  rw [CTree.substAt_stripMarks_comm T X k h₁ h₂ hX.2.2.2.1 hX.2.2.2.2, CTree.gclean_substAt k hX.1 hX.2.1]

theorem CTree.canon_ghosts_substAt (T X : CTree) {k : ℕ} (h₁ : k ≠ markOne) (h₂ : k ≠ markTwo) (hX : CleanGraft X) :
    (T.substAt k X).stripMarks.ghosts = T.stripMarks.ghosts := by
  rw [CTree.substAt_stripMarks_comm T X k h₁ h₂ hX.2.2.2.1 hX.2.2.2.2, CTree.ghosts_substAt k hX.1 hX.2.1 hX.2.2.1]

/-! ## The root strip -/

theorem rootVisit_stripMarks (W : Word) (o : Option (List ℕ × List ℕ)) (t : CTree) :
    (rootVisit W o t).stripMarks = rootVisit W o t.stripMarks := by
  cases o <;> rfl

theorem rootVisit_gclean (W : Word) (o : Option (List ℕ × List ℕ)) (t : CTree) :
    (rootVisit W o t).gclean = rootVisit W o t.gclean := by
  cases o <;> rfl

theorem rootVisit_ghosts (W : Word) (o : Option (List ℕ × List ℕ)) (t : CTree) :
    (rootVisit W o t).ghosts = t.ghosts := by
  cases o <;> rfl

/-! ## Replayed fringes -/

/-- **Replayed fringes without ghosts have no ghosts.** -/
theorem replayFringes_noGhost (W : Word) : ∀ (fs : List (Bool × CTree)) (xys : List (List ℕ × List ℕ)),
    fs.any fringeHasGhost = false → (replayFringes W fs xys).any fringeHasGhost = false
  | [], _, _ => by cases ‹List (List ℕ × List ℕ)› <;> rfl
  | f :: fs, [], h => by rw [replayFringes_nil]; exact h
  | f :: fs, xy :: xys, h => by
      have h' : fringeHasGhost f = false ∧ fs.any fringeHasGhost = false := by
        simpa only [List.any_cons, Bool.or_eq_false_iff] using h
      simp only [replayFringes, List.any_cons, Bool.or_eq_false_iff]
      exact ⟨h'.1, replayFringes_noGhost W fs xys h'.2⟩

end SymPlGH.Decision.Even.Open
