module

public import SymPlGH.Even.Direct.Elim.ElimOwnerTableKinds
public import SymPlGH.Even.Direct.OwnerStartWalk
public import SymPlGH.Even.Direct.TerminalCutFresh
public import SymPlGH.Even.Direct.Cut.CutStartsList

/-!
# The anchors of the strands of an owner

Lemma 14.23 (a strand is a path with one start), Lemmas 14.34 and 14.36.

The cut strand of an end of an owner recipe off the rails is anchored (`ownerAnchor`) at the end where it enters its
letter when the strand has an end without a partner through a join: it has exactly two such ends, of the two
directions, and meets no cut (`Expr.otherEnd_out`, `Expr.not_ownerCut_of_free`). The anchor is then a place of the
target at which the strand enters, or an end off the target without a partner, at which the strand enters its letter
(`Expr.FreeEnd`). A strand all of whose ends have partners is a circle cut at a letter of a cap word, anchored at the
first end of its cut letter (`anchorOf_circleCut`). So every end off the rails is anchored at one of these three kinds
of ends (`ownerAnchor_cases`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-- **The anchor of the cut strand of an end of an owner recipe**, the strands cut at the cuts of the owner. -/
abbrev ownerAnchor (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool)
    (lab : ℕ → List LabelSeg) (r : Recipe) (e : (ℕ × ℕ) × Bool) : (ℕ × ℕ) × Bool :=
  Expr.anchorOf ws listOne tsrc (Expr.ownerCut ws listOne tsrc rail r) lab r e

variable {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {p : MacroState}
  {lab : ℕ → List LabelSeg}

/-- **Every end of an owner recipe off the rails is anchored** (Lemmas 14.23, 14.34 and 14.36): at a free end of
its cut strand, the place of the target where the strand enters or an end off the target where it enters its letter,
or at the first end of the cut letter of its circle. -/
theorem ownerAnchor_cases {r : Recipe} (hnd : r.addresses.Nodup) (hOnce : r.TablesOnce p.1.1 listOne tsrc)
    (hTy : r.Typed p.1.1) (hL : r.LabelTyped lab p.1.1 listOne tsrc) (hC : Expr.TablesContinue p.1.1 listOne tsrc r)
    (hrail : ∀ a, rail (dualLetter a) = rail a) {e : (ℕ × ℕ) × Bool} (hpos : e.1 ∈ Expr.positions p.1.1 r)
    (hoff : rail (Expr.letterOf p.1.1 e.1) = false) :
    Expr.CutFree p.1.1 listOne tsrc (Expr.ownerCut p.1.1 listOne tsrc rail r) r
        (ownerAnchor p.1.1 listOne tsrc rail lab r e) ∧
      Expr.CutLinked p.1.1 listOne tsrc (Expr.ownerCut p.1.1 listOne tsrc rail r) r
        (ownerAnchor p.1.1 listOne tsrc rail lab r e) e ∧
      (ownerAnchor p.1.1 listOne tsrc rail lab r e).1 ∈ Expr.positions p.1.1 r ∧
      ((ownerAnchor p.1.1 listOne tsrc rail lab r e ∈ Expr.tgtEnds p.1.1 r ∧
          Expr.endOut lab (ownerAnchor p.1.1 listOne tsrc rail lab r e) = false) ∨
        Expr.FreeEnd p.1.1 listOne tsrc lab r (ownerAnchor p.1.1 listOne tsrc rail lab r e) ∨
        ∃ x ∈ Expr.circleCutsOf p.1.1 listOne tsrc rail r,
          ownerAnchor p.1.1 listOne tsrc rail lab r e = (x, false)) := by
  set Cut := Expr.ownerCut p.1.1 listOne tsrc rail r with hCut
  -- the strand of the end is off the rails
  have hoffL : ∀ e'', Expr.EndLinked p.1.1 listOne tsrc r e e'' → rail (Expr.letterOf p.1.1 e''.1) = false := by
    intro e'' h
    rw [← Expr.rail_eq_of_linked hL hTy hC hrail (Expr.linked_of_endLinked h)]
    exact hoff
  -- the anchor lies on the strand, at a letter of the recipe
  have hlinkA : Expr.CutLinked p.1.1 listOne tsrc Cut r e (ownerAnchor p.1.1 listOne tsrc rail lab r e) := by
    obtain ⟨a₀, hcf₀, hl₀⟩ := Expr.exists_cutFree p.1.1 listOne tsrc rail hnd hOnce e
    exact (Expr.anchorOf_choice (lab := lab) ⟨a₀, hcf₀, hl₀⟩).2.1
  have hposA : (ownerAnchor p.1.1 listOne tsrc rail lab r e).1 ∈ Expr.positions p.1.1 r :=
    Expr.mem_positions_of_endLinked (Expr.endLinked_of_cutLinked hlinkA) hpos
  have hfreeA : Expr.CutFree p.1.1 listOne tsrc Cut r (ownerAnchor p.1.1 listOne tsrc rail lab r e) := by
    obtain ⟨a₀, hcf₀, hl₀⟩ := Expr.exists_cutFree p.1.1 listOne tsrc rail hnd hOnce e
    exact (Expr.anchorOf_choice (lab := lab) ⟨a₀, hcf₀, hl₀⟩).1
  refine ⟨hfreeA, Relation.EqvGen.symm _ _ hlinkA, hposA, ?_⟩
  by_cases hfree : ∃ a, Expr.EndLinked p.1.1 listOne tsrc r e a ∧ Expr.joinPartner p.1.1 listOne tsrc r a = none ∧
      a.1 ∈ Expr.positions p.1.1 r
  · -- a strand with an end without a partner: anchored where it enters
    obtain ⟨a, hea, ha, hapos⟩ := hfree
    obtain ⟨b, -, hb, hab, hbout, -⟩ := Expr.otherEnd_out hnd hOnce hTy hL hC ha hapos
    have hoffa : ∀ e'', Expr.EndLinked p.1.1 listOne tsrc r a e'' → rail (Expr.letterOf p.1.1 e''.1) = false :=
      fun e'' h => hoffL e'' (Relation.EqvGen.trans _ _ _ hea h)
    have hnocut : ∀ e'', Expr.EndLinked p.1.1 listOne tsrc r e e'' → ¬ Cut e''.1 := fun e'' h =>
      Expr.not_ownerCut_of_free ha hoffa (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hea) h)
    -- the end where the strand enters its letter
    obtain ⟨s, hes, hs, hsout⟩ : ∃ s, Expr.EndLinked p.1.1 listOne tsrc r e s ∧
        Expr.joinPartner p.1.1 listOne tsrc r s = none ∧ Expr.endOut lab s = false := by
      cases hao : Expr.endOut lab a
      · exact ⟨a, hea, ha, hao⟩
      · refine ⟨b, Relation.EqvGen.trans _ _ _ hea hab, hb, ?_⟩
        rw [hbout, hao]
        rfl
    have hscut : ¬ Cut s.1 := hnocut s hes
    have hcfs : Expr.CutFree p.1.1 listOne tsrc Cut r s := by
      left
      simpa [Expr.cutPartner] using hs
    have hls : Expr.CutLinked p.1.1 listOne tsrc Cut r e s := Expr.cutLinked_of_endLinked hnocut hes
    have hanc : ownerAnchor p.1.1 listOne tsrc rail lab r e = s := by
      show Expr.anchorOf p.1.1 listOne tsrc Cut lab r e = s
      rw [Expr.anchorOf_congr hls]
      exact Expr.anchorOf_startEnd hnd hOnce hL hTy hC hcfs ⟨hscut, hsout⟩
    rw [hanc]
    have hspos : s.1 ∈ Expr.positions p.1.1 r := Expr.mem_positions_of_endLinked hes hpos
    by_cases hst : s ∈ Expr.tgtEnds p.1.1 r
    · exact Or.inl ⟨hst, hsout⟩
    · exact Or.inr (Or.inl ⟨hspos, hs, hst, hsout⟩)
  · -- a strand all of whose ends have partners: a circle, anchored at the first end of its cut
    obtain ⟨a₀, hcf₀, hl₀⟩ := Expr.exists_cutFree p.1.1 listOne tsrc rail hnd hOnce e
    have hel₀ : Expr.EndLinked p.1.1 listOne tsrc r e a₀ := Expr.endLinked_of_cutLinked hl₀
    have hjoin : Expr.joinPartner p.1.1 listOne tsrc r a₀ ≠ none := fun h =>
      hfree ⟨a₀, hel₀, h, Expr.mem_positions_of_endLinked hel₀ hpos⟩
    have hcut₀ : Cut a₀.1 := by
      rcases hcf₀ with h | h
      · exact absurd (by simpa [Expr.cutPartner] using h) hjoin
      · by_contra hc
        simp [Expr.cutPartner] at h
        exact hc h
    obtain ⟨-, hcirc | hrl⟩ := hcut₀
    swap
    · rw [hoffL a₀ hel₀] at hrl
      exact absurd hrl Bool.false_ne_true
    have hrailx : ∀ y, Expr.Linked p.1.1 listOne tsrc r a₀.1 y → rail (Expr.letterOf p.1.1 y) = false := by
      intro y hy
      rw [← Expr.rail_eq_of_linked hL hTy hC hrail hy]
      exact hoffL a₀ hel₀
    have hlx : Expr.CutLinked p.1.1 listOne tsrc Cut r e (a₀.1, false) := by
      obtain ⟨x, b₀⟩ := a₀
      cases b₀
      · exact hl₀
      · exact Relation.EqvGen.trans _ _ _ hl₀
          (CutGraph.cutLinked_cutEnds (p := p) hnd hOnce hL hTy hC hcirc hrailx)
    have hanc : ownerAnchor p.1.1 listOne tsrc rail lab r e = (a₀.1, false) := by
      show Expr.anchorOf p.1.1 listOne tsrc Cut lab r e = (a₀.1, false)
      rw [Expr.anchorOf_congr hlx]
      exact anchorOf_circleCut rail hcirc hrailx
    exact Or.inr (Or.inr ⟨a₀.1, hcirc, hanc⟩)

end SymPlGH.Record.Direct
