module

public import SymPlGH.Even.Direct.RecipeAnchors

/-!
# The anchored inputs of a typed recipe

Lemma 14.34 (the strands of a recipe), Lemma 14.34 (every strand has a chosen start, at an end or at a cut of a circle)
and Lemma 14.34 (every owner recipe is typed by the labels of its ports; the two ends of each ribbon are oppositely
oriented).

The anchoring without directions (`Expr.AnchoredOn`) gives the anchored inputs of a typed owner recipe
(`Expr.inputsAnchored_of_anchoredOn`). A strand through a needy end off the rails meets no rail and no cut of a circle,
since a circle cut lies on a strand all of whose ends have partners; so its cut strand is its strand. The directions
of the labels flip at every partner, so the two ends without a partner of a strand have opposite directions: a strand
leaving at a place of the target and ending at a place of the target enters there.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace Expr

variable {ws : WordProgram} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {tl : ℕ}
  {lab : ℕ → List LabelSeg}

/-- The classes of the cut strands lie inside those of the strands. -/
theorem endLinked_of_cutLinked {Cut : ℕ × ℕ → Prop} {r : SymPlGH.Record.Direct.Expr} {e e' : (ℕ × ℕ) × Bool}
    (h : CutLinked ws listOne tsrc Cut r e e') : EndLinked ws listOne tsrc r e e' := by
  induction h with
  | rel x y hxy =>
      obtain ⟨u, hu⟩ := hxy
      refine Relation.EqvGen.rel _ _ ⟨u, ?_⟩
      cases u
      · simpa [cutPartner, endPartner] using hu
      · unfold cutPartner at hu
        by_cases hc : Cut x.1
        · simp [hc] at hu
        · simp only [↓reduceIte, hc] at hu
          simpa [endPartner] using hu
  | refl => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Flipping a letter keeps its rail, when duals have the same rail. -/
theorem rail_letterFlip (hrail : ∀ a, rail (dualLetter a) = rail a) (φ : Bool) (a : Letter) :
    rail (letterFlip φ a) = rail a := by
  cases φ
  · rfl
  · exact hrail a

/-- **Every letter of a strand off the rails at one of its letters is off the rails**, in a typed recipe whose tables
continue their letters. -/
theorem offRails_of_letter {r : SymPlGH.Record.Direct.Expr} (hL : r.LabelTyped lab ws listOne tsrc)
    (hTy : r.Typed ws) (hC : TablesContinue ws listOne tsrc r) (hrail : ∀ a, rail (dualLetter a) = rail a)
    {e : (ℕ × ℕ) × Bool} (he : rail (letterOf ws e.1) = false) :
    ∀ e'', EndLinked ws listOne tsrc r e e'' → rail (letterOf ws e''.1) = false := by
  intro e'' h
  obtain ⟨φ, -, hφ⟩ := labLetter_of_linked ws listOne tsrc lab hL hTy hC (linked_of_endLinked h)
  rw [hφ, rail_letterFlip hrail] at he
  exact he

/-- **A strand through a needy end off the rails is its own cut strand**: no letter of it is cut, since a circle cut
lies on a strand all of whose ends have partners and the rails are cut only at rail letters. -/
theorem not_ownerCut_of_needy {r : SymPlGH.Record.Direct.Expr} (hnd : r.addresses.Nodup) {e : (ℕ × ℕ) × Bool}
    (hne : OccIn ws listOne r e ∨ e ∈ tgtEnds ws r)
    (hoff : ∀ e'', EndLinked ws listOne tsrc r e e'' → rail (letterOf ws e''.1) = false) {e' : (ℕ × ℕ) × Bool}
    (hlink : EndLinked ws listOne tsrc r e e') : ¬ ownerCut ws listOne tsrc rail r e'.1 := by
  rintro ⟨-, hc | hc⟩
  · obtain ⟨-, hin, -⟩ := (mem_circleCutsOf ws listOne tsrc rail).mp hc
    exact hin e.1 (Relation.EqvGen.symm _ _ (linked_of_endLinked hlink)) e.2 (joinPartner_of_needy hnd hne)
  · rw [hoff e' hlink] at hc
    exact Bool.false_ne_true hc

/-- An end linked only to off-rail ends with no cut has a join partner. -/
theorem joinPartner_of_cutFree {r : SymPlGH.Record.Direct.Expr} (hnd : r.addresses.Nodup) {e : (ℕ × ℕ) × Bool}
    (hne : OccIn ws listOne r e ∨ e ∈ tgtEnds ws r)
    (hoff : ∀ e'', EndLinked ws listOne tsrc r e e'' → rail (letterOf ws e''.1) = false) {e' : (ℕ × ℕ) × Bool}
    (hlink : EndLinked ws listOne tsrc r e e')
    (hfree : CutFree ws listOne tsrc (ownerCut ws listOne tsrc rail r) r e') :
    joinPartner ws listOne tsrc r e' = none := by
  rcases hfree with h | h
  · simpa [cutPartner] using h
  · unfold cutPartner at h
    have hnc := not_ownerCut_of_needy (rail := rail) hnd hne hoff hlink
    simp [hnc] at h

/-- A recipe with empty source has no source ends. -/
theorem srcEnds_eq_nil {r : SymPlGH.Record.Direct.Expr} (hsrc : r.src ws = []) : srcEnds ws r = [] := by
  have h := src_eq ws r
  rw [hsrc] at h
  unfold srcEnds
  exact List.map_eq_nil_iff.mp h.symm

/-- **The anchored inputs of a typed owner recipe** (Lemma 14.34): the anchoring
without directions, in a recipe reading each address once, typed, whose tables continue every letter once and continue
their letters, with an empty source and the rails closed under duals. -/
theorem inputsAnchored_of_anchoredOn {r : SymPlGH.Record.Direct.Expr} (hA : AnchoredOn ws listOne tsrc rail tl r)
    (hnd : r.addresses.Nodup) (hT : r.TablesOnce ws listOne tsrc) (hTy : r.Typed ws)
    (hL : r.LabelTyped lab ws listOne tsrc) (hC : TablesContinue ws listOne tsrc r) (hsrc : r.src ws = [])
    (hrail : ∀ a, rail (dualLetter a) = rail a) :
    InputsAnchored ws listOne tsrc rail tl lab r := by
  intro e he hre e' hfree hlink hne
  have hneedy : OccIn ws listOne r e ∨ e ∈ tgtEnds ws r := he.imp id And.left
  have hoff := offRails_of_letter hL hTy hC hrail hre
  have hl := endLinked_of_cutLinked hlink
  have hfree' := joinPartner_of_cutFree hnd hneedy hoff hl hfree
  rcases hA e hneedy hoff e' hfree' hl hne with h | h | ⟨het, h⟩
  · exact Or.inl h
  · rw [srcEnds_eq_nil hsrc] at h
    exact absurd h List.not_mem_nil
  · refine Or.inr ⟨h, ?_⟩
    rcases he with ⟨c, hc, -, h1, -, h2⟩ | ⟨-, hout⟩
    · exact absurd het (insideEnd_not_boundary ws r hnd c hc e (Or.inr ⟨h1, h2⟩)).2
    · -- the two ends without a partner of a path have opposite directions
      obtain ⟨b, L, hwalk, -, -, huniq⟩ := exists_otherEnd hnd hT hC (joinPartner_boundary ws listOne tsrc r hnd e
        (Or.inr het)) (mem_positions_of_tgtEnds ws het)
      rcases huniq e' hfree' hl with h' | h'
      · exact absurd h' hne
      · subst h'
        have hflip := pairSeq_flip (endPartner_out ws listOne tsrc lab hL hTy hC) L hwalk
        simp only [hout] at hflip
        simpa using hflip

end Expr

end SymPlGH.Record.Direct
