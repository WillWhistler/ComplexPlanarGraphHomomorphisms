module

public import SymPlGH.Even.Direct.TerminalThread
public import SymPlGH.Even.Direct.TerminalPassages

/-!
# A cut starts its circle at the unit

Lemma 14.34 (every strand of the expansion has a chosen start, at an end
or at a cut of a circle, with a variable `x_τ`), Lemma 14.36 (the return condition of a circle).

A cut strand that starts at no end is anchored at an end without a partner that is the first end of its letter
(`Expr.anchorOf_kind_false`). On a circle inside an owner recipe whose letters lie off the rails, the only letter
without a partner is its cut, so the circle is anchored at the first end of its cut letter (`anchorOf_circleCut`). A
letter of a cap word is the only letter of its table piece (`pieceRep_capAddrs`), so the member of the segment of the
cut letter in the terminal datum is the value at that anchor, the unit (`cutFresh_terminal`), when the rails are closed
under the dual: the letters of one strand are equal up to the dual (`Expr.labLetter_of_linked`), so a circle through a
read cap letter meets no rail letter (`rail_linked_circleCut`). The value at the other end of the cut letter, which the
return condition of the circle reads, stays the value carried around the circle by the factors of its steps.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace Expr

variable (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (Cut : ℕ × ℕ → Prop)
  (lab : ℕ → List LabelSeg)

/-- **A cut strand starting at no end is anchored at a first end** (Section 12): when one of its ends without
a partner is the first end of its letter. -/
theorem anchorOf_kind_false {r : Recipe} {e : (ℕ × ℕ) × Bool}
    (h : ∃ a, CutFree ws listOne tsrc Cut r a ∧ CutLinked ws listOne tsrc Cut r e a)
    (hns : ¬ ∃ b, CutFree ws listOne tsrc Cut r b ∧ CutLinked ws listOne tsrc Cut r e b ∧ StartEnd Cut lab b)
    (hf : ∃ b, CutFree ws listOne tsrc Cut r b ∧ CutLinked ws listOne tsrc Cut r e b ∧ b.2 = false) :
    (anchorOf ws listOne tsrc Cut lab r e).2 = false := by
  obtain ⟨h1, h2, h3⟩ := anchorOf_choice (lab := lab) h
  rcases h3 with h3 | ⟨-, h3 | h3⟩
  · exact absurd ⟨_, h1, h2, h3⟩ hns
  · exact h3
  · exact absurd hf h3

end Expr

/-- The cuts of the words of a derived datum are cut letters of the datum. -/
theorem derivedCuts_of_mem_cutsAt {dd : MacroState → RecipeDatum} {p : MacroState} {w : ℕ} {c : ℕ × ℕ × ℕ × ℕ}
    (hc : c ∈ derivedCutsAt dd p w) : (w, c.1) ∈ (dd p).cuts := by
  unfold derivedCutsAt at hc
  obtain ⟨c', hc', he⟩ := List.mem_filterMap.mp hc
  split_ifs at he with h
  obtain rfl := (Option.some.inj he).symm
  have hm := List.of_mem_zip hc'
  rw [← h]
  exact hm.1

section CutFresh

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {NT : NodeTables R.signature}

open Classical in
/-- **A letter of a cap word is the only letter of its table piece**: no table joins the letters of a cap word. -/
theorem pieceRep_capAddrs {ws : WordProgram} {r : Recipe} (hnd : r.addresses.Nodup) {x : ℕ × ℕ}
    (hx : x.1 ∈ Expr.capAddrs r) (hpos : x.2 < (ws.word x.1).length) :
    Expr.pieceRep listOne tsrc ws r x = x := by
  have hnot : ∀ c ∈ recipeTriples r, ∀ y : ℕ × ℕ, y.1 = c.2.1 ∨ y.1 = c.2.2 → y ≠ x := by
    intro c hc y hy hyx
    obtain ⟨h1, h2⟩ := Expr.coupon_not_capAddrs r hnd c hc
    subst hyx
    rcases hy with hy | hy
    · exact h1 (hy ▸ hx)
    · exact h2 (hy ▸ hx)
  have hclosed : ∀ a b, Expr.TableLinked listOne tsrc ws r a b → (a = x ↔ b = x) := by
    intro a b hab
    induction hab with
    | rel a b hr =>
        obtain ⟨c, hc, φ, hJ⟩ := hr
        obtain ⟨-, j, i, -, -, -, ha, hcase⟩ := hJ
        have hb : b.1 = c.2.1 ∨ b.1 = c.2.2 := by
          split_ifs at hcase
          · exact Or.inl (by rw [hcase.1])
          · exact Or.inr (by rw [hcase.1])
        exact ⟨fun h => absurd h (hnot c hc a (Or.inr (by rw [ha]))),
          fun h => absurd h (hnot c hc b hb)⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hmem : x ∈ r.addresses.flatMap (Expr.posWord ws) :=
    List.mem_flatMap.mpr ⟨x.1, Expr.capAddrs_sub r _ hx, (Expr.mem_posWord ws).mpr ⟨rfl, hpos⟩⟩
  unfold Expr.pieceRep
  cases hf : (r.addresses.flatMap (Expr.posWord ws)).find?
      (fun y => decide (Expr.TableLinked listOne tsrc ws r x y)) with
  | none =>
      have h0 := List.find?_eq_none.mp hf x hmem
      simp only [decide_eq_true_eq] at h0
      exact absurd (Relation.EqvGen.refl x) h0
  | some y =>
      have hy := List.find?_some hf
      simp only [decide_eq_true_eq] at hy
      exact ((hclosed x y hy).mp rfl)

variable (rail) in
/-- **A circle through a read cap letter meets no rail letter** when the rails are closed under the dual: the letters of
one strand are equal up to the dual. -/
theorem rail_linked_circleCut {ws : WordProgram} {r : Recipe} {lab : ℕ → List LabelSeg}
    (hL : r.LabelTyped lab ws listOne tsrc) (hT : r.Typed ws) (hC : Expr.TablesContinue ws listOne tsrc r)
    (hraildual : ∀ a, rail (dualLetter a) = rail a) {x : ℕ × ℕ}
    (hx : x ∈ Expr.circleCutsOf ws listOne tsrc rail r) {y : ℕ × ℕ} (hxy : Expr.Linked ws listOne tsrc r x y) :
    rail (Expr.letterOf ws y) = false := by
  have hrx := ((Expr.mem_capLetters ws rail).mp ((Expr.mem_circleCutsOf ws listOne tsrc rail).mp hx).1).2.2
  obtain ⟨φ, -, hlet⟩ := Expr.labLetter_of_linked ws listOne tsrc lab hL hT hC hxy
  rw [hlet] at hrx
  cases φ
  · simpa [letterFlip] using hrx
  · simpa [letterFlip, hraildual] using hrx

variable (rail) in
/-- **A circle of an owner recipe is anchored at the first end of its cut letter** (Section 12): the only
letter of the circle without a partner is its cut. -/
theorem anchorOf_circleCut {ws : WordProgram} {r : Recipe} {lab : ℕ → List LabelSeg} {x : ℕ × ℕ}
    (hx : x ∈ Expr.circleCutsOf ws listOne tsrc rail r)
    (hrail : ∀ y, Expr.Linked ws listOne tsrc r x y → rail (Expr.letterOf ws y) = false) :
    Expr.anchorOf ws listOne tsrc (Expr.ownerCut ws listOne tsrc rail r) lab r (x, false) = (x, false) := by
  obtain ⟨hcap, hinner, -⟩ := (Expr.mem_circleCutsOf ws listOne tsrc rail).mp hx
  have hcut : Expr.ownerCut ws listOne tsrc rail r x := ⟨((Expr.mem_capLetters ws rail).mp hcap).1, Or.inl hx⟩
  have hfree0 : Expr.CutFree ws listOne tsrc (Expr.ownerCut ws listOne tsrc rail r) r (x, false) :=
    Or.inr (by simp [Expr.cutPartner, hcut])
  -- every end without a partner of the circle is an end of the cut letter
  have hfree : ∀ b, Expr.CutFree ws listOne tsrc (Expr.ownerCut ws listOne tsrc rail r) r b →
      Expr.CutLinked ws listOne tsrc (Expr.ownerCut ws listOne tsrc rail r) r (x, false) b → b.1 = x := by
    intro b hb hlink
    have hlx : Expr.Linked ws listOne tsrc r x b.1 := Expr.linked_of_cutLinked hlink
    have hjoin : Expr.joinPartner ws listOne tsrc r b ≠ none := hinner b.1 hlx b.2
    have hcb : Expr.ownerCut ws listOne tsrc rail r b.1 := by
      rcases hb with hb | hb
      · exact absurd (by simpa [Expr.cutPartner] using hb) hjoin
      · by_contra hn
        simp [Expr.cutPartner, hn] at hb
    rcases hcb.2 with hcb | hcb
    · exact (Expr.eq_of_circleCuts_linked ws listOne tsrc rail hx hcb hlx).symm
    · rw [hrail b.1 hlx] at hcb
      exact absurd hcb (by simp)
  have hex : ∃ a, Expr.CutFree ws listOne tsrc (Expr.ownerCut ws listOne tsrc rail r) r a ∧
      Expr.CutLinked ws listOne tsrc (Expr.ownerCut ws listOne tsrc rail r) r (x, false) a :=
    ⟨(x, false), hfree0, Relation.EqvGen.refl _⟩
  have hns : ¬ ∃ b, Expr.CutFree ws listOne tsrc (Expr.ownerCut ws listOne tsrc rail r) r b ∧
      Expr.CutLinked ws listOne tsrc (Expr.ownerCut ws listOne tsrc rail r) r (x, false) b ∧
      Expr.StartEnd (Expr.ownerCut ws listOne tsrc rail r) lab b := by
    rintro ⟨b, hb, hlink, hs⟩
    exact hs.1 ((hfree b hb hlink) ▸ hcut)
  have hkind := Expr.anchorOf_kind_false ws listOne tsrc (Expr.ownerCut ws listOne tsrc rail r) lab hex hns
    ⟨(x, false), hfree0, Relation.EqvGen.refl _, rfl⟩
  obtain ⟨ha1, ha2, -⟩ := Expr.anchorOf_spec (lab := lab) hex
  have h1 := hfree _ ha1 ha2
  exact Prod.ext h1 hkind

variable (rail NT) in
/-- The cuts of the terminal datum are the cuts of the circles of the state. -/
theorem terminalDatum_cuts (p : MacroState) :
    (terminalDatum listOne tsrc rail NT p).cuts = circleCuts listOne tsrc rail p := rfl

variable {p : MacroState} (hF : SegFacts listOne tsrc p)
include hF

variable (rail NT) in
/-- **The member of the segment of a cut letter is the value at the first end of the letter**: the cut letter is the
only letter of its table piece. -/
theorem memOf_cutLetter {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : Recipe} (hr : v.1 = .inr r) {w : ℕ}
    (hw : w ∈ r.addresses) {i : ℕ} (hcap : w ∈ Expr.capAddrs r) (hi : i < (p.1.1.word w).length) :
    (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).memOf p v
        (((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p
          ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p w)).getD i (0, false, false, 0)) =
      ownerVal listOne tsrc rail NT ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).words p)
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p)
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).cutsAt p)
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p) p
        (anchorValue listOne tsrc rail NT p v r) v r ((w, i), false) := by
  have hseg := segsAt_terminal (rail := rail) (NT := NT) hF hv hr hw
  have hlen : i < (Expr.posWord p.1.1 w).length := by rw [Expr.length_posWord]; exact hi
  have hget : ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p
      ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p w)).getD i (0, false, false, 0) =
      ((letterKey listOne tsrc p v r (w, i)).1, (letterKey listOne tsrc p v r (w, i)).2.1,
        (letterKey listOne tsrc p v r (w, i)).2.2, rkTerminal listOne tsrc p w i) := by
    rw [hseg, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hlen), List.getElem_map]
    simp [Expr.posWord]
  have hmem : ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p
      ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p w)).getD i (0, false, false, 0) ∈
      (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p w) := by
    rw [List.getD_eq_getElem _ _ (by rw [hseg, List.length_map]; exact hlen)]
    exact List.getElem_mem _
  rw [memOf_terminal (rail := rail) hF hv hr hw hmem v, terminalMem_eq hF hv hr, hget]
  dsimp only
  rw [rankPiece_rkTerminal hF hv hr (x := (w, i)) hw,
    pieceRep_capAddrs (owner_nodup hF hv hr) (x := (w, i)) hcap hi]

variable (rail NT) in
/-- **The value at the anchor of a circle is the unit**: the first end of a cut letter is no end of the target of the
recipe. -/
theorem ownerVal_circleCut {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : Recipe} (hr : v.1 = .inr r) {x : ℕ × ℕ}
    (hx : x ∈ Expr.circleCutsOf p.1.1 listOne tsrc rail r)
    (hrail : ∀ y, Expr.Linked p.1.1 listOne tsrc r x y → rail (Expr.letterOf p.1.1 y) = false)
    (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)) (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) :
    ownerVal listOne tsrc rail NT ws ra cutsAt segs p (anchorValue listOne tsrc rail NT p v r) v r (x, false) =
      .one := by
  have hnd := owner_nodup hF hv hr
  have hcapA : x.1 ∈ Expr.capAddrs r :=
    ((Expr.mem_capLetters p.1.1 rail).mp ((Expr.mem_circleCutsOf p.1.1 listOne tsrc rail).mp hx).1).1
  unfold ownerVal
  rw [Expr.endVal_of_anchor _ _ (anchorOf_circleCut rail hx hrail)]
  unfold anchorValue
  refine ite_eq_right_iff.mpr fun h => absurd h ?_
  rintro ⟨htgt, -⟩
  obtain ⟨xb, hxb, he⟩ := List.mem_map.mp htgt
  have := Expr.tgtPos_not_capAddrs p.1.1 r hnd xb hxb
  rw [show xb.1 = x from congrArg Prod.fst he] at this
  exact this hcapA

variable (rail NT) in
/-- **The cut letters of the terminal datum are cuts of circles of the owner recipes.** -/
theorem circleCut_of_cutsAt {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : Recipe} (hr : v.1 = .inr r) {w : ℕ}
    (hw : w ∈ r.addresses) {c : ℕ × ℕ × ℕ × ℕ}
    (hc : c ∈ derivedCutsAt (fun _ => terminalDatum listOne tsrc rail NT p) p w) :
    (w, c.1) ∈ Expr.circleCutsOf p.1.1 listOne tsrc rail r := by
  have h1 := derivedCuts_of_mem_cutsAt hc
  have hcut : (w, c.1) ∈ circleCuts listOne tsrc rail p := by
    rw [← terminalDatum_cuts rail NT p]
    exact h1
  exact (circleCutAt_iff listOne tsrc rail (p := p) hF.nodup hv hr (x := (w, c.1)) hw).mp hcut

variable (rail NT) in
/-- **The member of the segment of a cut letter is the unit**, when the circle of the cut meets no rail letter. -/
theorem memOf_cutLetter_one {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : Recipe} (hr : v.1 = .inr r) {w : ℕ}
    (hw : w ∈ r.addresses) {i : ℕ} (hcc : (w, i) ∈ Expr.circleCutsOf p.1.1 listOne tsrc rail r)
    (hrail : ∀ y, Expr.Linked p.1.1 listOne tsrc r (w, i) y → rail (Expr.letterOf p.1.1 y) = false) :
    (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).memOf p v
        (((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p
          ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p w)).getD i (0, false, false, 0)) =
      .one := by
  obtain ⟨hcap, -, -⟩ := (Expr.mem_circleCutsOf p.1.1 listOne tsrc rail).mp hcc
  obtain ⟨hcapA, hi, -⟩ := (Expr.mem_capLetters p.1.1 rail).mp hcap
  exact (memOf_cutLetter rail NT hF hv hr hw hcapA hi).trans (ownerVal_circleCut rail NT hF hv hr hcc hrail _ _ _ _)

variable (rail NT) in
/-- **A cut starts its circle at the unit** (`DecoCutFresh`, Lemmas 14.34 and 14.36): at the terminal datum, when the
rails are closed under the dual, the member of the segment of every cut letter is the unit. -/
theorem cutFresh_terminal (hraildual : ∀ a, rail (dualLetter a) = rail a) :
    (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).DecoCutFresh p := by
  intro v hv r hr w hw c hc G _ leaf fr
  have hcc := circleCut_of_cutsAt rail NT hF hv hr hw hc
  obtain ⟨hL, -, -⟩ := ownerLab_spec hF hv hr
  have hone := memOf_cutLetter_one rail NT hF hv hr hw hcc fun y hy =>
    rail_linked_circleCut rail hL (hF.words v hv r hr).1 (hF.tables v hv r hr) hraildual hcc hy
  show AccTerm.eval leaf fr _ = 1
  rw [hone]
  rfl

end CutFresh

end SymPlGH.Record.Direct
