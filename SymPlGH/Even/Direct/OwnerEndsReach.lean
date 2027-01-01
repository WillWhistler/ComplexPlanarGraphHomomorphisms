module

public import SymPlGH.Even.Direct.OwnerTurnEnds
public import SymPlGH.Even.Direct.OwnerFreeEnds
public import SymPlGH.Even.Direct.OwnerStartFacts
public import SymPlGH.Even.Direct.CircleOrbits
public import SymPlGH.Even.Direct.NodeStrandShapes

/-!
# The ends of the letters of a route owner reach its outputs or the text

Lemmas 14.34 and 14.36.

In the compiled recipe of a route owner the origin of every end of a letter off the rails is joined in its strand graph
to an output letter or to a text variable (`endOrig_reach`). A strand with an end without a partner reaches that end
along links off the pairs of the cuts, and such an end is an end of the target, whose output letter has its origin, or
an end read by a variable inside its coupon (`Expr.free_cases`, `readerEnd_entry`). A circle inside the recipe passes a
read cap letter and has a cut (`Expr.exists_capLetter_of_inner`, `Expr.exists_circleCut`); every end of the circle is
on the cut strand of one end of the cut letter (`Expr.cutLinked_of_circle`), and the variable of the cut reads the
origin of that end (`cutVar_endOrig`). The links off the pairs are links (`eqvGen_strandLink_of_F`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}

/-! ## The links off the pairs are links -/

section Graph

variable (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R.signature.coupons → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)) (free : List ℕ)

/-- **A path of the strand graph off the pairs is a path of the strand graph.** -/
theorem eqvGen_strandLink_of_F (c : CExpr R.signature) {a b : PosSrc ⊕ ℕ}
    (h : Relation.EqvGen (StrandLinkF X ws letterCup carries tabOrig tabSteps free c) a b) :
    Relation.EqvGen (StrandLink X ws letterCup carries tabOrig tabSteps c) a b := by
  induction h with
  | rel x y hxy =>
      refine .rel _ _ ?_
      rcases x with x | k <;> rcases y with y | m
      · exact mem_strandSteps_of_F X ws letterCup carries tabOrig tabSteps free c 0 0 _ hxy
      · exact hxy.elim
      · exact hxy
      · exact hxy.elim
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

end Graph

/-! ## The ends of a circle on the cut strands of its cut -/

namespace Expr

variable (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **Every end on the strand of a cut letter lies on the cut strand of one of its two ends** (Lemma 14.34): a strand
meeting no other cut is cut open only at the letter. -/
theorem cutLinked_of_circle {Cut : ℕ × ℕ → Prop} {r : Recipe} {x : ℕ × ℕ}
    (hone : ∀ e, EndLinked ws listOne tsrc r (x, false) e → Cut e.1 → e.1 = x) {e : (ℕ × ℕ) × Bool}
    (h : EndLinked ws listOne tsrc r (x, false) e) :
    CutLinked ws listOne tsrc Cut r (x, false) e ∨ CutLinked ws listOne tsrc Cut r (x, true) e := by
  have step : ∀ a b, EndLinked ws listOne tsrc r (x, false) a → (∃ u, endPartner ws listOne tsrc r u a = some b) →
      ((CutLinked ws listOne tsrc Cut r (x, false) a ∨ CutLinked ws listOne tsrc Cut r (x, true) a) ↔
        (CutLinked ws listOne tsrc Cut r (x, false) b ∨ CutLinked ws listOne tsrc Cut r (x, true) b)) := by
    rintro a b ha ⟨u, hu⟩
    cases u
    · have hc : cutPartner ws listOne tsrc Cut r false a = some b := by simpa [cutPartner, endPartner] using hu
      have hab : CutLinked ws listOne tsrc Cut r a b := .rel _ _ ⟨false, hc⟩
      constructor
      · rintro (h | h)
        · exact Or.inl (.trans _ _ _ h hab)
        · exact Or.inr (.trans _ _ _ h hab)
      · rintro (h | h)
        · exact Or.inl (.trans _ _ _ h (.symm _ _ hab))
        · exact Or.inr (.trans _ _ _ h (.symm _ _ hab))
    · simp only [endPartner, ↓reduceIte, Option.some.injEq] at hu
      subst hu
      by_cases hcut : Cut a.1
      · have hax : a.1 = x := hone a ha hcut
        obtain ⟨a1, a2⟩ := a
        simp only at hax
        subst hax
        have both : ∀ c : Bool, CutLinked ws listOne tsrc Cut r (a1, false) (a1, c) ∨
            CutLinked ws listOne tsrc Cut r (a1, true) (a1, c) := fun c => by
          cases c
          · exact Or.inl (.refl _)
          · exact Or.inr (.refl _)
        exact ⟨fun _ => both _, fun _ => both _⟩
      · have hc : cutPartner ws listOne tsrc Cut r true a = some (a.1, !a.2) := by simp [cutPartner, hcut]
        have hab : CutLinked ws listOne tsrc Cut r a (a.1, !a.2) := .rel _ _ ⟨true, hc⟩
        constructor
        · rintro (h | h)
          · exact Or.inl (.trans _ _ _ h hab)
          · exact Or.inr (.trans _ _ _ h hab)
        · rintro (h | h)
          · exact Or.inl (.trans _ _ _ h (.symm _ _ hab))
          · exact Or.inr (.trans _ _ _ h (.symm _ _ hab))
  suffices H : ∀ a b, Relation.EqvGen (fun e e' => ∃ u, endPartner ws listOne tsrc r u e = some e') a b →
      EndLinked ws listOne tsrc r (x, false) a →
      ((CutLinked ws listOne tsrc Cut r (x, false) a ∨ CutLinked ws listOne tsrc Cut r (x, true) a) ↔
        (CutLinked ws listOne tsrc Cut r (x, false) b ∨ CutLinked ws listOne tsrc Cut r (x, true) b)) from
    (H _ _ h (.refl _)).mp (Or.inl (.refl _))
  intro a b hab
  induction hab with
  | rel a b hab => exact fun ha => step a b ha hab
  | refl => exact fun _ => Iff.rfl
  | symm a b hba ih => exact fun ha => (ih (.trans _ _ _ ha (.symm _ _ hba))).symm
  | trans a b c hab _ ih₁ ih₂ => exact fun ha => (ih₁ ha).trans (ih₂ (.trans _ _ _ ha hab))

end Expr

/-! ## The variable of a cut reads the origin of its cut letter -/

section CutVar

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (X : CompressedExpansion R.signature)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R.signature.coupons → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)) (free : List ℕ) (P : DecoProgram)

variable (hws : ∀ a, (P.word a).map Prod.fst = ws.word a)

include hws in
/-- **The variable of every cut of a compiled recipe is linked to the origin of the first end of its cut letter**
(Section 12), lifted along a context: the read layer of the cut reads the cut letter at the word half of the
cap, the cuts at distinct letters of each cap. -/
theorem cutVar_endOrig :
    ∀ (r : Recipe) (vb tb : ℕ) (Φ : PosSrc → PosSrc) (Lk : List (PosSrc × PosSrc)), r.addresses.Nodup →
      WordsOK NT ws ra cutsAt segs P X carries r → (∀ w ∈ Expr.capAddrs r, ((cutsAt w).map Prod.fst).Nodup) →
      PosCtx Φ → LinksLift X ws letterCup carries tabOrig tabSteps free Φ (recipeC NT ws ra cutsAt r) vb tb Lk →
      ∀ w ∈ Expr.capAddrs r, ∀ c ∈ cutsAt w,
        Φ (endOrig NT ws ra cutsAt segs X letterCup tabOrig r vb tb ((w, c.1), false) 0) ≠ .occOut →
        ∃ v, Relation.EqvGen (fun p q => (p, q) ∈ Lk) (.var v)
          (Φ (endOrig NT ws ra cutsAt segs X letterCup tabOrig r vb tb ((w, c.1), false) 0))
  | .coupon _ _ _, _, _, _, _, _, _, _, _, _, w, hw, _, _, _ => by simp [Expr.capAddrs] at hw
  | .identity _, _, _, _, _, _, _, _, _, _, w, hw, _, _, _ => by simp [Expr.capAddrs] at hw
  | .cup _, _, _, _, _, _, _, _, _, _, w, hw, _, _, _ => by simp [Expr.capAddrs] at hw
  | .cap w', vb, tb, Φ, Lk, _, hW, hcnd, hΦ, hL, w, hw, c, hc, hne => by
      simp only [Expr.capAddrs, List.mem_singleton] at hw
      subst hw
      have hts : ∀ t ∈ (cutsAt w).map Prod.snd, ∃ x, ws.word t.2.1 = [x] ∧
          ws.word t.1 ++ ([x] ++ ws.word t.2.2) = ws.word (ra w) := by
        intro t ht
        obtain ⟨c', hc', rfl⟩ := List.mem_map.mp ht
        exact cutPieces_of_wordsOK NT ws ra cutsAt segs P X carries hws hW c' hc'
      have hlp : ∀ c' ∈ cutsAt w, letPos ws ra segs (w, c'.1) = (ws.word c'.2.1).length := fun c' hc' =>
        (letPos_cut NT ws ra cutsAt segs X carries P hws hW hc').1
      have hnd : (((cutsAt w).map Prod.snd).map fun t => (ws.word t.1).length).Nodup := by
        have hm : (((cutsAt w).map Prod.snd).map fun t => (ws.word t.1).length) =
            (cutsAt w).map fun c' => letPos ws ra segs (w, c'.1) := by
          rw [List.map_map]
          exact List.map_congr_left fun c' hc' => (hlp c' hc').symm
        rw [hm]
        have hinj : ∀ a ∈ cutsAt w, ∀ b ∈ cutsAt w, letPos ws ra segs (w, a.1) = letPos ws ra segs (w, b.1) →
            a.1 = b.1 := by
          intro a ha b hb hab
          by_contra hne'
          rcases Nat.lt_or_gt_of_ne hne' with h | h
          · have h1 := letPos_le_letPos ws ra segs w (show a.1 + 1 ≤ b.1 by omega)
            have h2 := letPos_succ ws ra segs (w, a.1) (letPos_cut NT ws ra cutsAt segs X carries P hws hW ha).2.2
            have h3 := (letPos_cut NT ws ra cutsAt segs X carries P hws hW ha).2.1
            simp only at h2 h3
            omega
          · have h1 := letPos_le_letPos ws ra segs w (show b.1 + 1 ≤ a.1 by omega)
            have h2 := letPos_succ ws ra segs (w, b.1) (letPos_cut NT ws ra cutsAt segs X carries P hws hW hb).2.2
            have h3 := (letPos_cut NT ws ra cutsAt segs X carries P hws hW hb).2.1
            simp only at h2 h3
            omega
        have hfst := hcnd w (by simp [Expr.capAddrs])
        exact List.Nodup.map_on (fun a ha b hb hab => List.inj_on_of_nodup_map hfst ha hb (hinj a ha b hb hab))
          (hfst.of_map _)
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (List.mem_map_of_mem (f := Prod.snd) hc)
      have hl := cutCap_link_read X ws letterCup carries tabOrig tabSteps free (readLetterAt NT ws) (ra w)
        ((cutsAt w).map Prod.snd) vb tb hts hnd j c.2 hj
      have horig : endOrig NT ws ra cutsAt segs X letterCup tabOrig (.cap w) vb tb ((w, c.1), false) 0 =
          .inp ((ws.word (ra w)).length + (ws.word c.2.1).length) := by
        simp only [endOrig, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hlp c hc]
      refine ⟨vb + j, ?_⟩
      have h := hL.rel (a := .var (vb + j)) (b := .inp ((ws.word (ra w)).length + (ws.word c.2.1).length)) hl
        (by rw [hΦ.var]; exact PosSrc.noConfusion) (by rw [← horig]; exact hne)
      rwa [hΦ.var, ← horig] at h
  | .comp f g, vb, tb, Φ, Lk, hnd, hW, hcnd, hΦ, hL, w, hw, c, hc, hne => by
      have hor := (Bool.or_eq_false_iff.mp (occRead_recipeC NT ws ra cutsAt carries f g)).1
      rcases List.mem_append.mp hw with hwf | hwg
      · have haf : w ∈ f.addresses := Expr.capAddrs_sub f w hwf
        have he : endOrig NT ws ra cutsAt segs X letterCup tabOrig (.comp f g) vb tb ((w, c.1), false) 0 =
            endOrig NT ws ra cutsAt segs X letterCup tabOrig f vb tb ((w, c.1), false) 0 := by
          simp only [endOrig, haf, ↓reduceIte]
        rw [he] at hne ⊢
        exact cutVar_endOrig f vb tb Φ Lk (List.nodup_append.mp hnd).1 hW.1
          (fun w' hw' => hcnd w' (List.mem_append_left _ hw')) hΦ (hL.comp_left hor) w hwf c hc hne
      · have hag : w ∈ g.addresses := Expr.capAddrs_sub g w hwg
        have haf : w ∉ f.addresses := fun h => List.disjoint_of_nodup_append hnd h hag
        have he : endOrig NT ws ra cutsAt segs X letterCup tabOrig (.comp f g) vb tb ((w, c.1), false) 0 =
            PosSrc.through (outOrigins X ws letterCup tabOrig (recipeC NT ws ra cutsAt f) vb tb)
              (endOrig NT ws ra cutsAt segs X letterCup tabOrig g (vb + nVars (recipeC NT ws ra cutsAt f))
                (tb + nTurns X ws letterCup (recipeC NT ws ra cutsAt f)) ((w, c.1), false) 0) := by
          simp only [endOrig, haf, ↓reduceIte]
        rw [he] at hne ⊢
        exact cutVar_endOrig g _ _ (Φ ∘ PosSrc.through (outOrigins X ws letterCup tabOrig
          (recipeC NT ws ra cutsAt f) vb tb)) Lk (List.nodup_append.mp hnd).2.1 hW.2.1
          (fun w' hw' => hcnd w' (List.mem_append_right _ hw')) (hΦ.through _) (hL.comp_right hΦ hor) w hwg c hc hne
  | .tensor f g, vb, tb, Φ, Lk, hnd, hW, hcnd, hΦ, hL, w, hw, c, hc, hne => by
      rcases List.mem_append.mp hw with hwf | hwg
      · have haf : w ∈ f.addresses := Expr.capAddrs_sub f w hwf
        have he : endOrig NT ws ra cutsAt segs X letterCup tabOrig (.tensor f g) vb tb ((w, c.1), false) 0 =
            endOrig NT ws ra cutsAt segs X letterCup tabOrig f vb tb ((w, c.1), false) 0 := by
          simp only [endOrig, haf, ↓reduceIte]
        rw [he] at hne ⊢
        exact cutVar_endOrig f vb tb Φ Lk (List.nodup_append.mp hnd).1 hW.1
          (fun w' hw' => hcnd w' (List.mem_append_left _ hw')) hΦ hL.tensor_left w hwf c hc hne
      · have hag : w ∈ g.addresses := Expr.capAddrs_sub g w hwg
        have haf : w ∉ f.addresses := fun h => List.disjoint_of_nodup_append hnd h hag
        have he : endOrig NT ws ra cutsAt segs X letterCup tabOrig (.tensor f g) vb tb ((w, c.1), false) 0 =
            PosSrc.shiftInp (inLen ws (recipeC NT ws ra cutsAt f))
              (endOrig NT ws ra cutsAt segs X letterCup tabOrig g (vb + nVars (recipeC NT ws ra cutsAt f))
                (tb + nTurns X ws letterCup (recipeC NT ws ra cutsAt f)) ((w, c.1), false) 0) := by
          simp only [endOrig, haf, ↓reduceIte]
        rw [he] at hne ⊢
        exact cutVar_endOrig g _ _ (Φ ∘ PosSrc.shiftInp (inLen ws (recipeC NT ws ra cutsAt f))) Lk
          (List.nodup_append.mp hnd).2.1 hW.2 (fun w' hw' => hcnd w' (List.mem_append_right _ hw')) (hΦ.shiftInp _)
          hL.tensor_right w hwg c hc hne

end CutVar

/-! ## The ends of a route owner reach its outputs or the text -/

section Reach

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm) (P : DecoProgram)
  (X : CompressedExpansion R.signature)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R.signature.coupons → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm)) (rail : Letter → Bool)
  (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm) → Prop)
  (ws0 : WordProgram) (listOne : ℕ → Bool) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind)
  (chartL : ℕ → Bool) (lab : ℕ → List LabelSeg)

variable (hws : ∀ a, (P.word a).map Prod.fst = ws.word a)

include hws in
/-- **The origins of two ends of one cut strand off the rails are joined by the links off the pairs of the cuts**,
at the route: the strand meets the letters of its first end only, closed under the strands. -/
theorem endOrig_joined_of_cutLinked {r : Recipe}
    (F : OwnerStartFacts NT ws ra cutsAt segs cw cv P X letterCup carries tabOrig tabSteps tabV rail TableOK ws0 listOne
      transportLabel coreOf chartL lab r)
    {e₀ e : (ℕ × ℕ) × Bool} (hpos : e₀.1 ∈ Expr.positions ws0 r) (hoff : rail (Expr.letterOf ws0 e₀.1) = false)
    (hCL : Expr.CutLinked ws0 listOne (letterSrcAt transportLabel coreOf)
      (Expr.ownerCut ws0 listOne (letterSrcAt transportLabel coreOf) rail r) r e₀ e) :
    e.1 ∈ Expr.positions ws0 r ∧
      endOrig NT ws ra cutsAt segs X letterCup tabOrig r 0 0 e₀ 0 ≠ .occOut ∧
      endOrig NT ws ra cutsAt segs X letterCup tabOrig r 0 0 e 0 ≠ .occOut ∧
      Relation.EqvGen (fun p q => (p, q) ∈ strandStepsF X ws letterCup carries tabOrig tabSteps
          ((passCuts NT ws ra cutsAt segs cw cv X letterCup r 0 0 0 []).map Prod.snd) (recipeC NT ws ra cutsAt r) 0 0)
        (endOrig NT ws ra cutsAt segs X letterCup tabOrig r 0 0 e₀ 0)
        (endOrig NT ws ra cutsAt segs X letterCup tabOrig r 0 0 e 0) := by
  set tsrc := letterSrcAt transportLabel coreOf with htsrc
  have hletOne : ∀ x ∈ Expr.positions ws0 r, letLen ws ra segs x = 1 := by
    intro x hx
    obtain ⟨a, ha, hxa⟩ := List.mem_flatMap.mp hx
    obtain ⟨rfl, hlt⟩ := (Expr.mem_posWord ws0).mp hxa
    exact letLen_eq_one ws ra segs (F.readers.one _ ha) (by rw [F.readers.len _ ha]; exact hlt)
  have hT : ∀ w ∈ Expr.capAddrs r, cutsAt w ≠ [] →
      nTurns X ws letterCup (.cap (ra w, false)) = (ws.word (ra w)).length + (ws.word (ra w)).length := by
    intro w hw hne'
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hne'
    exact F.capTurns _ ((Expr.mem_circleCutsOf ws0 listOne tsrc rail).mp (F.cuts w hw c hc)).1
  have hCF := capsFree_passCuts NT ws ra cutsAt segs cw cv X letterCup carries P hws r 0 0 0 []
    ((passCuts NT ws ra cutsAt segs cw cv X letterCup r 0 0 0 []).map Prod.snd) F.words hT fun j hj _ _ => hj
  have hlink : Expr.Linked ws0 listOne tsrc r e₀.1 e.1 := Expr.linked_of_cutLinked hCL
  have hoffAll := Expr.offRails_of_letter F.labTyped F.typed F.cont F.railDual hoff
  have hnr : ∀ y, Expr.Linked ws0 listOne tsrc r e₀.1 y → rail (Expr.letterOf ws0 y) = false := fun y hy =>
    hoffAll (y, false) (Expr.eqvGen_ends ws0 listOne tsrc F.nodup hy e₀.2 false)
  have hS : ∀ y z, Expr.Linked ws0 listOne tsrc r e₀.1 y → Expr.Linked ws0 listOne tsrc r y z →
      Expr.Linked ws0 listOne tsrc r e₀.1 z := fun _ _ hy hyz => .trans _ _ _ hy hyz
  have hTJ : TablesJoin NT ws ra cutsAt segs X letterCup carries tabOrig tabSteps
      ((passCuts NT ws ra cutsAt segs cw cv X letterCup r 0 0 0 []).map Prod.snd) ws0 listOne tsrc
      (Expr.Linked ws0 listOne tsrc r e₀.1) r := fun c' hc' vb tb e1 e1' h he =>
    F.joins _ c' hc' vb tb e1 e1' h (hnr _ he)
  have hocc : ∀ c' ∈ recipeTriples r, ∀ y : ℕ × ℕ, y.1 = c'.2.2 → Expr.Linked ws0 listOne tsrc r e₀.1 y →
      ∀ k < letLen ws ra segs y, ∀ vb tb, CouponOutOK NT ws ra segs X letterCup tabOrig ws0 listOne tsrc c' y k vb tb :=
    fun c' hc' y hy hSy => by
      obtain ⟨b, -, hyb⟩ := List.mem_flatMap.mp (Expr.positions_of_linked ws0 listOne tsrc hSy hpos)
      obtain ⟨hb1, hb2⟩ := (Expr.mem_posWord ws0).mp hyb
      exact F.outs c' hc' y hy (by rw [hb1]; exact hb2) (hnr y hSy)
  have hcap : ∀ y, Expr.Linked ws0 listOne tsrc r e₀.1 y → y.1 ∈ Expr.capAddrs r →
      ¬ Expr.ownerCut ws0 listOne tsrc rail r y → y.2 ∉ (cutsAt y.1).map Prod.fst ∧
        nTurns X ws letterCup (.cap (ra y.1, false)) = (ws.word (ra y.1)).length + (ws.word (ra y.1)).length := by
    intro y hSy hya hnc
    refine ⟨fun hm => ?_, ?_⟩
    · obtain ⟨c', hc', he⟩ := List.mem_map.mp hm
      have := F.cuts y.1 hya c' hc'
      rw [he] at this
      exact hnc ⟨hya, Or.inl this⟩
    · have hyp := Expr.positions_of_linked ws0 listOne tsrc hSy hpos
      obtain ⟨b, -, hyb⟩ := List.mem_flatMap.mp hyp
      obtain ⟨hb1, hb2⟩ := (Expr.mem_posWord ws0).mp hyb
      exact F.capTurns y ((Expr.mem_capLetters ws0 rail).mpr ⟨hya, by rw [hb1]; exact hb2, hnr y hSy⟩)
  have hposE : e.1 ∈ Expr.positions ws0 r := Expr.positions_of_linked ws0 listOne tsrc hlink hpos
  have hne : ∀ e' : (ℕ × ℕ) × Bool, Expr.Linked ws0 listOne tsrc r e₀.1 e'.1 → e'.1 ∈ Expr.positions ws0 r →
      endOrig NT ws ra cutsAt segs X letterCup tabOrig r 0 0 e' 0 ≠ .occOut := fun e' hl hp =>
    endOrig_ne_occOut NT ws ra cutsAt segs X letterCup tabOrig ws0 P carries listOne tsrc hws
      (Expr.Linked ws0 listOne tsrc r e₀.1) r F.nodup F.readers.len F.words F.outLen hS hocc 0 0 e' 0 hp hl
      (by rw [hletOne _ hp]; omega)
  obtain ⟨φ, -, hk⟩ := endOrig_cutLinked NT ws ra cutsAt segs X letterCup carries tabOrig tabSteps
    ((passCuts NT ws ra cutsAt segs cw cv X letterCup r 0 0 0 []).map Prod.snd) ws0 P listOne tsrc hws
    (Expr.ownerCut ws0 listOne tsrc rail r) (Expr.Linked ws0 listOne tsrc r e₀.1) F.nodup F.readers.len F.words
    F.outLen hS hocc hTJ hcap hCF hpos (Relation.EqvGen.refl e₀.1) hCL
  have h0 := hk 0 (by rw [hletOne _ hpos]; omega)
  rw [hletOne _ hpos, show flipOff φ 1 0 = 0 by cases φ <;> rfl] at h0
  exact ⟨hposE, hne e₀ (.refl _) hpos, hne e hlink hposE, h0⟩

include hws in
/-- **The origin of every end of a letter of a route owner off the rails reaches an output letter or a text variable**
along links off the pairs of the cuts (Lemma 14.34: every strand has a start, at an end or at a cut of a circle): when
the inputs of its tables left free inside them are current arguments of transports, the cuts of its circles are cuts of
its caps, at distinct letters of each cap, and its words have as many compiled letters as letters. -/
theorem endOrig_reach {r : Recipe}
    (F : OwnerStartFacts NT ws ra cutsAt segs cw cv P X letterCup carries tabOrig tabSteps tabV rail TableOK ws0 listOne
      transportLabel coreOf chartL lab r)
    (hwl : ∀ a ∈ r.addresses, (ws.word (ra a)).length = (ws0.word a).length)
    (hDead : ∀ c ∈ recipeTriples r, listOne c.1 = true → ∀ j < (ws0.word c.2.1).length,
      Expr.joinPartner ws0 listOne (letterSrcAt transportLabel coreOf) r ((c.2.1, j), true) = none →
      rail (Expr.letterOf ws0 (c.2.1, j)) = false → ¬ (c.1 = transportLabel ∧ j + 1 = (ws0.word c.2.1).length) →
      ∃ g, Expr.joinPartner ws0 listOne (letterSrcAt transportLabel coreOf) r g = none ∧
        Expr.EndLinked ws0 listOne (letterSrcAt transportLabel coreOf) r ((c.2.1, j), true) g ∧
        (g ∈ Expr.tgtEnds ws0 r ∨ ∃ c' ∈ recipeTriples r, ReaderEnd NT rail ws0 transportLabel c' g.1 g.2))
    (hcutAll : ∀ y ∈ Expr.circleCutsOf ws0 listOne (letterSrcAt transportLabel coreOf) rail r,
      ∃ c ∈ cutsAt y.1, c.1 = y.2)
    (hcnd : ∀ w ∈ Expr.capAddrs r, ((cutsAt w).map Prod.fst).Nodup)
    {e : (ℕ × ℕ) × Bool} (hpos : e.1 ∈ Expr.positions ws0 r) (hoff : rail (Expr.letterOf ws0 e.1) = false) :
    (∃ K < (Expr.tgtPos ws0 r).length, Relation.EqvGen (StrandLinkF X ws letterCup carries tabOrig tabSteps
        ((passCuts NT ws ra cutsAt segs cw cv X letterCup r 0 0 0 []).map Prod.snd) (recipeC NT ws ra cutsAt r))
      (.inl (endOrig NT ws ra cutsAt segs X letterCup tabOrig r 0 0 e 0)) (.inr K)) ∨
    ∃ v, Relation.EqvGen (StrandLinkF X ws letterCup carries tabOrig tabSteps
        ((passCuts NT ws ra cutsAt segs cw cv X letterCup r 0 0 0 []).map Prod.snd) (recipeC NT ws ra cutsAt r))
      (.inl (endOrig NT ws ra cutsAt segs X letterCup tabOrig r 0 0 e 0)) (.inl (.var v)) := by
  classical
  set tsrc := letterSrcAt transportLabel coreOf with htsrc
  set fr := (passCuts NT ws ra cutsAt segs cw cv X letterCup r 0 0 0 []).map Prod.snd with hfr
  have hl0 : ([] : List AccTerm).length = (r.segSrc segs ra).length := by rw [F.src]; rfl
  have hletOne : ∀ x ∈ Expr.positions ws0 r, letLen ws ra segs x = 1 := by
    intro x hx
    obtain ⟨a, ha, hxa⟩ := List.mem_flatMap.mp hx
    obtain ⟨rfl, hlt⟩ := (Expr.mem_posWord ws0).mp hxa
    exact letLen_eq_one ws ra segs (F.readers.one _ ha) (by rw [F.readers.len _ ha]; exact hlt)
  have hoffAll := Expr.offRails_of_letter F.labTyped F.typed F.cont F.railDual (e := e) hoff
  -- the origin of an end read by a variable is linked to the variable
  have hread : ∀ c ∈ recipeTriples r, ∀ y b, ReaderEnd NT rail ws0 transportLabel c y b →
      endOrig NT ws ra cutsAt segs X letterCup tabOrig r 0 0 (y, b) 0 ≠ .occOut →
      ∃ v, Relation.EqvGen (StrandLinkF X ws letterCup carries tabOrig tabSteps fr (recipeC NT ws ra cutsAt r))
        (.inl (endOrig NT ws ra cutsAt segs X letterCup tabOrig r 0 0 (y, b) 0)) (.inl (.var v)) := by
    intro c hc y b hy hne
    obtain ⟨e', -, -, hlink⟩ := readerEnd_entry NT ws ra cutsAt segs cw cv P X letterCup carries tabOrig tabSteps fr
      tabV rail TableOK ws0 transportLabel coreOf chartL hws F.fresh F.inFlags r 0 0 0 [] id _ F.nodup F.occEmpty
      F.words F.atoms hl0 F.readers posCtx_id (linksLift_self X ws letterCup carries tabOrig tabSteps _ _ 0 0) c hc y b
      hy
    exact ⟨e'.2.2, .symm _ _ (eqvGen_strandLinkF_inl ws X letterCup carries tabOrig tabSteps _ _ (hlink hne))⟩
  by_cases hin : Expr.InnerLetter ws0 listOne tsrc r e.1
  · -- a circle: its cut
    obtain ⟨z, hz, hez⟩ := Expr.exists_capLetter_of_inner (ws := ws0) (listOne := listOne) (tsrc := tsrc)
      (rail := rail) F.nodup F.labTyped F.typed F.cont F.railDual ⟨hpos, hoff⟩ hin
    obtain ⟨y, hy, hzy⟩ := Expr.exists_circleCut ws0 listOne tsrc rail hz (hin.of_linked ws0 listOne tsrc hez)
    have hey : Expr.Linked ws0 listOne tsrc r e.1 y := .trans _ _ _ hez hzy
    have hnr : ∀ y', Expr.Linked ws0 listOne tsrc r y y' → rail (Expr.letterOf ws0 y') = false := fun y' hy' =>
      hoffAll (y', false) (Expr.eqvGen_ends ws0 listOne tsrc F.nodup (.trans _ _ _ hey hy') e.2 false)
    have hposy : y ∈ Expr.positions ws0 r := Expr.positions_of_linked ws0 listOne tsrc hey hpos
    have hoffy : rail (Expr.letterOf ws0 y) = false := hnr y (.refl _)
    have hone : ∀ e', Expr.EndLinked ws0 listOne tsrc r (y, false) e' →
        Expr.ownerCut ws0 listOne tsrc rail r e'.1 → e'.1 = y := by
      rintro e' he' ⟨-, hc | hc⟩
      · exact (Expr.eq_of_circleCuts_linked ws0 listOne tsrc rail hy hc (Expr.linked_of_endLinked he')).symm
      · rw [hnr _ (Expr.linked_of_endLinked he')] at hc
        exact absurd hc Bool.false_ne_true
    have hyE : Expr.EndLinked ws0 listOne tsrc r (y, false) e :=
      Expr.eqvGen_ends ws0 listOne tsrc F.nodup (.symm _ _ hey) false e.2
    have hCL : Expr.CutLinked ws0 listOne tsrc (Expr.ownerCut ws0 listOne tsrc rail r) r (y, false) e := by
      rcases Expr.cutLinked_of_circle ws0 listOne tsrc hone hyE with h | h
      · exact h
      · exact .trans _ _ _ (Expr.cutLinked_circleCut ws0 listOne tsrc rail F.nodup F.once F.cont hy hnr false) h
    obtain ⟨-, hne0, -, hj⟩ := endOrig_joined_of_cutLinked NT ws ra cutsAt segs cw cv P X letterCup carries tabOrig
      tabSteps tabV rail TableOK ws0 listOne transportLabel coreOf chartL lab hws F hposy hoffy hCL
    obtain ⟨c, hc, hcy⟩ := hcutAll y hy
    have hyc : y = (y.1, c.1) := by rw [hcy]
    have hya : y.1 ∈ Expr.capAddrs r := ((Expr.mem_capLetters ws0 rail).mp
      ((Expr.mem_circleCutsOf ws0 listOne tsrc rail).mp hy).1).1
    rw [hyc] at hne0 hj
    obtain ⟨v, hv⟩ := cutVar_endOrig NT ws ra cutsAt segs X letterCup carries tabOrig tabSteps fr P hws r 0 0 id
      (strandStepsF X ws letterCup carries tabOrig tabSteps fr (recipeC NT ws ra cutsAt r) 0 0) F.nodup F.words hcnd
      posCtx_id (linksLift_self X ws letterCup carries tabOrig tabSteps _ _ 0 0) y.1 hya c hc hne0
    exact Or.inr ⟨v, eqvGen_strandLinkF_inl ws X letterCup carries tabOrig tabSteps _ _
      (.trans _ _ _ (.symm _ _ hj) (.symm _ _ hv))⟩
  · -- a strand with an end without a partner
    simp only [Expr.InnerLetter, not_forall, not_not] at hin
    obtain ⟨y, hey, b, hfree⟩ := hin
    -- the origin of an end without a partner on the strand of `e` is joined to the origin of `e`
    have fromFree : ∀ g, Expr.joinPartner ws0 listOne tsrc r g = none → Expr.EndLinked ws0 listOne tsrc r e g →
        g.1 ∈ Expr.positions ws0 r ∧ rail (Expr.letterOf ws0 g.1) = false ∧
        endOrig NT ws ra cutsAt segs X letterCup tabOrig r 0 0 g 0 ≠ .occOut ∧
        Relation.EqvGen (StrandLinkF X ws letterCup carries tabOrig tabSteps fr (recipeC NT ws ra cutsAt r))
          (.inl (endOrig NT ws ra cutsAt segs X letterCup tabOrig r 0 0 e 0))
          (.inl (endOrig NT ws ra cutsAt segs X letterCup tabOrig r 0 0 g 0)) := by
      intro g hg hEg
      have hposg : g.1 ∈ Expr.positions ws0 r := Expr.mem_positions_of_endLinked hEg hpos
      have hoffg : rail (Expr.letterOf ws0 g.1) = false := hoffAll _ hEg
      have hoffG := Expr.offRails_of_letter F.labTyped F.typed F.cont F.railDual (e := g) hoffg
      have hCL : Expr.CutLinked ws0 listOne tsrc (Expr.ownerCut ws0 listOne tsrc rail r) r g e :=
        Expr.cutLinked_of_endLinked (fun e'' h => Expr.not_ownerCut_of_free hg hoffG h) (.symm _ _ hEg)
      obtain ⟨-, hne0, -, hj⟩ := endOrig_joined_of_cutLinked NT ws ra cutsAt segs cw cv P X letterCup carries tabOrig
        tabSteps tabV rail TableOK ws0 listOne transportLabel coreOf chartL lab hws F hposg hoffg hCL
      exact ⟨hposg, hoffg, hne0, .symm _ _ (eqvGen_strandLinkF_inl ws X letterCup carries tabOrig tabSteps _ _ hj)⟩
    -- an end of the target or an end read by a variable reaches an output letter or a variable
    have fromGood : ∀ g, Expr.joinPartner ws0 listOne tsrc r g = none → Expr.EndLinked ws0 listOne tsrc r e g →
        (g ∈ Expr.tgtEnds ws0 r ∨ ∃ c' ∈ recipeTriples r, ReaderEnd NT rail ws0 transportLabel c' g.1 g.2) →
        (∃ K < (Expr.tgtPos ws0 r).length, Relation.EqvGen (StrandLinkF X ws letterCup carries tabOrig tabSteps fr
            (recipeC NT ws ra cutsAt r)) (.inl (endOrig NT ws ra cutsAt segs X letterCup tabOrig r 0 0 e 0)) (.inr K)) ∨
        ∃ v, Relation.EqvGen (StrandLinkF X ws letterCup carries tabOrig tabSteps fr (recipeC NT ws ra cutsAt r))
          (.inl (endOrig NT ws ra cutsAt segs X letterCup tabOrig r 0 0 e 0)) (.inl (.var v)) := by
      intro g hg hEg hgood
      obtain ⟨hposg, -, hne0, hjF⟩ := fromFree g hg hEg
      rcases hgood with ht | ⟨c', hc', hrd⟩
      · obtain ⟨K, hK⟩ := List.mem_iff_getElem?.mp ht
        unfold Expr.tgtEnds at hK
        rw [List.getElem?_map] at hK
        obtain ⟨⟨x, a⟩, hxa, he⟩ := Option.map_eq_some_iff.mp hK
        obtain ⟨g1, g2⟩ := g
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        have hKl : K < (Expr.tgtPos ws0 r).length := (List.getElem?_eq_some_iff.mp hxa).1
        have hall : ∀ xa ∈ Expr.tgtPos ws0 r, letLen ws ra segs xa.1 = 1 := fun xa hxa =>
          hletOne _ (Expr.tgtPos_mem ws0 r xa hxa)
        have ho := endOrig_tgt NT ws ra cutsAt segs X letterCup tabOrig ws0 P carries hws r F.nodup F.readers.len
          F.words F.outLen 0 0 K x a hxa 0 (by rw [hletOne _ hposg]; omega)
        rw [runStart_one ws ra segs hall hKl.le, hletOne _ hposg, show flipOff a 1 0 = 0 by cases a <;> rfl,
          Nat.add_zero] at ho
        refine Or.inl ⟨K, hKl, .trans _ _ _ hjF (.symm _ _ (.rel _ _ ?_))⟩
        exact ⟨by rw [F.outLetters]; exact hKl, hne0, ho.symm⟩
      · obtain ⟨v, hv⟩ := hread c' hc' g.1 g.2 hrd hne0
        exact Or.inr ⟨v, .trans _ _ _ hjF hv⟩
    have hEf : Expr.EndLinked ws0 listOne tsrc r e (y, b) := Expr.eqvGen_ends ws0 listOne tsrc F.nodup hey e.2 b
    obtain ⟨hposf, hofff, -, -⟩ := fromFree (y, b) hfree hEf
    rcases Expr.free_cases ws0 listOne tsrc r F.typed (y, b) hposf hfree with hs | ht | ⟨c, hc, hinside⟩
    · rw [F.srcEnds] at hs
      exact absurd hs List.not_mem_nil
    · exact fromGood (y, b) hfree hEf (Or.inl ht)
    · rcases hinside with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · -- an output inside its coupon: an occurrence or the new current of a transport, read by a variable
        rcases Expr.outEnd_reader F.nodup F.freeOut hfree hposf hofff ⟨c, hc, h1, h2⟩ with
          ⟨c', hc', hl, h1', h2', h3'⟩ | ⟨c', hc', h0, h1', h2', h3', h4'⟩
        · exact fromGood (y, b) hfree hEf (Or.inr ⟨c', hc',
            Or.inl ⟨(F.listOneEq c' hc').symm.trans hl, h1', h2', h3', hofff⟩⟩)
        · exact fromGood (y, b) hfree hEf (Or.inr ⟨c', hc', Or.inr (Or.inl ⟨h0, h1', h2', h3', h4'⟩)⟩)
      · -- an input inside its coupon
        obtain ⟨y1, j⟩ := y
        simp only at h1 h2
        subst h1 h2
        have hjl : j < (ws0.word c.2.1).length := by
          obtain ⟨w, -, hxw⟩ := List.mem_flatMap.mp hposf
          obtain ⟨hw, hlt⟩ := (Expr.mem_posWord ws0).mp hxw
          simp only at hw hlt
          rw [hw]; exact hlt
        cases hL : listOne c.1
        · have hE := F.occEmpty c hc ((F.listOneEq c hc).symm.trans hL)
          have hwl' := hwl c.2.1 (recipeTriples_addresses r c hc).1
          rw [hE] at hwl'
          simp at hwl'
          omega
        · by_cases harg : c.1 = transportLabel ∧ j + 1 = (ws0.word c.2.1).length
          · exact fromGood ((c.2.1, j), true) hfree hEf (Or.inr ⟨c, hc, Or.inr (Or.inr ⟨harg.1, rfl, harg.2, rfl⟩)⟩)
          · obtain ⟨g, hg, hfg, hgood⟩ := hDead c hc hL j hjl hfree hofff harg
            exact fromGood g hg (.trans _ _ _ hEf hfg) hgood

include hws in
/-- **The turn slots of a route owner are joined to its outputs or to the text** (Lemma 14.34, the turn-slot clause):
every turn slot lies on the strand of a letter off the rails (`turn_endOrig`), whose end reaches an output letter or a
text variable (`endOrig_reach`); when the turn slots of its coupons lie on their output letters off the rails or are
read by the text, its cups are cups of words off the rails, and its caps read two slots per letter of words off the
rails or none. -/
theorem ownerTurnsJoinedL {r : Recipe}
    (F : OwnerStartFacts NT ws ra cutsAt segs cw cv P X letterCup carries tabOrig tabSteps tabV rail TableOK ws0 listOne
      transportLabel coreOf chartL lab r)
    (hDead : ∀ c ∈ recipeTriples r, listOne c.1 = true → ∀ j < (ws0.word c.2.1).length,
      Expr.joinPartner ws0 listOne (letterSrcAt transportLabel coreOf) r ((c.2.1, j), true) = none →
      rail (Expr.letterOf ws0 (c.2.1, j)) = false → ¬ (c.1 = transportLabel ∧ j + 1 = (ws0.word c.2.1).length) →
      ∃ g, Expr.joinPartner ws0 listOne (letterSrcAt transportLabel coreOf) r g = none ∧
        Expr.EndLinked ws0 listOne (letterSrcAt transportLabel coreOf) r ((c.2.1, j), true) g ∧
        (g ∈ Expr.tgtEnds ws0 r ∨ ∃ c' ∈ recipeTriples r, ReaderEnd NT rail ws0 transportLabel c' g.1 g.2))
    (hcutAll : ∀ y ∈ Expr.circleCutsOf ws0 listOne (letterSrcAt transportLabel coreOf) rail r,
      ∃ c ∈ cutsAt y.1, c.1 = y.2)
    (hcnd : ∀ w ∈ Expr.capAddrs r, ((cutsAt w).map Prod.fst).Nodup)
    (hTT : ∀ c ∈ recipeTriples r, TableTurnsAt NT ws ra cutsAt segs X letterCup carries tabOrig tabSteps ws0
      (fun x => x ∈ Expr.positions ws0 r ∧ rail (Expr.letterOf ws0 x) = false) c)
    (hcup : ∀ w ∈ Expr.cupAddrs r, ∀ j < (ws0.word w).length, rail (Expr.letterOf ws0 (w, j)) = false)
    (hcap : ∀ w ∈ Expr.capAddrs r, nTurns X ws letterCup (.cap (ra w, false)) = 0 ∨
      (nTurns X ws letterCup (.cap (ra w, false)) = (ws.word (ra w)).length + (ws.word (ra w)).length ∧
        ∀ j < (ws0.word w).length, rail (Expr.letterOf ws0 (w, j)) = false)) :
    TurnsJoinedL (StrandLink X ws letterCup carries tabOrig tabSteps (recipeC NT ws ra cutsAt r))
      (nTurns X ws letterCup (recipeC NT ws ra cutsAt r)) (Expr.tgtPos ws0 r).length := by
  classical
  set tsrc := letterSrcAt transportLabel coreOf with htsrc
  set c := recipeC NT ws ra cutsAt r with hc
  have hdeco := wordsOK_atom r F.words
  have hwl : ∀ a ∈ r.addresses, (ws.word (ra a)).length = (ws0.word a).length := by
    intro a ha
    have h1 := congrArg List.length (hdeco a ha)
    rw [length_segDecoWord_segWidth ws P hws] at h1
    have hP : (P.word (ra a)).length = (ws.word (ra a)).length := by rw [← hws, List.length_map]
    rw [← hP, ← h1, ← F.readers.len a ha]
    have : (segs (ra a)).map (segWidth ws) = List.replicate (segs (ra a)).length 1 :=
      List.eq_replicate_iff.mpr ⟨by simp, fun b hb => by
        obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hb
        exact F.readers.one a ha σ hσ⟩
    rw [this, List.sum_replicate, smul_eq_mul, Nat.mul_one]
  have hone : ∀ x ∈ Expr.positions ws0 r, letPos ws ra segs x = x.2 ∧ letLen ws ra segs x = 1 := by
    intro x hx
    obtain ⟨a, ha, hxa⟩ := List.mem_flatMap.mp hx
    obtain ⟨rfl, hlt⟩ := (Expr.mem_posWord ws0).mp hxa
    exact ⟨letPos_eq_index ws ra segs (F.readers.one _ ha) (by rw [F.readers.len _ ha]; omega),
      letLen_eq_one ws ra segs (F.readers.one _ ha) (by rw [F.readers.len _ ha]; exact hlt)⟩
  -- the origins of the ends of the letters off the rails are no outputs of occurrences
  set S : ℕ × ℕ → Prop := fun x => x ∈ Expr.positions ws0 r ∧ rail (Expr.letterOf ws0 x) = false with hSdef
  have hS : ∀ x y, S x → Expr.Linked ws0 listOne tsrc r x y → S y := fun x y hx hxy =>
    ⟨Expr.positions_of_linked ws0 listOne tsrc hxy hx.1,
      (Expr.rail_eq_of_linked (ws := ws0) (listOne := listOne) (tsrc := tsrc) (rail := rail) F.labTyped F.typed
        F.cont F.railDual hxy).symm.trans hx.2⟩
  have hocc : ∀ c' ∈ recipeTriples r, ∀ y : ℕ × ℕ, y.1 = c'.2.2 → S y →
      ∀ k < letLen ws ra segs y, ∀ vb tb, CouponOutOK NT ws ra segs X letterCup tabOrig ws0 listOne tsrc c' y k vb tb :=
    fun c' hc' y hy hSy k hk vb tb => by
      obtain ⟨a, -, hya⟩ := List.mem_flatMap.mp hSy.1
      obtain ⟨ha, hlt⟩ := (Expr.mem_posWord ws0).mp hya
      exact F.outs c' hc' y hy (by rw [ha]; exact hlt) hSy.2 k hk vb tb
  have hne : ∀ e : (ℕ × ℕ) × Bool, ∀ k, e.1 ∈ Expr.positions ws0 r → S e.1 →
      k < letLen ws ra segs e.1 → id (endOrig NT ws ra cutsAt segs X letterCup tabOrig r 0 0 e k) ≠ .occOut :=
    fun e k he hSe hk => endOrig_ne_occOut NT ws ra cutsAt segs X letterCup tabOrig ws0 P carries listOne tsrc hws
      S r F.nodup F.readers.len F.words F.outLen hS hocc 0 0 e k he hSe hk
  refine ⟨fun i => if h : ∃ K < (Expr.tgtPos ws0 r).length,
      Relation.EqvGen (StrandLink X ws letterCup carries tabOrig tabSteps c) (.inl (.turn i)) (.inr K)
    then h.choose else 0, fun i hi => ?_⟩
  have hT1 := turn_endOrig NT ws ra cutsAt segs X letterCup carries tabOrig tabSteps ws0 P S hws r 0 0 id
    (strandStepsF X ws letterCup carries tabOrig tabSteps [] c 0 0) F.nodup F.words hone hwl posCtx_id
    (linksLift_self X ws letterCup carries tabOrig tabSteps _ _ 0 0) hTT
    (fun w hw j hj => ⟨List.mem_flatMap.mpr ⟨w, Expr.cupAddrs_sub r w hw, (Expr.mem_posWord ws0).mpr ⟨rfl, hj⟩⟩,
      hcup w hw j hj⟩)
    (fun w hw => (hcap w hw).imp_right fun h => ⟨h.1, fun j hj =>
      ⟨List.mem_flatMap.mpr ⟨w, Expr.capAddrs_sub r w hw, (Expr.mem_posWord ws0).mpr ⟨rfl, hj⟩⟩, h.2 j hj⟩⟩) hne i hi
  have toFull : ∀ {a b : PosSrc}, Relation.EqvGen (fun p q => (p, q) ∈
      strandStepsF X ws letterCup carries tabOrig tabSteps [] c 0 0) a b →
      Relation.EqvGen (StrandLink X ws letterCup carries tabOrig tabSteps c) (.inl a) (.inl b) := fun h =>
    eqvGen_strandLink_of_F X ws letterCup carries tabOrig tabSteps [] c
      (eqvGen_strandLinkF_inl ws X letterCup carries tabOrig tabSteps [] c h)
  rcases hT1 with ⟨e, k, he, hoff, hk, hrel⟩ | ⟨v, hv⟩
  · have hk0 : k = 0 := by rw [(hone e.1 he).2] at hk; omega
    subst hk0
    simp only [Nat.zero_add, id] at hrel
    have hrel' := toFull hrel
    rcases endOrig_reach NT ws ra cutsAt segs cw cv P X letterCup carries tabOrig tabSteps tabV rail TableOK ws0
      listOne transportLabel coreOf chartL lab hws F hwl hDead hcutAll hcnd he hoff.2 with ⟨K, hK, hKr⟩ | ⟨v, hv⟩
    · left
      have hex : ∃ K < (Expr.tgtPos ws0 r).length,
          Relation.EqvGen (StrandLink X ws letterCup carries tabOrig tabSteps c) (.inl (.turn i)) (.inr K) :=
        ⟨K, hK, .trans _ _ _ hrel' (eqvGen_strandLink_of_F X ws letterCup carries tabOrig tabSteps _ c hKr)⟩
      simp only [dite_eq_left hex]
      exact ⟨hex.choose_spec.1, Or.inl hex.choose_spec.2⟩
    · right
      exact ⟨v, .trans _ _ _ hrel' (eqvGen_strandLink_of_F X ws letterCup carries tabOrig tabSteps _ c hv)⟩
  · right
    exact ⟨v, toFull (by simpa using hv)⟩

end Reach

end SymPlGH.Record.Direct
