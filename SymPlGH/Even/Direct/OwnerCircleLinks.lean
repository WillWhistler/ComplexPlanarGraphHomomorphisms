module

public import SymPlGH.Even.Direct.RecipeEndLinks
public import SymPlGH.Even.Direct.OwnerCircleCuts

/-!
# The variable of the cut of a circle is linked to the slot of its return

Lemmas 14.34 and 14.36 (the circle returns to its cut).

A circle inside an owner recipe is cut at its first read cap letter and read there; the two ends of the cut lie on one
cut strand (`Expr.cutLinked_circleCut`), which meets no table and no letter on the rails. In the compiled expression of
the recipe the reader variable of the cut is linked to the cut letter at the word half of the cap, the cut strand joins
the origins of the two ends of the cut letter off the pairs of the cuts (`endOrig_cutLinked`), and the slot of the dual
of the cut letter is linked to the dual letter at the dual half of the cap; the pairs at the caps are the slots of
their cuts (`capsFree_passCuts`). So, off the pairs, the variable of every cut is linked to the slot of the return of
its circle (`cutLinks_owner`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

section Returns

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm) (X : CompressedExpansion R.signature)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R.signature.coupons → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)) (free : List ℕ)
  (ws0 : WordProgram) (P : DecoProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)
  (rail : Letter → Bool)

/-- The caps of a recipe typed by segments are typed by segments. -/
theorem wordsOK_cap : ∀ (r : Recipe), WordsOK NT ws ra cutsAt segs P X carries r → ∀ w ∈ Expr.capAddrs r,
    WordsOK NT ws ra cutsAt segs P X carries (.cap w)
  | .coupon _ _ _, _, _, hw => by simp [Expr.capAddrs] at hw
  | .identity _, _, _, hw => by simp [Expr.capAddrs] at hw
  | .cup _, _, _, hw => by simp [Expr.capAddrs] at hw
  | .cap _, h, w, hw => by
      simp only [Expr.capAddrs, List.mem_singleton] at hw
      subst hw
      exact h
  | .comp f g, h, w, hw => by
      rcases List.mem_append.mp hw with hw | hw
      · exact wordsOK_cap f h.1 w hw
      · exact wordsOK_cap g h.2.1 w hw
  | .tensor f g, h, w, hw => by
      rcases List.mem_append.mp hw with hw | hw
      · exact wordsOK_cap f h.1 w hw
      · exact wordsOK_cap g h.2 w hw

variable (hws : ∀ a, (P.word a).map Prod.fst = ws.word a)

include hws in
/-- **The slots of the returns of a recipe are turn slots of the recipe**, its caps with cuts reading two slots per
letter. -/
theorem passCuts_slot_range :
    ∀ (r : Recipe) (offW offV offT : ℕ) (ms : List AccTerm), WordsOK NT ws ra cutsAt segs P X carries r →
      (∀ w ∈ Expr.capAddrs r, cutsAt w ≠ [] →
        nTurns X ws letterCup (.cap (ra w, false)) = (ws.word (ra w)).length + (ws.word (ra w)).length) →
      ∀ q ∈ passCuts NT ws ra cutsAt segs cw cv X letterCup r offW offV offT ms,
        offT ≤ q.2 ∧ q.2 < offT + nTurns X ws letterCup (recipeC NT ws ra cutsAt r)
  | .coupon _ _ _, _, _, _, _, _, _, q, hq => by simp [passCuts] at hq
  | .identity _, _, _, _, _, _, _, q, hq => by simp [passCuts] at hq
  | .cup _, _, _, _, _, _, _, q, hq => by simp [passCuts] at hq
  | .cap w, offW, offV, offT, ms, hW, hT, q, hq => by
      simp only [passCuts, List.mem_map] at hq
      obtain ⟨ci, hci, rfl⟩ := hq
      have hc : ci.1 ∈ cutsAt w := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hci)
      obtain ⟨hk1, h1, h2, h3, h4⟩ := hW.2 ci.1 hc
      obtain ⟨y, -, hy⟩ := cut_words ws P hws hW.1 hk1 h1 h2 h3 h4
      have hl := congrArg List.length hy
      simp only [List.length_append, List.length_singleton] at hl
      have hnt := hT w (by simp [Expr.capAddrs]) (List.ne_nil_of_mem hc)
      simp only [recipeC, translateRecipeCut]
      rw [nTurns_cutCap X ws letterCup, hnt]
      constructor <;> omega
  | .comp f g, offW, offV, offT, ms, hW, hT, q, hq => by
      simp only [passCuts, List.mem_append] at hq
      have hn : nTurns X ws letterCup (recipeC NT ws ra cutsAt (.comp f g)) =
          nTurns X ws letterCup (recipeC NT ws ra cutsAt f) + nTurns X ws letterCup (recipeC NT ws ra cutsAt g) :=
        nTurns_comp X ws letterCup _ _
      rcases hq with hq | hq
      · have := passCuts_slot_range f _ _ _ _ hW.1 (fun w hw => hT w (List.mem_append_left _ hw)) q hq
        omega
      · have := passCuts_slot_range g _ _ _ _ hW.2.1 (fun w hw => hT w (List.mem_append_right _ hw)) q hq
        omega
  | .tensor f g, offW, offV, offT, ms, hW, hT, q, hq => by
      simp only [passCuts, List.mem_append] at hq
      have hn : nTurns X ws letterCup (recipeC NT ws ra cutsAt (.tensor f g)) =
          nTurns X ws letterCup (recipeC NT ws ra cutsAt f) + nTurns X ws letterCup (recipeC NT ws ra cutsAt g) :=
        nTurns_tensor X ws letterCup _ _
      rcases hq with hq | hq
      · have := passCuts_slot_range f _ _ _ _ hW.1 (fun w hw => hT w (List.mem_append_left _ hw)) q hq
        omega
      · have := passCuts_slot_range g _ _ _ _ hW.2 (fun w hw => hT w (List.mem_append_right _ hw)) q hq
        omega

include hws in
/-- **The pairs at the caps of a recipe are the slots of their cuts** (for Lemma 14.24) when the
pairs in the turn slots of
the recipe are the slots of its returns. -/
theorem capsFree_passCuts :
    ∀ (r : Recipe) (offW offV offT : ℕ) (ms : List AccTerm) (F : List ℕ), WordsOK NT ws ra cutsAt segs P X carries r →
      (∀ w ∈ Expr.capAddrs r, cutsAt w ≠ [] →
        nTurns X ws letterCup (.cap (ra w, false)) = (ws.word (ra w)).length + (ws.word (ra w)).length) →
      (∀ j ∈ F, offT ≤ j → j < offT + nTurns X ws letterCup (recipeC NT ws ra cutsAt r) →
        j ∈ (passCuts NT ws ra cutsAt segs cw cv X letterCup r offW offV offT ms).map Prod.snd) →
      CapsFree NT ws ra cutsAt X letterCup F r offT
  | .coupon _ _ _, _, _, _, _, _, _, _, _ => trivial
  | .identity _, _, _, _, _, _, _, _, _ => trivial
  | .cup _, _, _, _, _, _, _, _, _ => trivial
  | .cap w, offW, offV, offT, ms, F, _, _, hF => by
      intro hnt i hi hiF
      have := hF _ hiF (by omega) (by
        simp only [recipeC, translateRecipeCut]
        rw [nTurns_cutCap X ws letterCup, hnt]
        omega)
      simp only [passCuts, List.map_map, List.mem_map, Function.comp_apply] at this
      obtain ⟨ci, hci, he⟩ := this
      exact ⟨ci.1, List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hci), by omega⟩
  | .comp f g, offW, offV, offT, ms, F, hW, hT, hF => by
      have hTf := fun w hw => hT w (List.mem_append_left (Expr.capAddrs g) hw)
      have hTg := fun w hw => hT w (List.mem_append_right (Expr.capAddrs f) hw)
      have hn : nTurns X ws letterCup (recipeC NT ws ra cutsAt (.comp f g)) =
          nTurns X ws letterCup (recipeC NT ws ra cutsAt f) + nTurns X ws letterCup (recipeC NT ws ra cutsAt g) :=
        nTurns_comp X ws letterCup _ _
      refine ⟨capsFree_passCuts f offW offV offT ms F hW.1 hTf fun j hj h1 h2 => ?_,
        capsFree_passCuts g (offW + wordCount (recipeC NT ws ra cutsAt f))
          (offV + nVars (recipeC NT ws ra cutsAt f)) (offT + nTurns X ws letterCup (recipeC NT ws ra cutsAt f))
          (memOut NT ws ra cutsAt segs cw cv f offW offV ms) F hW.2.1 hTg fun j hj h1 h2 => ?_⟩
      · have := hF j hj h1 (by omega)
        simp only [passCuts, List.map_append, List.mem_append] at this
        rcases this with h | h
        · exact h
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
          have := passCuts_slot_range NT ws ra cutsAt segs cw cv X letterCup carries P hws g _ _ _ _ hW.2.1 hTg q hq
          omega
      · have := hF j hj (by omega) (by omega)
        simp only [passCuts, List.map_append, List.mem_append] at this
        rcases this with h | h
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
          have := passCuts_slot_range NT ws ra cutsAt segs cw cv X letterCup carries P hws f _ _ _ _ hW.1 hTf q hq
          omega
        · exact h
  | .tensor f g, offW, offV, offT, ms, F, hW, hT, hF => by
      have hTf := fun w hw => hT w (List.mem_append_left (Expr.capAddrs g) hw)
      have hTg := fun w hw => hT w (List.mem_append_right (Expr.capAddrs f) hw)
      have hn : nTurns X ws letterCup (recipeC NT ws ra cutsAt (.tensor f g)) =
          nTurns X ws letterCup (recipeC NT ws ra cutsAt f) + nTurns X ws letterCup (recipeC NT ws ra cutsAt g) :=
        nTurns_tensor X ws letterCup _ _
      refine ⟨capsFree_passCuts f offW offV offT (armIn NT ws ra cutsAt segs f g offV ms) F hW.1 hTf
          fun j hj h1 h2 => ?_,
        capsFree_passCuts g (offW + wordCount (recipeC NT ws ra cutsAt f))
          (offV + nVars (recipeC NT ws ra cutsAt f)) (offT + nTurns X ws letterCup (recipeC NT ws ra cutsAt f))
          (ms.drop (f.segSrc segs ra).length) F hW.2 hTg fun j hj h1 h2 => ?_⟩
      · have := hF j hj h1 (by omega)
        simp only [passCuts, List.map_append, List.mem_append] at this
        rcases this with h | h
        · exact h
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
          have := passCuts_slot_range NT ws ra cutsAt segs cw cv X letterCup carries P hws g _ _ _ _ hW.2 hTg q hq
          omega
      · have := hF j hj (by omega) (by omega)
        simp only [passCuts, List.map_append, List.mem_append] at this
        rcases this with h | h
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
          have := passCuts_slot_range NT ws ra cutsAt segs cw cv X letterCup carries P hws f _ _ _ _ hW.1 hTf q hq
          omega
        · exact h

include hws in
/-- **The variable of every cut is linked to the slot of its return**, lifted along a context, when the origins of the
two ends of every cut letter are joined by the links. -/
theorem cutLinks_ctx :
    ∀ (r : Recipe) (offW vb tb : ℕ) (ms : List AccTerm) (Φ : PosSrc → PosSrc) (L : List (PosSrc × PosSrc)),
      WordsOK NT ws ra cutsAt segs P X carries r → r.addresses.Nodup →
      (∀ w ∈ Expr.capAddrs r, ((cutsAt w).map Prod.fst).Nodup) →
      (∀ w ∈ Expr.capAddrs r, cutsAt w ≠ [] →
        nTurns X ws letterCup (.cap (ra w, false)) = (ws.word (ra w)).length + (ws.word (ra w)).length) →
      PosCtx Φ → LinksLift X ws letterCup carries tabOrig tabSteps free Φ (recipeC NT ws ra cutsAt r) vb tb L →
      (∀ w ∈ Expr.capAddrs r, ∀ c ∈ cutsAt w,
        Φ (endOrig NT ws ra cutsAt segs X letterCup tabOrig r vb tb ((w, c.1), false) 0) ≠ .occOut ∧
        Φ (endOrig NT ws ra cutsAt segs X letterCup tabOrig r vb tb ((w, c.1), true) 0) ≠ .occOut ∧
        Relation.EqvGen (fun p q => (p, q) ∈ L)
          (Φ (endOrig NT ws ra cutsAt segs X letterCup tabOrig r vb tb ((w, c.1), false) 0))
          (Φ (endOrig NT ws ra cutsAt segs X letterCup tabOrig r vb tb ((w, c.1), true) 0))) →
      ∀ q ∈ passCuts NT ws ra cutsAt segs cw cv X letterCup r offW vb tb ms,
        Relation.EqvGen (fun p q => (p, q) ∈ L) (.var q.1.2.2) (.turn q.2)
  | .coupon _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, q, hq => by simp [passCuts] at hq
  | .identity _, _, _, _, _, _, _, _, _, _, _, _, _, _, q, hq => by simp [passCuts] at hq
  | .cup _, _, _, _, _, _, _, _, _, _, _, _, _, _, q, hq => by simp [passCuts] at hq
  | .cap w, offW, vb, tb, ms, Φ, L, hW, _, hcnd, hT, hΦ, hL, hwalk, q, hq => by
      simp only [passCuts, List.mem_map] at hq
      obtain ⟨ci, hci, rfl⟩ := hq
      have hcw : (cutsAt w)[ci.2]? = some ci.1 := List.mem_zipIdx_iff_getElem?.mp hci
      have hc : ci.1 ∈ cutsAt w := List.mem_of_getElem? hcw
      have hw : w ∈ Expr.capAddrs (.cap w) := by simp [Expr.capAddrs]
      obtain ⟨hp, -, -⟩ := letPos_cut NT ws ra cutsAt segs X carries P hws hW hc
      obtain ⟨hk1, h1, h2, h3, h4⟩ := hW.2 ci.1 hc
      obtain ⟨y, -, hy⟩ := cut_words ws P hws hW.1 hk1 h1 h2 h3 h4
      have hl := congrArg List.length hy
      simp only [List.length_append, List.length_singleton] at hl
      have hnt := hT w hw (List.ne_nil_of_mem hc)
      have hA : ¬turnCoords X letterCup ws (.cap (ra w, false)) = [] := by
        rw [turnCoords_cap_eq_nil_iff (by simpa [portWordAt] using hnt)]
        simp only [portWordAt, Bool.false_eq_true, ↓reduceIte]
        intro h0
        rw [h0] at hl
        simp at hl
      have hts : ∀ t ∈ (cutsAt w).map Prod.snd, ∃ x, ws.word t.2.1 = [x] ∧
          ws.word t.1 ++ ([x] ++ ws.word t.2.2) = ws.word (ra w) := by
        intro t ht
        obtain ⟨c, hc', rfl⟩ := List.mem_map.mp ht
        obtain ⟨hk1', h1', h2', h3', h4'⟩ := hW.2 c hc'
        exact cut_words ws P hws hW.1 hk1' h1' h2' h3' h4'
      have hndm : (((cutsAt w).map Prod.snd).map fun t => (ws.word t.1).length).Nodup := by
        rw [List.map_map]
        refine List.pairwise_map.mpr ((List.pairwise_map.mp (hcnd w hw)).imp_of_mem fun {c c'} hc hc' hne => ?_)
        intro heq
        obtain ⟨hp1, hl1, hb1⟩ := letPos_cut NT ws ra cutsAt segs X carries P hws hW hc
        obtain ⟨hp2, hl2, hb2⟩ := letPos_cut NT ws ra cutsAt segs X carries P hws hW hc'
        simp only [Function.comp_apply] at heq
        rcases Nat.lt_or_gt_of_ne hne with h | h
        · have e1 := letPos_le_letPos ws ra segs w (show c.1 + 1 ≤ c'.1 by omega)
          have e2 := letPos_succ ws ra segs (w, c.1) hb1
          simp only at e2
          omega
        · have e1 := letPos_le_letPos ws ra segs w (show c'.1 + 1 ≤ c.1 by omega)
          have e2 := letPos_succ ws ra segs (w, c'.1) hb2
          simp only at e2
          omega
      have Lr := cutCap_link_read X ws letterCup carries tabOrig tabSteps free (readLetterAt NT ws) (ra w)
        ((cutsAt w).map Prod.snd) vb tb hts hndm ci.2 ci.1.2 (by rw [List.getElem?_map, hcw]; rfl)
      have Ld := cutCap_link_cap X ws letterCup carries tabOrig tabSteps free (readLetterAt NT ws) (ra w) hA
        ((cutsAt w).map Prod.snd) vb tb hts ((ws.word (ra w)).length - 1 - (ws.word ci.1.2.1).length) (by omega)
        (fun t _ => by omega)
      obtain ⟨e0, e1, hwk⟩ := hwalk w hw ci.1 hc
      have E0 : endOrig NT ws ra cutsAt segs X letterCup tabOrig (.cap w) vb tb ((w, ci.1.1), false) 0 =
          .inp ((ws.word (ra w)).length + (ws.word ci.1.2.1).length) := by
        simp [endOrig, hp]
      have E1 : endOrig NT ws ra cutsAt segs X letterCup tabOrig (.cap w) vb tb ((w, ci.1.1), true) 0 =
          .inp ((ws.word (ra w)).length - 1 - (ws.word ci.1.2.1).length) := by
        simp [endOrig, hp]
      rw [E0] at e0 hwk
      rw [E1] at e1 hwk
      have c1 := hL.rel Lr (by rw [hΦ.var]; simp) e0
      have c2 := hL.rel Ld (by rw [hΦ.turn]; simp) e1
      rw [hΦ.var] at c1
      rw [hΦ.turn] at c2
      exact .trans _ _ _ c1 (.trans _ _ _ hwk (.symm _ _ c2))
  | .comp f g, offW, vb, tb, ms, Φ, L, hW, hnd, hcnd, hT, hΦ, hL, hwalk, q, hq => by
      have hor := (Bool.or_eq_false_iff.mp (occRead_recipeC NT ws ra cutsAt carries f g)).1
      simp only [passCuts, List.mem_append] at hq
      rcases hq with hq | hq
      · refine cutLinks_ctx f offW vb tb ms Φ L hW.1 (List.nodup_append.mp hnd).1
          (fun w hw => hcnd w (List.mem_append_left _ hw)) (fun w hw => hT w (List.mem_append_left _ hw)) hΦ
          (hL.comp_left hor) (fun w hw c hc => ?_) q hq
        have hwf : w ∈ f.addresses := Expr.capAddrs_sub f w hw
        have := hwalk w (List.mem_append_left _ hw) c hc
        simpa only [endOrig, hwf, ↓reduceIte] using this
      · refine cutLinks_ctx g _ _ _ _ (Φ ∘ PosSrc.through (outOrigins X ws letterCup tabOrig
          (recipeC NT ws ra cutsAt f) vb tb)) L hW.2.1 (List.nodup_append.mp hnd).2.1
          (fun w hw => hcnd w (List.mem_append_right _ hw)) (fun w hw => hT w (List.mem_append_right _ hw))
          (hΦ.through _) (hL.comp_right hΦ hor) (fun w hw c hc => ?_) q hq
        have hwf : w ∉ f.addresses := fun h => List.disjoint_of_nodup_append hnd h (Expr.capAddrs_sub g w hw)
        have := hwalk w (List.mem_append_right _ hw) c hc
        simpa only [endOrig, hwf, ↓reduceIte, Function.comp_apply] using this
  | .tensor f g, offW, vb, tb, ms, Φ, L, hW, hnd, hcnd, hT, hΦ, hL, hwalk, q, hq => by
      simp only [passCuts, List.mem_append] at hq
      rcases hq with hq | hq
      · refine cutLinks_ctx f offW vb tb _ Φ L hW.1 (List.nodup_append.mp hnd).1
          (fun w hw => hcnd w (List.mem_append_left _ hw)) (fun w hw => hT w (List.mem_append_left _ hw)) hΦ
          hL.tensor_left (fun w hw c hc => ?_) q hq
        have hwf : w ∈ f.addresses := Expr.capAddrs_sub f w hw
        have := hwalk w (List.mem_append_left _ hw) c hc
        simpa only [endOrig, hwf, ↓reduceIte] using this
      · refine cutLinks_ctx g _ _ _ _ (Φ ∘ PosSrc.shiftInp (inLen ws (recipeC NT ws ra cutsAt f))) L hW.2
          (List.nodup_append.mp hnd).2.1 (fun w hw => hcnd w (List.mem_append_right _ hw))
          (fun w hw => hT w (List.mem_append_right _ hw)) (hΦ.shiftInp _) hL.tensor_right (fun w hw c hc => ?_) q hq
        have hwf : w ∉ f.addresses := fun h => List.disjoint_of_nodup_append hnd h (Expr.capAddrs_sub g w hw)
        have := hwalk w (List.mem_append_right _ hw) c hc
        simpa only [endOrig, hwf, ↓reduceIte, Function.comp_apply] using this

include hws in
/-- **Off the pairs of the cuts, the variable of every cut of an owner recipe is linked to the slot of the return of its
circle** (Section 12), the hypothesis `hlinkI` of `live_ownerNodeF`: when the recipe reads each address once
and is typed by segments, a letter per segment, its tables continuing every letter at most once and realizing their
joins of the letters off the rails, its coupons having as many output origins as output letters and, at their output
letters off the rails, turn slots, text variables or the input letters they continue as origins, its cuts the cuts of
its circles, at distinct letters of each cap, their strands meeting no rail letter, and its caps with read letters
reading two slots per letter.
-/
theorem cutLinks_owner {r : Recipe} (hnd : r.addresses.Nodup)
    (hlen : ∀ a ∈ r.addresses, (segs (ra a)).length = (ws0.word a).length)
    (hW : WordsOK NT ws ra cutsAt segs P X carries r)
    (hcl : ∀ c ∈ recipeTriples r, ∀ vb tb, (outOrigins X ws letterCup tabOrig
      (couponExpr NT ws c.1 (ra c.2.1) (ra c.2.2)) vb tb).length = (ws.word (ra c.2.2)).length)
    (hTO : r.TablesOnce ws0 listOne tsrc) (hTC : Expr.TablesContinue ws0 listOne tsrc r)
    (htabJ : ∀ free, TablesJoin NT ws ra cutsAt segs X letterCup carries tabOrig tabSteps free ws0 listOne tsrc
      (fun y => rail (Expr.letterOf ws0 y) = false) r)
    (hout : ∀ c ∈ recipeTriples r, ∀ x : ℕ × ℕ, x.1 = c.2.2 → x.2 < (ws0.word x.1).length →
      rail (Expr.letterOf ws0 x) = false → ∀ k < letLen ws ra segs x, ∀ vb tb,
        CouponOutOK NT ws ra segs X letterCup tabOrig ws0 listOne tsrc c x k vb tb)
    (hcut : ∀ w ∈ Expr.capAddrs r, ∀ c ∈ cutsAt w, (w, c.1) ∈ Expr.circleCutsOf ws0 listOne tsrc rail r)
    (hcnd : ∀ w ∈ Expr.capAddrs r, ((cutsAt w).map Prod.fst).Nodup)
    (hrail : ∀ x ∈ Expr.circleCutsOf ws0 listOne tsrc rail r, ∀ y, Expr.Linked ws0 listOne tsrc r x y →
      rail (Expr.letterOf ws0 y) = false)
    (hcapT : ∀ x ∈ Expr.capLetters ws0 rail r,
      nTurns X ws letterCup (.cap (ra x.1, false)) = (ws.word (ra x.1)).length + (ws.word (ra x.1)).length) :
    ∀ q ∈ passCuts NT ws ra cutsAt segs cw cv X letterCup r 0 0 0 [],
      Relation.EqvGen (StrandLinkF X ws letterCup carries tabOrig tabSteps
        ((passCuts NT ws ra cutsAt segs cw cv X letterCup r 0 0 0 []).map Prod.snd) (recipeC NT ws ra cutsAt r))
        (.inl (.var q.1.2.2)) (.inl (.turn q.2)) := by
  intro q hq
  have hT : ∀ w ∈ Expr.capAddrs r, cutsAt w ≠ [] →
      nTurns X ws letterCup (.cap (ra w, false)) = (ws.word (ra w)).length + (ws.word (ra w)).length := by
    intro w hw hne
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hne
    exact hcapT _ ((Expr.mem_circleCutsOf ws0 listOne tsrc rail).mp (hcut w hw c hc)).1
  have hCF := capsFree_passCuts NT ws ra cutsAt segs cw cv X letterCup carries P hws r 0 0 0 []
    ((passCuts NT ws ra cutsAt segs cw cv X letterCup r 0 0 0 []).map Prod.snd) hW hT fun j hj _ _ => hj
  apply eqvGen_strandLinkF_inl
  refine cutLinks_ctx NT ws ra cutsAt segs cw cv X letterCup carries tabOrig tabSteps
    ((passCuts NT ws ra cutsAt segs cw cv X letterCup r 0 0 0 []).map Prod.snd) P hws r 0 0 0 [] id
    (strandStepsF X ws letterCup carries tabOrig tabSteps
      ((passCuts NT ws ra cutsAt segs cw cv X letterCup r 0 0 0 []).map Prod.snd) (recipeC NT ws ra cutsAt r) 0 0)
    hW hnd hcnd hT posCtx_id (linksLift_self X ws letterCup carries tabOrig tabSteps _ _ 0 0)
    (fun w hw c hc => ?_) q hq
  have hx := hcut w hw c hc
  obtain ⟨hxc, hin, -⟩ := (Expr.mem_circleCutsOf ws0 listOne tsrc rail).mp hx
  obtain ⟨hxa, hxl, -⟩ := (Expr.mem_capLetters ws0 rail).mp hxc
  have hxp : (w, c.1) ∈ Expr.positions ws0 r :=
    List.mem_flatMap.mpr ⟨w, Expr.capAddrs_sub r w hw, (Expr.mem_posWord ws0).mpr ⟨rfl, hxl⟩⟩
  have hnr := hrail _ hx
  have hS : ∀ y z, Expr.Linked ws0 listOne tsrc r (w, c.1) y → Expr.Linked ws0 listOne tsrc r y z →
      Expr.Linked ws0 listOne tsrc r (w, c.1) z := fun _ _ hy hyz => .trans _ _ _ hy hyz
  have hT : TablesJoin NT ws ra cutsAt segs X letterCup carries tabOrig tabSteps
      ((passCuts NT ws ra cutsAt segs cw cv X letterCup r 0 0 0 []).map Prod.snd) ws0 listOne tsrc
      (Expr.Linked ws0 listOne tsrc r (w, c.1)) r := fun c' hc' vb tb e e' h he =>
    htabJ _ c' hc' vb tb e e' h (hnr _ he)
  have hocc : ∀ c' ∈ recipeTriples r, ∀ y : ℕ × ℕ, y.1 = c'.2.2 → Expr.Linked ws0 listOne tsrc r (w, c.1) y →
      ∀ k < letLen ws ra segs y, ∀ vb tb, CouponOutOK NT ws ra segs X letterCup tabOrig ws0 listOne tsrc c' y k vb tb :=
    fun c' hc' y hy hSy => by
      obtain ⟨b, -, hyb⟩ := List.mem_flatMap.mp (Expr.positions_of_linked ws0 listOne tsrc hSy hxp)
      obtain ⟨hb1, hb2⟩ := (Expr.mem_posWord ws0).mp hyb
      exact hout c' hc' y hy (by rw [hb1]; exact hb2) (hnr y hSy)
  have hcap : ∀ y, Expr.Linked ws0 listOne tsrc r (w, c.1) y → y.1 ∈ Expr.capAddrs r →
      ¬ Expr.ownerCut ws0 listOne tsrc rail r y → y.2 ∉ (cutsAt y.1).map Prod.fst ∧
        nTurns X ws letterCup (.cap (ra y.1, false)) = (ws.word (ra y.1)).length + (ws.word (ra y.1)).length := by
    intro y hSy hya hnc
    refine ⟨fun hm => ?_, ?_⟩
    · obtain ⟨c', hc', he⟩ := List.mem_map.mp hm
      have := hcut y.1 hya c' hc'
      rw [he] at this
      exact hnc ⟨hya, Or.inl this⟩
    · have hyp := Expr.positions_of_linked ws0 listOne tsrc hSy hxp
      obtain ⟨b, -, hyb⟩ := List.mem_flatMap.mp hyp
      obtain ⟨hb1, hb2⟩ := (Expr.mem_posWord ws0).mp hyb
      exact hcapT y ((Expr.mem_capLetters ws0 rail).mpr ⟨hya, by rw [hb1]; exact hb2, hnr y hSy⟩)
  have hCL := Expr.cutLinked_circleCut ws0 listOne tsrc rail hnd hTO hTC hx hnr false
  obtain ⟨φ, -, hk⟩ := endOrig_cutLinked NT ws ra cutsAt segs X letterCup carries tabOrig tabSteps
    ((passCuts NT ws ra cutsAt segs cw cv X letterCup r 0 0 0 []).map Prod.snd) ws0 P listOne tsrc hws
    (Expr.ownerCut ws0 listOne tsrc rail r) (Expr.Linked ws0 listOne tsrc r (w, c.1)) hnd hlen hW hcl hS hocc hT hcap
    hCF (e₀ := ((w, c.1), false)) (e := ((w, c.1), true)) hxp (Relation.EqvGen.refl (w, c.1)) hCL
  have hl1 := (letPos_cut NT ws ra cutsAt segs X carries P hws (wordsOK_cap NT ws ra cutsAt segs X carries P r hW w hw)
    hc).2.1
  have h0 := hk 0 (by rw [hl1]; omega)
  rw [hl1, show flipOff φ 1 0 = 0 by cases φ <;> rfl] at h0
  have hne := fun b => endOrig_ne_occOut NT ws ra cutsAt segs X letterCup tabOrig ws0 P carries listOne tsrc hws
    (Expr.Linked ws0 listOne tsrc r (w, c.1)) r hnd hlen hW hcl hS hocc 0 0 ((w, c.1), b) 0 hxp (.refl _)
    (by rw [hl1]; omega)
  exact ⟨hne false, hne true, h0⟩

end Returns

end SymPlGH.Record.Direct
