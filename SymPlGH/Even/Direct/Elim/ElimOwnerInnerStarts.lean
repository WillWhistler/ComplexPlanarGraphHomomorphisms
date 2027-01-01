module

public import SymPlGH.Even.Direct.Elim.ElimOwnerRouteFree
public import SymPlGH.Even.Direct.LabelsCoveredEnds

/-!
# The readers of the inner starts of an owner

Lemmas 14.34 and 14.37 (every strand has a chosen start, at an end or at a cut of a circle, with a variable x_tau), at
the typed datum (Lemma 14.37: the start reader of a label reads its start letter at its lift).

An end of a coupon of a route recipe read by a variable has a carried position reading the segment of its letter, a
start exactly when the segment leaves the coupon, its variable the reader of the end placed after the variables of the
atoms before its coupon (`readerEnd_entry_atomVar`). A port of a letter node is typed at a lift from which its letter
starts its strand (`typesPort_of_startsAt_letter`), so an end of a coupon whose segment is a letter node, read at a lift
at which the start reader of the label of the letter reads the letter, is typed by the unit (`endTyped_of_start`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-! ## The variables of the readers -/

section Readers

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm) (P : DecoProgram)
  (X : CompressedExpansion R.signature)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R.signature.coupons → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm)) (rail : Letter → Bool)
  (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm) → Prop)
  (ws0 : WordProgram) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (chartL : ℕ → Bool)
  (hws : ∀ a, (P.word a).map Prod.fst = ws.word a)

/-- The reader of an end at the variable offset `vb` is its reader at the offset `0` after `vb`. -/
theorem readerVar_add (c : ℕ × ℕ × ℕ) (vb : ℕ) (y : ℕ × ℕ) (b : Bool) :
    readerVar NT ws ra c vb y b = vb + readerVar NT ws ra c 0 y b := by
  unfold readerVar
  split_ifs <;> omega

include hws letterCup tabOrig tabSteps in
/-- **Every end of a route recipe read by a variable has a carried position reading its segment at the reader of the
end** (Lemma 14.34): the variable of the reader after the variables of the atoms before its coupon, a start
exactly when its segment leaves its coupon. -/
theorem readerEnd_entry_atomVar (hNT : NT.freshFlags = routeFreshFlags transportLabel coreOf chartL)
    (hIn : NT.inFlags = routeInFlags transportLabel) :
    ∀ (r : Recipe) (offW vb : ℕ) (ms : List AccTerm),
      r.addresses.Nodup → OccInputsEmpty NT ws ra r → WordsOK NT ws ra cutsAt segs P X carries r →
      AtomsOK NT ws ra cutsAt segs cw cv tabV rail TableOK r offW vb ms → ms.length = (r.segSrc segs ra).length →
      ReaderFacts NT ws ra segs rail ws0 transportLabel coreOf chartL r →
      ∀ c ∈ recipeTriples r, ∀ y b, ReaderEnd NT rail ws0 transportLabel c y b →
        ∃ e ∈ passCarriedR NT ws ra cutsAt segs cw cv P r offW vb ms,
          e.2.2 = vb + atomVar ws NT ra cutsAt r c.2.2 + readerVar NT ws ra c 0 y b ∧
          recipeStartF NT ws ra cutsAt segs r vb e.2.2 =
            (((segs (ra y.1)).getD y.2 (0, false, false, 0)).2.2.1 != b) ∧ e.2.1 = segRef segs ra y
  | .coupon l s t, offW, vb, ms, hnd, hR, hW, hA, hl, H, c, hc, y, b, hy => by
      simp only [recipeTriples, List.mem_singleton] at hc
      subst hc
      have hst : s ≠ t := by simp [Expr.addresses] at hnd; exact hnd
      have hmS : s ∈ (Expr.coupon l s t).addresses := by simp [Expr.addresses]
      have hmT : t ∈ (Expr.coupon l s t).addresses := by simp [Expr.addresses]
      have hc0 : (l, s, t) ∈ recipeTriples (.coupon l s t) := by simp [recipeTriples]
      have hl' : ms.length = (segs (ra s)).length := by simpa [Expr.segSrc] using hl
      obtain ⟨e, he, hv, h1, -⟩ := readerEnd_entry_coupon NT ws ra cutsAt segs cw cv P X letterCup carries tabOrig
        tabSteps [] tabV rail TableOK ws0 transportLabel coreOf chartL hws hst hR hW hA hl' (H.one s hmS)
        (H.one t hmT) (H.len s hmS) (H.len t hmT) (H.tl _ hc0) hNT hIn (H.shape _ hc0) (H.dec _ hc0) posCtx_id
        (linksLift_self X ws letterCup carries tabOrig tabSteps [] _ vb 0) hy
      refine ⟨e, he, ?_, h1, entry_segRef_coupon NT ws ra cutsAt segs cw cv P X letterCup carries tabOrig tabV rail
        TableOK ws0 transportLabel coreOf chartL hws hR hW hA hl' (H.one t hmT) (H.len s hmS) (H.len t hmT)
        (H.tl _ hc0) hNT hIn (H.shape _ hc0) he hy hv⟩
      rw [hv, readerVar_add]
      simp [atomVar]
  | .identity _, _, _, _, _, _, _, _, _, _, c, hc, _, _, _ => by simp [recipeTriples] at hc
  | .cup _, _, _, _, _, _, _, _, _, _, c, hc, _, _, _ => by simp [recipeTriples] at hc
  | .cap _, _, _, _, _, _, _, _, _, _, c, hc, _, _, _ => by simp [recipeTriples] at hc
  | .comp f g, offW, vb, ms, hnd, hR, hW, hA, hl, H, c, hc, y, b, hy => by
      obtain ⟨Hf, Hg⟩ := readerFacts_comp NT ws ra segs rail ws0 transportLabel coreOf chartL H
      have hlg : (memOut NT ws ra cutsAt segs cw cv f offW vb ms).length = (g.segSrc segs ra).length := by
        rw [length_memOut NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK f offW vb ms hW.1 hA.1 hl,
          length_eq_of_key hW.2.2]
      rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨e, he, hv, h1, h2⟩ := readerEnd_entry_atomVar hNT hIn f offW vb ms (List.nodup_append.mp hnd).1
          (occInputsEmpty_comp_left hR) hW.1 hA.1 hl Hf c hc y b hy
        have hb := passCarried_vars NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK hws f offW vb ms hW.1
          hA.1 hl e (passCarriedR_sub NT ws ra cutsAt segs cw cv P f offW vb ms e he)
        have hcf : c.2.2 ∈ f.addresses := (recipeTriples_addresses f c hc).2
        refine ⟨e, by simp only [passCarriedR, List.mem_append]; exact Or.inl he, ?_, ?_, h2⟩
        · rw [hv]
          simp [atomVar, hcf]
        · simp only [recipeStartF]
          rw [recipeStartF_left NT ws ra cutsAt segs hb.2]
          exact h1
      · obtain ⟨e, he, hv, h1, h2⟩ := readerEnd_entry_atomVar hNT hIn g (offW + wordCount (recipeC NT ws ra cutsAt f))
          (vb + nVars (recipeC NT ws ra cutsAt f)) (memOut NT ws ra cutsAt segs cw cv f offW vb ms)
          (List.nodup_append.mp hnd).2.1 (occInputsEmpty_comp_right hR) hW.2.1 hA.2 hlg Hg c hc y b hy
        have hb := passCarried_vars NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK hws g _ _ _ hW.2.1 hA.2
          hlg e (passCarriedR_sub NT ws ra cutsAt segs cw cv P g _ _ _ e he)
        have hcf : c.2.2 ∉ f.addresses := fun h =>
          List.disjoint_of_nodup_append hnd h (recipeTriples_addresses g c hc).2
        refine ⟨e, by simp only [passCarriedR, List.mem_append]; exact Or.inr he, ?_, ?_, h2⟩
        · rw [hv]
          simp only [atomVar, hcf, ↓reduceIte]
          omega
        · simp only [recipeStartF]
          rw [recipeStartF_right NT ws ra cutsAt segs hb.1]
          exact h1
  | .tensor f g, offW, vb, ms, hnd, hR, hW, hA, hl, H, c, hc, y, b, hy => by
      obtain ⟨Hf, Hg⟩ := readerFacts_tensor NT ws ra segs rail ws0 transportLabel coreOf chartL H
      have hl' : ms.length = (f.segSrc segs ra).length + (g.segSrc segs ra).length := by
        simpa [Expr.segSrc] using hl
      have hlf : (armIn NT ws ra cutsAt segs f g vb ms).length = (f.segSrc segs ra).length := by
        simp [armIn]; omega
      have hlg : (ms.drop (f.segSrc segs ra).length).length = (g.segSrc segs ra).length := by
        simp; omega
      rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨e, he, hv, h1, h2⟩ := readerEnd_entry_atomVar hNT hIn f offW vb _ (List.nodup_append.mp hnd).1
          (occInputsEmpty_tensor_left hR) hW.1 hA.1 hlf Hf c hc y b hy
        have hb := passCarried_vars NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK hws f offW vb _ hW.1
          hA.1 hlf e (passCarriedR_sub NT ws ra cutsAt segs cw cv P f offW vb _ e he)
        have hcf : c.2.2 ∈ f.addresses := (recipeTriples_addresses f c hc).2
        refine ⟨e, by simp only [passCarriedR, List.mem_append]; exact Or.inl he, ?_, ?_, h2⟩
        · rw [hv]
          simp [atomVar, hcf]
        · simp only [recipeStartF]
          rw [recipeStartF_left NT ws ra cutsAt segs hb.2]
          exact h1
      · obtain ⟨e, he, hv, h1, h2⟩ := readerEnd_entry_atomVar hNT hIn g (offW + wordCount (recipeC NT ws ra cutsAt f))
          (vb + nVars (recipeC NT ws ra cutsAt f)) (ms.drop (f.segSrc segs ra).length)
          (List.nodup_append.mp hnd).2.1 (occInputsEmpty_tensor_right hR) hW.2 hA.2 hlg Hg c hc y b hy
        have hb := passCarried_vars NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK hws g _ _ _ hW.2 hA.2
          hlg e (passCarriedR_sub NT ws ra cutsAt segs cw cv P g _ _ _ e he)
        have hcf : c.2.2 ∉ f.addresses := fun h =>
          List.disjoint_of_nodup_append hnd h (recipeTriples_addresses g c hc).2
        refine ⟨e, by simp only [passCarriedR, List.mem_append]; exact Or.inr he, ?_, ?_, h2⟩
        · rw [hv]
          simp only [atomVar, hcf, ↓reduceIte]
          omega
        · simp only [recipeStartF]
          rw [recipeStartF_right NT ws ra cutsAt segs hb.1]
          exact h1

end Readers

/-! ## The typing of an end read by a start reader -/

section Typing

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {lo : Letter → Fin R₀.letters} {st : ℕ × ℕ → H × Fin R₀.letters}
  {tw : ℕ → H}

/-- **A port of a letter node is typed at a lift from which its letter starts its strand**: forward outright, through
the dual by the dual law of the sorts. -/
theorem typesPort_of_startsAt_letter
    (hdual : ∀ x : Letter, RT.letterSort (T.lo (T.σ (lo x)) (lo (dualLetter x))) = RT.letterSort (T.lo 1 (lo x)))
    (P : DecoProgram) {i : ℕ} {p : Letter × (ℕ × ℕ)} (hn : P.node i = .letter p) (b : Bool) (u : H)
    (h : StartsAt T lo st (decoWordAt P i b) u) : TypesPort T lo st tw P (i, b) u := by
  have hw := DecoProgram.word_eq_node P i
  rw [hn] at hw
  simp only [DecoNode.read] at hw
  unfold TypesPort
  cases b with
  | true =>
      have e := h 0 (by simp [decoWordAt, hw])
      simp only [decoWordAt, ↓reduceIte, hw, List.getElem_cons_zero, letterLift, List.take_zero,
        List.map_nil, wordPerm_nil, one_mul] at e
      simp only [↓reduceIte]
      rw [TypesNode, hn]
      simp only [e, mul_inv_cancel]
  | false =>
      have e := h 0 (by simp [decoWordAt, hw])
      simp only [decoWordAt, Bool.false_eq_true, ↓reduceIte, hw, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.map_cons, List.map_nil, List.getElem_cons_zero, letterLift, List.take_zero,
        wordPerm_nil, one_mul, DecoLetter.dual] at e
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [TypesNode, hn]
      dsimp only
      rw [e, hw]
      simp only [List.map_cons, List.map_nil, wordPerm_cons, wordPerm_nil, one_mul, _root_.mul_inv_rev,
        inv_inv, mul_inv_cancel_left]
      exact hdual p.1

variable {X : CompressedExpansion R₀.signature} {ws : WordProgram} {NT : NodeTables R₀.signature} {ra : ℕ → ℕ}
  {cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)} {P : DecoProgram} {segs : ℕ → List (ℕ × Bool × Bool × ℕ)}

/-- **An end read forward at a lift at which the start reader of the label of its letter reads the letter is typed
by the unit** Lemmas 14.34 and 14.37: the segment of its letter is a letter node. -/
theorem endTyped_of_start
    (hdual : ∀ x : Letter,
      RT.letterSort (T.lo (T.σ (X.letterOf x)) (X.letterOf (dualLetter x))) = RT.letterSort (T.lo 1 (X.letterOf x)))
    {r : Recipe} {e : (ℕ × ℕ) × Bool} (hd0 : endDual r e = false) (ρ : H) {p : Letter × (ℕ × ℕ)}
    (hn : P.node ((segs (ra e.1.1)).getD e.1.2 (0, false, false, 0)).1 = .letter p) {d : DecoLetter}
    (hdeco : decoWordAt P ((segs (ra e.1.1)).getD e.1.2 (0, false, false, 0)).1
      ((segs (ra e.1.1)).getD e.1.2 (0, false, false, 0)).2.1 = [d])
    (hst : st d.2.1 = (endLift T X ws NT ra cutsAt r ρ e, X.letterOf d.1)) :
    EndTyped T X ws NT ra cutsAt st tw P segs r ρ 1 e := by
  unfold EndTyped endPort
  rw [hd0]
  simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
  refine typesPort_of_startsAt_letter hdual P hn _ _ ?_
  intro t ht
  have ht0 : t = 0 := by rw [hdeco] at ht; simpa using ht
  subst ht0
  simp only [hdeco, List.getElem_cons_zero]
  rw [hst]
  simp [letterLift]

end Typing

end SymPlGH.Record.Direct
