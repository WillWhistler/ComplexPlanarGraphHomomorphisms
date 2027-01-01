module

public import SymPlGH.Even.Direct.Elim.ElimOwnerRuns
public import SymPlGH.Even.Direct.LetterFitNodes

/-!
# The oracle values of an owner from its typed strands

Lemma 14.37 (the read cup of a word under the members of its creator, the read
cap under the members arriving on its two halves), at the typed datum (Lemma 14.37).

A read cup and a read cap read every letter of their words at the lift before the letter, and their words have
permutation one. So the value of a cup or of a cap, the segments of its word under members, is typed at the lifts of its
turn coordinates when every segment types its port at the place of its letter times its member
(`typedSelLH_segSel_places`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)


/-! ## The letters of the dual segments -/

section DualLetters

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} (P : DecoProgram) (lo : Letter → Fin R₀.letters)

/-- The letters of the segments of a list are the letters of its decorated word. -/
theorem segsLetters_segPairs (l : List (ℕ × Bool × Bool × ℕ)) :
    segsLetters lo P (segPairs l) = ((segDecoWord P l).map Prod.fst).map lo := by
  induction l with
  | nil => rfl
  | cons s l ih =>
      simp only [segPairs, List.map_cons, segsLetters_cons] at ih ⊢
      rw [ih]
      simp [segDecoWord, segLetters, List.map_map, Function.comp_def]

/-- **The letters of the dual of a list of segments are the genuine dual of its letters.** -/
theorem segDecoWord_dualSegs_letters (l : List (ℕ × Bool × Bool × ℕ)) :
    (segDecoWord P (dualSegs l)).map Prod.fst = WordNode.dualWord ((segDecoWord P l).map Prod.fst) := by
  rw [segDecoWord_dualSegs]
  simp [WordNode.dualWord, List.map_reverse, List.map_map, Function.comp_def, DecoLetter.dual]

end DualLetters

section Places

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (st : ℕ × ℕ → H × Fin R₀.letters)
  (tw : ℕ → H) (P : DecoProgram)

omit [Group H] in
/-- The selection of the segments of a list is the selection of their pairs. -/
theorem segSel_eq_pairs {G : Type} (l : List (ℕ × Bool × Bool × ℕ)) (ms : List G) :
    segSel (R := R₀) l ms = catSels (List.zipWith (fun s g => DecoSel.ref s.1 g s.2) (segPairs l) ms) := by
  simp only [segSel, segPairs, List.zipWith_map_left]

omit [Group H] in
/-- The letters before a place of segments of one letter each are the letters of the segments before it. -/
theorem segsLetters_take_one : ∀ (l : List (ℕ × Bool × Bool × ℕ)), (∀ s ∈ l, P.len s.1 = 1) → ∀ i : ℕ,
    segsLetters lo P ((segPairs l).take i) = (segsLetters lo P (segPairs l)).take i
  | [], _, i => by simp [segPairs, segsLetters]
  | s :: l, hone, 0 => by simp [segsLetters]
  | s :: l, hone, i + 1 => by
      have h1 : (segLetters lo P (s.1, s.2.1)).length = 1 := by
        have := hone s List.mem_cons_self
        simp only [segLetters, List.length_map, length_decoWordAt]
        exact this
      have ih := segsLetters_take_one l (fun s' hs' => hone s' (List.mem_cons_of_mem _ hs')) i
      show segsLetters lo P (((s.1, s.2.1) :: segPairs l).take (i + 1)) =
        (segsLetters lo P ((s.1, s.2.1) :: segPairs l)).take (i + 1)
      rw [List.take_succ_cons, segsLetters_cons, segsLetters_cons, List.take_append,
        List.take_of_length_le (l := segLetters lo P (s.1, s.2.1)) (by rw [h1]; omega), h1, Nat.add_sub_cancel, ih]

/-- **The segments of a word of permutation one under members are typed at the lifts before the letters of the word**
(Lemma 14.37, as at a read cup or a read cap) when every segment, of one letter, types its port at the place of
its letter times its member. -/
theorem typedSelLH_segSel_places (W : List (Fin R₀.letters)) (hW : wordPerm T.σ W = 1)
    (l : List (ℕ × Bool × Bool × ℕ)) (ms : List H) (hms : ms.length = l.length)
    (hspell : segsLetters lo P (segPairs l) = W) (hone : ∀ s ∈ l, P.len s.1 = 1) (ρ : H)
    (h : ∀ i < l.length, TypesPort T lo st tw P ((segPairs l).getD i (0, false)) (placeLift T.σ W ρ i * ms.getD i 1)) :
    TypedSelLH T lo st tw P (segSel l ms) (posLifts T W ρ) := by
  have hlet : decoSelLetters lo P (segSel (R := R₀) l ms) = W := by
    rw [decoSelLetters_segSel lo P l ms hms.symm, ← hspell, segsLetters_segPairs, List.map_map, Function.comp_def]
  refine typedSelLH_posLifts T lo st tw P _ W ρ hW hlet ?_
  rw [segSel_eq_pairs, typedSelH_segs T lo st tw P _ _ _ (by simp [segPairs, hms])]
  intro i hi
  have hi' : i < l.length := by simpa [segPairs] using hi
  unfold SegTyped
  rw [segsLetters_take_one lo P l hone i, hspell]
  have hρ : leftLift T.σ W ρ = ρ := by simp [leftLift, hW]
  have e : wordPerm T.σ (W.take i) * ρ = placeLift T.σ W ρ i := by rw [placeLift, hρ]
  rw [e]
  exact h i hi'

end Places

/-! ## The oracle values of a recipe -/

section Turns

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (NT : NodeTables R₀.signature) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm)) (rail : Letter → Bool)
  (wp : CExpr R₀.signature → List ℕ) (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H) (P : DecoProgram)
  (ws0 : WordProgram) (val : (ℕ × ℕ) × Bool → H) (leaf fr : ℕ → H)

/-- A cap with the read layers of its cuts has four word nodes per cut before its cap. -/
theorem getD_slotLiftsC_cutCap (outP : CExpr R₀.signature → H) (letter : ℕ × Bool → Fin R₀.letters) (A : ℕ)
    (ρ : H) : ∀ ts : List (ℕ × ℕ × ℕ),
      (slotLiftsC T X ws wp outP ρ (cutCap letter A ts : CExpr R₀.signature)).getD (4 * ts.length) [] =
        nodeSlotLifts T X ws wp ρ (.cap (A, false))
  | [] => rfl
  | t :: ts => by
      show (slotLiftsC T X ws wp outP ρ (cutLayer (letter (t.2.1, false)) A t) ++
        slotLiftsC T X ws wp outP ρ (cutCap letter A ts)).getD (4 * (ts.length + 1)) [] = _
      have hl : (slotLiftsC T X ws wp outP ρ
          (cutLayer (S := R₀.signature) (letter (t.2.1, false)) A t)).length = 4 := by
        rw [length_slotLiftsC, nWord_eq_wordCount]
        rfl
      rw [show 4 * (ts.length + 1) = 4 + 4 * ts.length by ring, ← hl, getD_append_length_add]
      exact getD_slotLiftsC_cutCap outP letter A ρ ts

/-- **The conditions of the oracle values of a recipe at the typed datum**, read at the right lift `ρ`: every table
value, after the readers of the read inputs of its coupon, is typed at the lifts of its turn coordinates when the ends
of its coupon off the rails are typed by their values, the members of the creator of every read cup are the values of
the two ends of the letters of its word, and the members arriving at every read cap are the values of the ends of its
source; the words of the cups and of the read caps are off the rails; the right lifts and the members threaded as the
oracle values are. -/
def TurnVals : H → Recipe → ℕ → ℕ → List AccTerm → Prop
  | ρ, .coupon l s t, offW, _, ms => NT.listOne l = true →
      (∀ e, e.1 ∈ Expr.positions ws0 (.coupon l s t) → rail ((ws.word (ra e.1.1)).getD e.1.2 (0, false)) = false →
        EndTyped T X ws NT ra cutsAt st tw P segs (.coupon l s t) ρ (val e) e) →
      ∀ V, tabV l (ra s) (ra t) ms (cw (offW + inWords NT ws l (ra s) (ra t))) = some V →
      TypedSelLH T X.letterOf st tw P (V.map (AccTerm.eval leaf fr))
        ((slotLiftsC T X ws wp (outPC T X ws) ρ (couponExpr NT ws l (ra s) (ra t))).getD
          (inWords NT ws l (ra s) (ra t)) [])
  | _, .identity _, _, _, _ => True
  | _, .cup w, offW, _, _ => (∀ x ∈ ws.word (ra w), rail x = false) ∧
      (cw offW).length = (segs (ra w)).length ∧ ∀ i < (segs (ra w)).length,
      ((cw offW).getD i .one).eval leaf fr = val ((w, i), true) ∧
        ((cw offW).getD i .one).eval leaf fr = val ((w, i), false)
  | _, .cap w, _, _, ms => railWord rail (portWordAt ws (ra w, false)) = false →
      (∀ x ∈ ws.word (ra w), rail x = false) ∧ ms.length = 2 * (segs (ra w)).length ∧ ∀ i < 2 * (segs (ra w)).length,
        (ms.getD i .one).eval leaf fr = val ((Expr.srcEnds ws0 (.cap w)).getD i ((0, 0), false))
  | ρ, .comp f g, offW, offV, ms => TurnVals ρ f offW offV ms ∧
      TurnVals ρ g (offW + wordCount (recipeC NT ws ra cutsAt f)) (offV + nVars (recipeC NT ws ra cutsAt f))
        (memOut NT ws ra cutsAt segs cw cv f offW offV ms)
  | ρ, .tensor f g, offW, offV, ms =>
      TurnVals (leftLift T.σ (outLettersC X ws (recipeC NT ws ra cutsAt g)) ρ) f offW offV
        (armIn NT ws ra cutsAt segs f g offV ms) ∧
      TurnVals ρ g (offW + wordCount (recipeC NT ws ra cutsAt f)) (offV + nVars (recipeC NT ws ra cutsAt f))
        (ms.drop (f.segSrc segs ra).length)

variable {T X ws NT ra cutsAt segs cw cv tabV rail st tw P ws0 val leaf fr}

/-- The source ends of a cap are read at the lifts before their places in its input. -/
theorem endLift_cap_srcEnds {w : ℕ} (hn : (ws.word (ra w)).length = (ws0.word w).length) (ρ : H) {i : ℕ}
    (hi : i < 2 * (ws0.word w).length) :
    endLift T X ws NT ra cutsAt (.cap w) ρ ((Expr.srcEnds ws0 (.cap w)).getD i ((0, 0), false)) =
      placeLift T.σ (inLettersC X ws (.cap (ra w, false) : CExpr R₀.signature)) ρ i := by
  rw [srcEnds_cap_getD ws0 hi]
  by_cases h1 : i < (ws0.word w).length
  · simp only [h1, ↓reduceIte, endLift]
    congr 1
    rw [hn]
    omega
  · simp only [h1, ↓reduceIte, endLift, Bool.false_eq_true]
    congr 1
    rw [hn]
    omega

/-- **The oracle values of a recipe are typed at the lifts of the turn coordinates of their word nodes** (Lemma 14.37),
read at the right lift `ρ`, when every end of the recipe is typed by its value, the conditions of the values hold
(`TurnVals`), the segments of every word of the recipe spell it letter by letter, the cups are read and the caps off
the rails are read. -/
theorem passTurns_typed (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
    (letterCap : ∀ a : Letter, OExpr R₀.signature [X.letterOf (dualLetter a), X.letterOf a] [])
    (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hcapX : ∀ w, railWord rail w = false → X.cap w = some (readCap X.letterOf letterCap w))
    (hwc : ∀ w, readSlots (wordCap X.letterOf letterCap w) = []) :
    ∀ (r : Recipe) (ρ : H) (offW offV : ℕ) (ms : List AccTerm), r.addresses.Nodup →
      (∀ a ∈ r.addresses, (ws.word (ra a)).length = (ws0.word a).length) →
      (∀ a ∈ r.addresses, (segs (ra a)).length = (ws0.word a).length) → RecipeWordsC X ws NT ra cutsAt r →
      (∀ a ∈ r.addresses, (segDecoWord P (segs (ra a))).map Prod.fst = ws.word (ra a)) →
      (∀ a ∈ r.addresses, ∀ s ∈ segs (ra a), P.len s.1 = 1) →
      TurnVals T X ws NT ra cutsAt segs cw cv tabV rail (turnCoords X letterCup ws) st tw P ws0 val leaf fr ρ r
        offW offV ms →
      (∀ e, e.1 ∈ Expr.positions ws0 r → rail ((ws.word (ra e.1.1)).getD e.1.2 (0, false)) = false →
        EndTyped T X ws NT ra cutsAt st tw P segs r ρ (val e) e) →
      ∀ t ∈ passTurns NT ws ra cutsAt segs cw cv tabV rail r offW offV ms,
        TypedSelLH T X.letterOf st tw P (t.2.map (AccTerm.eval leaf fr))
          ((slotLiftsC T X ws (turnCoords X letterCup ws) (outPC T X ws) ρ (recipeC NT ws ra cutsAt r)).getD
            (t.1 - offW) [])
  | .coupon l s t, ρ, offW, offV, ms, _, _, _, _, _, _, hV, hT, e, he => by
      cases hL : NT.listOne l
      · simp [passTurns, hL] at he
      · simp only [passTurns, hL, ↓reduceIte] at he
        cases hv : tabV l (ra s) (ra t) ms (cw (offW + inWords NT ws l (ra s) (ra t))) with
        | none => simp [hv] at he
        | some V =>
            simp only [hv, Option.map_some, Option.toList_some, List.mem_singleton] at he
            subst he
            simp only [Nat.add_sub_cancel_left, recipeC, translateRecipeCut]
            exact hV hL hT V hv
  | .identity _, _, _, _, _, _, _, _, _, _, _, _, _, e, he => by simp [passTurns] at he
  | .cup w, ρ, offW, offV, ms, hnd, hlen, hsegR, hw, hspell, hone, hV, hT, e, he => by
      simp only [passTurns, List.mem_singleton] at he
      subst he
      obtain ⟨hrw, hcl, hcv⟩ := hV
      have hwm : w ∈ (Expr.cup w).addresses := by simp [Expr.addresses]
      have hn := hlen w hwm
      have hns := hsegR w hwm
      simp only [Nat.sub_self, recipeC, translateRecipeCut, slotLiftsC, List.getD_cons_zero]
      rw [nodeSlotLifts_readCup T X ws letterCup (ra w, false) (hcupX _), segSel_map]
      set W := (portWordAt ws (ra w, false) ++ WordNode.dualWord (portWordAt ws (ra w, false))).map X.letterOf
        with hWdef
      have hW : wordPerm T.σ W = 1 := by
        rw [hWdef, List.map_append, wordPerm_append, wordPerm_dualWord hmate, inv_mul_cancel]
      have hL2 : (segs (ra w) ++ dualSegs (segs (ra w))).length = 2 * (ws0.word w).length := by
        simp [dualSegs, hns]; omega
      refine typedSelLH_segSel_places T X.letterOf st tw P W hW _ _ (by simp [hcl, dualSegs]) ?_ ?_ ρ ?_
      · rw [segsLetters_segPairs, segDecoWord_append, List.map_append, segDecoWord_dualSegs_letters,
          hspell w hwm, hWdef]
        simp [portWordAt]
      · intro s' hs'
        rcases List.mem_append.mp hs' with h | h
        · exact hone w hwm s' h
        · simp only [dualSegs, List.mem_reverse, List.mem_map] at h
          obtain ⟨s0, hs0, rfl⟩ := h
          exact hone w hwm s0 hs0
      · intro i hi
        rw [hL2] at hi
        set e := (Expr.tgtEnds ws0 (.cup w)).getD i ((0, 0), false) with he
        have hil : i < (Expr.tgtPos ws0 (.cup w)).length := by
          simp only [Expr.tgtPos, List.length_append, List.length_map, List.length_reverse, Expr.length_posWord]
          omega
        have hem : e ∈ Expr.tgtEnds ws0 (.cup w) := by
          rw [he, List.getD_eq_getElem _ _ (by simpa [Expr.tgtEnds] using hil)]
          exact List.getElem_mem _
        have hpos := Expr.mem_positions_of_tgtEnds ws0 hem
        have hT' := hT e hpos (by
          obtain ⟨w', hw', hxw⟩ := List.mem_flatMap.mp hpos
          obtain ⟨h1, h2⟩ := (Expr.mem_posWord ws0).mp hxw
          have hw'' : w' = w := by simpa [Expr.addresses] using hw'
          subst hw''
          rw [h1]
          have hlt : e.1.2 < (ws.word (ra e.1.1)).length := by rw [h1, hn]; exact h2
          rw [← h1]
          refine hrw _ ?_
          rw [h1] at hlt ⊢
          rw [List.getD_eq_getElem _ _ hlt]
          exact List.getElem_mem hlt)
        unfold EndTyped at hT'
        rw [endPort_tgtEnds ra segs ws0 _ hnd hsegR i hil,
          endLift_tgtEnds T ws0 (.cup w) hnd hlen hw ρ i hil] at hT'
        have hval : val e = ((cw offW ++ (cw offW).reverse).map (AccTerm.eval leaf fr)).getD i 1 := by
          have hlc : i < (cw offW ++ (cw offW).reverse).length := by simp [hcl, hns]; omega
          rw [he, tgtEnds_cup_getD ws0 (by omega), List.getD_eq_getElem _ _ (by simpa using hlc), List.getElem_map]
          by_cases h1 : i < (ws0.word w).length
          · simp only [h1, ↓reduceIte]
            have h1' : i < (cw offW).length := by rw [hcl, hns]; exact h1
            rw [List.getElem_append_left h1', ← (hcv i (by rw [hns]; exact h1)).1,
              List.getD_eq_getElem _ _ h1']
          · simp only [h1, ↓reduceIte]
            have h1' : (cw offW).length ≤ i := by rw [hcl, hns]; omega
            have hj : 2 * (ws0.word w).length - 1 - i < (cw offW).length := by rw [hcl, hns]; omega
            rw [List.getElem_append_right h1', List.getElem_reverse]
            have e2 : (cw offW).length - 1 - (i - (cw offW).length) = 2 * (ws0.word w).length - 1 - i := by
              rw [hcl, hns]; omega
            simp only [e2]
            rw [← (hcv _ (by rw [hns]; omega)).2, List.getD_eq_getElem _ _ hj]
        rw [hval] at hT'
        have hseg2 : (segPairs (segs (ra w) ++ dualSegs (segs (ra w)))).getD i (0, false) =
            (((Expr.segTgt segs ra (.cup w)).getD i (0, false, false, 0)).1,
              ((Expr.segTgt segs ra (.cup w)).getD i (0, false, false, 0)).2.1) := by
          simp only [Expr.segTgt, segPairs, List.getD_eq_getElem?_getD, List.getElem?_map]
          cases (segs (ra w) ++ dualSegs (segs (ra w)))[i]? <;> rfl
        rw [hseg2]
        exact hT'
  | .cap w, ρ, offW, offV, ms, hnd, hlen, hsegR, hw, hspell, hone, hV, hT, e, he => by
      simp only [passTurns] at he
      split_ifs at he with hrail
      · simp at he
      simp only [List.mem_singleton] at he
      subst he
      obtain ⟨hrw, hml, hmv⟩ := hV (by simpa using hrail)
      have hwm : w ∈ (Expr.cap w).addresses := by simp [Expr.addresses]
      have hn := hlen w hwm
      have hns := hsegR w hwm
      have hidx : offW + 4 * (cutsAt w).length - offW = 4 * ((cutsAt w).map Prod.snd).length := by simp
      simp only [hidx, recipeC, translateRecipeCut]
      rw [getD_slotLiftsC_cutCap, nodeSlotLifts_readCap T X ws letterCup letterCap (ra w, false)
        (hcapX _ (by simpa using hrail)) (hwc _), segSel_map]
      set W := (WordNode.dualWord (portWordAt ws (ra w, false)) ++ portWordAt ws (ra w, false)).map X.letterOf
        with hWdef
      have hW : wordPerm T.σ W = 1 := by
        rw [hWdef, List.map_append, wordPerm_append, wordPerm_dualWord hmate, mul_inv_cancel]
      have hL2 : (dualSegs (segs (ra w)) ++ segs (ra w)).length = 2 * (ws0.word w).length := by
        simp [dualSegs, hns]; omega
      refine typedSelLH_segSel_places T X.letterOf st tw P W hW _ _
        (by rw [List.length_map, hml]; simp [dualSegs]; omega) ?_ ?_ ρ ?_
      · rw [segsLetters_segPairs, segDecoWord_append, List.map_append, segDecoWord_dualSegs_letters,
          hspell w hwm, hWdef]
        simp [portWordAt]
      · intro s' hs'
        rcases List.mem_append.mp hs' with h | h
        · simp only [dualSegs, List.mem_reverse, List.mem_map] at h
          obtain ⟨s0, hs0, rfl⟩ := h
          exact hone w hwm s0 hs0
        · exact hone w hwm s' h
      · intro i hi
        rw [hL2] at hi
        set e := (Expr.srcEnds ws0 (.cap w)).getD i ((0, 0), false) with he
        have hil : i < (Expr.srcPos ws0 (.cap w)).length := by
          simp only [Expr.srcPos, List.length_append, List.length_map, List.length_reverse, Expr.length_posWord]
          omega
        have hem : e ∈ Expr.srcEnds ws0 (.cap w) := by
          rw [he, List.getD_eq_getElem _ _ (show i < (Expr.srcEnds ws0 (.cap w)).length from hil)]
          exact List.getElem_mem _
        have hpos := Expr.mem_positions_of_srcEnds ws0 hem
        have hT' := hT e hpos (by
          obtain ⟨w', hw', hxw⟩ := List.mem_flatMap.mp hpos
          obtain ⟨h1, h2⟩ := (Expr.mem_posWord ws0).mp hxw
          have hw'' : w' = w := by simpa [Expr.addresses] using hw'
          subst hw''
          rw [h1]
          have hlt : e.1.2 < (ws.word (ra e.1.1)).length := by rw [h1, hn]; exact h2
          rw [← h1]
          refine hrw _ ?_
          rw [h1] at hlt ⊢
          rw [List.getD_eq_getElem _ _ hlt]
          exact List.getElem_mem hlt)
        unfold EndTyped at hT'
        rw [endPort_srcEnds ra segs ws0 _ hnd hsegR i hil, endLift_cap_srcEnds hn ρ hi] at hT'
        have hval : val e = (ms.map (AccTerm.eval leaf fr)).getD i 1 := by
          have hlm : i < ms.length := by rw [hml, hns]; exact hi
          rw [← hmv i (by rw [hns]; exact hi), List.getD_eq_getElem (ms.map (AccTerm.eval leaf fr)) _
            (by simpa using hlm), List.getElem_map, List.getD_eq_getElem _ _ hlm]
        rw [hval] at hT'
        have hseg2 : (segPairs (dualSegs (segs (ra w)) ++ segs (ra w))).getD i (0, false) =
            (((Expr.segSrc segs ra (.cap w)).getD i (0, false, false, 0)).1,
              ((Expr.segSrc segs ra (.cap w)).getD i (0, false, false, 0)).2.1) := by
          simp only [Expr.segSrc, segPairs, List.getD_eq_getElem?_getD, List.getElem?_map]
          cases (dualSegs (segs (ra w)) ++ segs (ra w))[i]? <;> rfl
        rw [hseg2]
        exact hT'
  | .comp f g, ρ, offW, offV, ms, hnd, hlen, hsegR, hw, hspell, hone, hV, hT, e, he => by
      have hf := (List.nodup_append.mp hnd).1
      have hg := (List.nodup_append.mp hnd).2.1
      have hposF : ∀ x ∈ Expr.positions ws0 f, x.1 ∈ f.addresses := by
        intro x hx
        obtain ⟨w', hw', hxw⟩ := List.mem_flatMap.mp hx
        exact ((Expr.mem_posWord ws0).mp hxw).1 ▸ hw'
      have hposG : ∀ x ∈ Expr.positions ws0 g, x.1 ∈ g.addresses := by
        intro x hx
        obtain ⟨w', hw', hxw⟩ := List.mem_flatMap.mp hx
        exact ((Expr.mem_posWord ws0).mp hxw).1 ▸ hw'
      have hslots : slotLiftsC T X ws (turnCoords X letterCup ws) (outPC T X ws) ρ
          (recipeC NT ws ra cutsAt (.comp f g)) =
          slotLiftsC T X ws (turnCoords X letterCup ws) (outPC T X ws) ρ (recipeC NT ws ra cutsAt f) ++
            slotLiftsC T X ws (turnCoords X letterCup ws) (outPC T X ws) ρ (recipeC NT ws ra cutsAt g) := rfl
      have hlf : (slotLiftsC T X ws (turnCoords X letterCup ws) (outPC T X ws) ρ (recipeC NT ws ra cutsAt f)).length =
          wordCount (recipeC NT ws ra cutsAt f) := by
        rw [length_slotLiftsC, nWord_eq_wordCount]
      simp only [passTurns, List.mem_append] at he
      rw [hslots]
      rcases he with he | he
      · have hk := passTurns_keys NT ws ra cutsAt segs cw cv tabV rail f offW offV ms e he
        rw [List.getD_append _ _ _ _ (by rw [hlf]; omega)]
        refine passTurns_typed hmate letterCup letterCap hcupX hcapX hwc f ρ offW offV ms hf
          (fun a ha => hlen a (List.mem_append_left _ ha)) (fun a ha => hsegR a (List.mem_append_left _ ha)) hw.1
          (fun a ha => hspell a (List.mem_append_left _ ha)) (fun a ha => hone a (List.mem_append_left _ ha)) hV.1
          (fun x hx hxr => ?_) e he
        have hxf := hposF x.1 hx
        have h' := hT x (by
          simp only [Expr.positions, Expr.addresses, List.flatMap_append]
          exact List.mem_append_left _ hx) hxr
        unfold EndTyped endPort at h' ⊢
        simp only [endDual, endLift, hxf, ↓reduceIte] at h'
        exact h'
      · have hk := passTurns_keys NT ws ra cutsAt segs cw cv tabV rail g _ _ _ e he
        have hga := getD_append_length_add
          (slotLiftsC T X ws (turnCoords X letterCup ws) (outPC T X ws) ρ (recipeC NT ws ra cutsAt f))
          (slotLiftsC T X ws (turnCoords X letterCup ws) (outPC T X ws) ρ (recipeC NT ws ra cutsAt g)) []
          (e.1 - (offW + wordCount (recipeC NT ws ra cutsAt f)))
        rw [hlf] at hga
        rw [show e.1 - offW = wordCount (recipeC NT ws ra cutsAt f) +
          (e.1 - (offW + wordCount (recipeC NT ws ra cutsAt f))) by omega, hga]
        refine passTurns_typed hmate letterCup letterCap hcupX hcapX hwc g ρ _ _ _ hg
          (fun a ha => hlen a (List.mem_append_right _ ha)) (fun a ha => hsegR a (List.mem_append_right _ ha))
          hw.2 (fun a ha => hspell a (List.mem_append_right _ ha)) (fun a ha => hone a (List.mem_append_right _ ha))
          hV.2 (fun x hx hxr => ?_) e he
        have hxg := hposG x.1 hx
        have hxf : x.1.1 ∉ f.addresses := fun h' => List.disjoint_of_nodup_append hnd h' hxg
        have h' := hT x (by
          simp only [Expr.positions, Expr.addresses, List.flatMap_append]
          exact List.mem_append_right _ hx) hxr
        unfold EndTyped endPort at h' ⊢
        simp only [endDual, endLift, hxf, ↓reduceIte] at h'
        exact h'
  | .tensor f g, ρ, offW, offV, ms, hnd, hlen, hsegR, hw, hspell, hone, hV, hT, e, he => by
      have hf := (List.nodup_append.mp hnd).1
      have hg := (List.nodup_append.mp hnd).2.1
      have hposF : ∀ x ∈ Expr.positions ws0 f, x.1 ∈ f.addresses := by
        intro x hx
        obtain ⟨w', hw', hxw⟩ := List.mem_flatMap.mp hx
        exact ((Expr.mem_posWord ws0).mp hxw).1 ▸ hw'
      have hposG : ∀ x ∈ Expr.positions ws0 g, x.1 ∈ g.addresses := by
        intro x hx
        obtain ⟨w', hw', hxw⟩ := List.mem_flatMap.mp hx
        exact ((Expr.mem_posWord ws0).mp hxw).1 ▸ hw'
      have hslots : slotLiftsC T X ws (turnCoords X letterCup ws) (outPC T X ws) ρ
          (recipeC NT ws ra cutsAt (.tensor f g)) =
          slotLiftsC T X ws (turnCoords X letterCup ws) (outPC T X ws)
            (leftLift T.σ (outLettersC X ws (recipeC NT ws ra cutsAt g)) ρ) (recipeC NT ws ra cutsAt f) ++
            slotLiftsC T X ws (turnCoords X letterCup ws) (outPC T X ws) ρ (recipeC NT ws ra cutsAt g) := rfl
      have hlf : (slotLiftsC T X ws (turnCoords X letterCup ws) (outPC T X ws)
          (leftLift T.σ (outLettersC X ws (recipeC NT ws ra cutsAt g)) ρ) (recipeC NT ws ra cutsAt f)).length =
          wordCount (recipeC NT ws ra cutsAt f) := by
        rw [length_slotLiftsC, nWord_eq_wordCount]
      simp only [passTurns, List.mem_append] at he
      rw [hslots]
      rcases he with he | he
      · have hk := passTurns_keys NT ws ra cutsAt segs cw cv tabV rail f offW offV _ e he
        rw [List.getD_append _ _ _ _ (by rw [hlf]; omega)]
        refine passTurns_typed hmate letterCup letterCap hcupX hcapX hwc f _ offW offV _ hf
          (fun a ha => hlen a (List.mem_append_left _ ha)) (fun a ha => hsegR a (List.mem_append_left _ ha)) hw.1
          (fun a ha => hspell a (List.mem_append_left _ ha)) (fun a ha => hone a (List.mem_append_left _ ha)) hV.1
          (fun x hx hxr => ?_) e he
        have hxf := hposF x.1 hx
        have h' := hT x (by
          simp only [Expr.positions, Expr.addresses, List.flatMap_append]
          exact List.mem_append_left _ hx) hxr
        unfold EndTyped endPort at h' ⊢
        simp only [endDual, endLift, hxf, ↓reduceIte] at h'
        exact h'
      · have hk := passTurns_keys NT ws ra cutsAt segs cw cv tabV rail g _ _ _ e he
        have hga := getD_append_length_add
          (slotLiftsC T X ws (turnCoords X letterCup ws) (outPC T X ws)
            (leftLift T.σ (outLettersC X ws (recipeC NT ws ra cutsAt g)) ρ) (recipeC NT ws ra cutsAt f))
          (slotLiftsC T X ws (turnCoords X letterCup ws) (outPC T X ws) ρ (recipeC NT ws ra cutsAt g)) []
          (e.1 - (offW + wordCount (recipeC NT ws ra cutsAt f)))
        rw [hlf] at hga
        rw [show e.1 - offW = wordCount (recipeC NT ws ra cutsAt f) +
          (e.1 - (offW + wordCount (recipeC NT ws ra cutsAt f))) by omega, hga]
        refine passTurns_typed hmate letterCup letterCap hcupX hcapX hwc g ρ _ _ _ hg
          (fun a ha => hlen a (List.mem_append_right _ ha)) (fun a ha => hsegR a (List.mem_append_right _ ha))
          hw.2 (fun a ha => hspell a (List.mem_append_right _ ha)) (fun a ha => hone a (List.mem_append_right _ ha))
          hV.2 (fun x hx hxr => ?_) e he
        have hxg := hposG x.1 hx
        have hxf : x.1.1 ∉ f.addresses := fun h' => List.disjoint_of_nodup_append hnd h' hxg
        have h' := hT x (by
          simp only [Expr.positions, Expr.addresses, List.flatMap_append]
          exact List.mem_append_right _ hx) hxr
        unfold EndTyped endPort at h' ⊢
        simp only [endDual, endLift, hxf, ↓reduceIte] at h'
        exact h'

end Turns

end SymPlGH.Record.Direct
