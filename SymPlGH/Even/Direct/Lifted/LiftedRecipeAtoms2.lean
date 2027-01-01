module

public import SymPlGH.Even.Direct.Lifted.LiftedRecipeAtoms

/-!
# The decoders of a recipe carry their sides at the lifts

Lemmas 14.34 and 14.37, read at the lifts.

A decoder read at its output beside the identity of its leg carries its source to its target at its right lift
(`recipeFlowsL_dec`): its output layer reads the target but the leg, and the leg, a summed letter, is the leg the
decoder writes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Dec

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (sm : Fin R₀.letters → Bool)
  (NT : NodeTables R₀.signature) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
  (mr : MemberReading R₀ RT) (P : DecoProgram) (pl : H → ℕ × Bool → mr.Lift) (ev : AccTerm → mr.M)
  (y : List (Fin d)) (O : ℕ → SelWord RT) (PW : ℕ → DecoWord)

/-- **A decoder read at its output beside the identity of its leg carries its source to its target at its right
lift** (Lemma 14.37 at the lifts): the readers of its source and of its target but the leg hold the slots of their
letters at the lifts of their words, its input letters are off the summed letters, its leg is summed and is the last
letter it writes, and its words have their typed letters at the lifts. -/
theorem recipeFlowsL_dec {ρ : H} (l s t offW offV : ℕ) (ms : List AccTerm) (k : Fin R₀.signature.coupons) (r : ℕ)
    (hL : NT.listOne l = false) (hk : NT.occOf l (ws.word (ra s)) (ws.word (ra t)) = some k)
    (hd : decoderLeg NT ws l (ra t) k = some r)
    (hin : R₀.signature.input k = (ws.word (ra s)).map X.letterOf)
    (hout : R₀.signature.output k = (ws.word (ra t)).map X.letterOf) (hnc : carries k = false)
    (hne : R₀.signature.output k ≠ [])
    (hs : segDecoWord P (segs (ra s)) = PW (ra s)) (ht : segDecoWord P (segs (ra t)) = PW (ra t))
    (sz : List (ℕ × Bool × Bool × ℕ)) (sl : ℕ × Bool × Bool × ℕ) (hsegs : segs (ra t) = sz ++ [sl])
    (hsl : (segDecoWord P [sl]).length = 1)
    (hl : ms.length = (segs (ra s)).length) (hcv : (cv offV).length = (segs (ra t)).length)
    (hWL : SegLettersL T mr P outP pl ws X segs PW)
    (hcl : ∀ g (τ : TSel R₀.readerCount), TSel.letters τ = R₀.signature.input k →
      TSel.letters (couponOutL ρ k g τ) = R₀.signature.output k)
    (hun : ∀ a ∈ R₀.signature.input k, sm a = false)
    (hsum : ∀ a ∈ (R₀.signature.output k).drop (R₀.signature.output k).dropLast.length, sm a = true)
    (hy : ∀ p ∈ passCarriedLL NT ws ra cutsAt segs cw cv mr P outP pl ρ (.coupon l s t) offW offV ms, ∃ t',
      (decoWordAt P p.1.2.1.1 p.1.2.1.2.2)[p.1.2.1.2.1]? = some t' ∧
        slotVal y p.1.2.2 = ((mr.sel p.2 (ev p.1.1) t').2 : ℕ))
    (hylen : offV + nVars (recipeC NT ws ra cutsAt (.coupon l s t)) ≤ y.length) :
    RecipeFlowsL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF sm NT ra cutsAt segs cw
      cv mr P pl ev y O ρ (.coupon l s t) offW offV ms := by
  have hc : recipeC NT ws ra cutsAt (.coupon l s t) = decoderExpr k r := by
    simp [recipeC, translateRecipeCut, couponExpr, hL, hk, hd]
  have hmem : memOut NT ws ra cutsAt segs cw cv (.coupon l s t) offW offV ms = cv offV := by
    simp [memOut, hL, hk]
  have hcar : passCarriedLL NT ws ra cutsAt segs cw cv mr P outP pl ρ (.coupon l s t) offW offV ms =
      mr.carriedAtL P (pl ρ (ra s, false)) offV (segs (ra s)) ms ++
        mr.carriedAtL P (pl ρ (ra t, false)) (offV + (R₀.signature.input k).length + 1) (segs (ra t)).dropLast
          (cv offV) := by
    simp [passCarriedLL, hL, hk, hd]
  rw [hcar, hsegs, List.dropLast_concat] at hy
  have hcvl : (cv offV).length = sz.length + 1 := by rw [hcv, hsegs]; simp
  set A := mr.den P (pl ρ (ra s, false)) ((segSel (R := R₀) (segs (ra s)) ms).map ev) with hAdef
  set lt := pl ρ (ra t, false) with hlt
  set B := mr.den P lt ((segSel (R := R₀) sz ((cv offV).take sz.length)).map ev) with hBdef
  set C := mr.den P (mr.after lt (mr.termLetters P (segSel (R := R₀) sz ((cv offV).take sz.length))))
    ((segSel (R := R₀) [sl] ((cv offV).drop sz.length)).map ev) with hCdef
  have hBC : mr.den P lt ((segSel (R := R₀) (segs (ra t)) (cv offV)).map ev) = B ++ C := by
    rw [hsegs, ← mr.den_segSel_append_reading P lt sz [sl] _ _ ev (by rw [List.length_take]; omega),
      List.take_append_drop]
  have hsA : sideDenL mr P outP pl segs ρ (srcPorts ra (.coupon l s t)) ms ev = A :=
    sideDenL_single outP segs mr P pl ev ρ (ra s, false) ms (by simpa [portSegsAt] using hl)
  have hsB : sideDenL mr P outP pl segs ρ (tgtPorts ra (.coupon l s t)) (cv offV) ev = B ++ C := by
    rw [← hBC]
    exact sideDenL_single outP segs mr P pl ev ρ (ra t, false) (cv offV) (by simpa [portSegsAt] using hcv)
  have hAl : SelWord.letters A = T.word (R₀.signature.input k)
      (permLift (outP (.identity (ra s, false))) ρ) := by
    have := hWL ρ (ra s, false) ms ev hs (by simpa [portSegsAt] using hl.symm)
    simpa [portSegsAt, portWordAt, hin] using this
  have hBCl : SelWord.letters (B ++ C) = T.word (R₀.signature.output k)
      (permLift (outP (.identity (ra t, false))) ρ) := by
    have := hWL ρ (ra t, false) (cv offV) ev ht (by simpa [portSegsAt] using hcv.symm)
    rw [← hBC]
    simpa [portSegsAt, portWordAt, hout] using this
  have hAlen : A.length = (R₀.signature.input k).length := by
    have := congrArg List.length hAl
    simpa [SelWord.letters, LiftedLetters.length_word] using this
  have hCl : C.length = 1 := by
    rw [hCdef, mr.length_den_segSel_reading P _ [sl] _ ev (by rw [List.length_drop]; simp; omega)]
    exact hsl
  have hBClen : B.length + C.length = (R₀.signature.output k).length := by
    have := congrArg List.length hBCl
    simpa [SelWord.letters, LiftedLetters.length_word] using this
  have hdl : (R₀.signature.output k).dropLast.length + 1 = (R₀.signature.output k).length := by
    rw [List.length_dropLast]
    have : 0 < (R₀.signature.output k).length := List.length_pos_of_ne_nil hne
    omega
  have hBlen : B.length = (R₀.signature.output k).dropLast.length := by omega
  have hsplitO : R₀.signature.output k = (R₀.signature.output k).dropLast ++
      (R₀.signature.output k).drop (R₀.signature.output k).dropLast.length := by
    conv_lhs => rw [← List.take_append_drop (R₀.signature.output k).dropLast.length (R₀.signature.output k)]
    rw [List.length_dropLast, ← List.dropLast_eq_take]
  have hBl : SelWord.letters B = T.word (R₀.signature.output k).dropLast
      (permLift (outP (.identity (ra t, false))) ρ) := by
    have e := hBCl
    rw [hsplitO, LiftedLetters.word_append, SelWord.letters_append] at e
    exact (List.append_inj e (by simp [SelWord.letters, LiftedLetters.length_word, hBlen])).1
  have nv : nVars (decoderExpr (S := R₀.signature) k r) =
      (R₀.signature.input k).length + (1 + (R₀.signature.output k).dropLast.length) := by
    simp [decoderExpr, nVars, CExpr.varKinds]
    omega
  have hylen' : offV + ((R₀.signature.input k).length + (1 + (R₀.signature.output k).dropLast.length)) ≤
      y.length := by
    rw [← nv, ← hc]; exact hylen
  have hyi : (y.drop offV).take A.length = selTurns hr A :=
    mr.take_drop_selTurns_reading P hr ev y _ offV (segs (ra s)) ms hl.symm (by rw [hAlen]; omega)
      fun p hp => hy p (List.mem_append_left _ hp)
  have hszl : sz.length = ((cv offV).take sz.length).length := by rw [List.length_take]; omega
  have hyo : (y.drop (offV + (R₀.signature.input k).length + 1)).take B.length = selTurns hr B :=
    mr.take_drop_selTurns_reading P hr ev y _ _ sz ((cv offV).take sz.length) hszl (by rw [hBlen]; omega)
      fun p hp => hy p (List.mem_append_right _ (by rw [← mr.carriedAtL_take P _ _ sz (cv offV)]; exact hp))
  have hlt' : (R₀.signature.input k).length < (y.drop offV).length := by rw [List.length_drop]; omega
  obtain ⟨yk, hyk⟩ : ∃ yk, (y.drop offV).drop (R₀.signature.input k).length =
      yk :: (y.drop offV).drop ((R₀.signature.input k).length + 1) :=
    ⟨_, List.drop_eq_getElem_cons hlt'⟩
  have e1 : (y.drop offV).take (R₀.signature.input k).length = selTurns hr A := by rw [← hAlen]; exact hyi
  have e2 : ((y.drop offV).drop ((R₀.signature.input k).length + 1)).take
      (R₀.signature.output k).dropLast.length = selTurns hr B := by
    rw [List.drop_drop, ← hBlen, ← hyo, Nat.add_assoc]
  have hsplit : (y.drop offV).take ((R₀.signature.input k).length +
      (1 + (R₀.signature.output k).dropLast.length)) = selTurns hr A ++ yk :: selTurns hr B := by
    rw [List.take_add, e1, hyk, Nat.add_comm 1, List.take_succ_cons, e2]
  simp only [RecipeFlowsL]
  rw [hc, nv, hsplit, hsA, hmem, hsB]
  have hu : sideLetters X ws (srcPorts ra (.coupon l s t)) = R₀.signature.input k := by
    simp [sideLetters, srcPorts, portWordAt, hin]
  have hv : sideLetters X ws (tgtPorts ra (.coupon l s t)) = (R₀.signature.output k).dropLast ++
      (R₀.signature.output k).drop (R₀.signature.output k).dropLast.length := by
    rw [← hsplitO]
    simp [sideLetters, tgtPorts, portWordAt, hout]
  rw [hu, hv]
  exact flowAtL_decoderExpr T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm k r hnc hcl
    hun _ rfl hsum _ _ _ _ A B C (slotsOf_selTurns T hreaders hr _ _ A hAl) (slotsOf_selTurns T hreaders hr _ _ B hBl)
    (by rw [hCl, List.length_drop]; omega)

/-- **A read cup of a recipe starts its strands at the slots of its oracle value at its right lift**
(Lemmas 14.34 and 14.37 at the lifts): when the oracle value at its word node has the typed letters of the word and its
dual at a lift, the positions of its target and diagonal positions. -/
theorem recipeFlowsL_cup {ρ : H} (w offW offV : ℕ) (ms : List AccTerm) (lc : H)
    (hS : SelWord.letters (O offW) =
      T.word ((portWordAt ws (ra w, false) ++ WordNode.dualWord (portWordAt ws (ra w, false))).map X.letterOf) lc)
    (hB : (sideDenL mr P outP pl segs ρ [(ra w, false), (ra w, true)] (cw offW ++ (cw offW).reverse) ev).length =
      (portWordAt ws (ra w, false) ++ WordNode.dualWord (portWordAt ws (ra w, false))).length)
    (hpos : ∀ i < (portWordAt ws (ra w, false) ++ WordNode.dualWord (portWordAt ws (ra w, false))).length,
      RT.posOf (O offW) i =
        RT.posOf (sideDenL mr P outP pl segs ρ [(ra w, false), (ra w, true)] (cw offW ++ (cw offW).reverse) ev) i)
    (hdiag : TurnDiag (portWordAt ws (ra w, false)).length (RT.posOf (O offW))) :
    RecipeFlowsL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF sm NT ra cutsAt segs cw
      cv mr P pl ev y O ρ (.cup w) offW offV ms := by
  simp only [RecipeFlowsL]
  have hc : recipeC NT ws ra cutsAt (.cup w) = .cup (ra w, false) := rfl
  have ht : oracleTurns hr (SelAlg.explicit RT) O (CExpr.cup (S := R₀.signature) (ra w, false)) offW =
      selTurns hr (O offW) := rfl
  have hu : sideLetters X ws (tgtPorts ra (.cup w)) =
      (portWordAt ws (ra w, false) ++ WordNode.dualWord (portWordAt ws (ra w, false))).map X.letterOf := by
    simp [sideLetters, tgtPorts, portWordAt]
  have hsrc : sideDenL mr P outP pl segs ρ (srcPorts ra (.cup w)) ms ev = [] := rfl
  have hmem : memOut NT ws ra cutsAt segs cw cv (.cup w) offW offV ms = cw offW ++ (cw offW).reverse := rfl
  rw [hc, ht, hu, hsrc, hmem]
  exact flowAtL_cup T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF sm _ _ lc _ _ hS hB
    hpos hdiag

/-- **A cap of a recipe reading no slots carries its source to the empty word at its right lift.** -/
theorem recipeFlowsL_cap_noSlots {ρ : H} (w offW offV : ℕ) (ms : List AccTerm) (hcuts : cutsAt w = [])
    (h0 : turnCoords X letterCup ws (.cap (ra w, false)) = []) :
    RecipeFlowsL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF sm NT ra cutsAt segs cw
      cv mr P pl ev y O ρ (.cap w) offW offV ms := by
  simp only [RecipeFlowsL]
  have hc : recipeC NT ws ra cutsAt (.cap w) = .cap (ra w, false) := by
    simp [recipeC, translateRecipeCut, hcuts, cutCap]
  rw [hc]
  exact flowAtL_cap_noSlots T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm _ _ _ _ _ h0

end Dec

end SymPlGH.Record.Direct
