module

public import SymPlGH.Even.Direct.Lifted.LiftedRecipeCarried
public import SymPlGH.Even.Direct.Lifted.LiftedRecipeFlow

/-!
# The occurrences of a recipe carry their sides at the lifts

Lemmas 14.34 and 14.37, read at the lifts.

The words of a recipe have their typed letters at the lifts (`SegLettersL`): a word read from the left lift of its right
end `λ` has the typed word of its letters at that left lift. The readers of an occurrence read the positions of its two
sides (`slotsOf_selTurns`), so an occurrence read at its two sides carries its source to its target at its right lift
(`recipeFlowsL_occ`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section Slots

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d)

include hreaders in
/-- **The slots of a typed word of untyped letters are slots of the letters**, at its positions. -/
theorem slotsOf_selTurns (u : List (Fin R₀.letters)) (l : H) (S : SelWord RT)
    (hS : SelWord.letters S = T.word u l) : SlotsOf (ls := u) (selTurns hr S) S := by
  obtain ⟨tw, htw, hl, hp⟩ := readsSel_selTurns_word T hreaders hr u l S hS
  have hSl : S.length = u.length := by
    have := congrArg List.length hS
    simpa [SelWord.letters, LiftedLetters.length_word] using this
  refine ⟨by simp [hSl], hSl, fun i hi hy => ?_, fun i hi => ?_⟩
  · have hpi := hp i hi
    have e : LiftedLetters.slotPos (selTurns hr S) i = (((selTurns hr S)[i]'hy) : ℕ) := by
      simp [LiftedLetters.slotPos, List.getElem?_eq_getElem hy]
    have hb : (tw.pos i) < R₀.readerCount (u[i]'hi) := by
      have htl : tw.length = u.length := by
        have := congrArg List.length hl; simpa [TSel.letters] using this
      have hti : i < tw.length := by rw [htl]; exact hi
      have hlet : (tw[i]'hti).1 = u[i]'hi := by
        have := congrArg (fun w => w[i]?) hl
        simp only [TSel.letters, List.getElem?_map, List.getElem?_eq_getElem hti, List.getElem?_eq_getElem hi,
          Option.map_some, Option.some.injEq] at this
        exact this
      calc tw.pos i = (tw[i]'hti).2.val := by simp [TSel.pos, List.getElem?_eq_getElem hti]
        _ < R₀.readerCount (tw[i]'hti).1 := (tw[i]'hti).2.isLt
        _ = R₀.readerCount (u[i]'hi) := by rw [hlet]
    have hs : (((selTurns hr S)[i]'hy) : ℕ) = RT.posOf S i := by
      have hiS : i < S.length := by rw [hSl]; exact hi
      simp [selTurns, RecordDatum.posOf, List.getElem?_eq_getElem hiS]
    rw [hs, ← hpi]
    exact hb
  · have hiS : i < S.length := by rw [hSl]; exact hi
    simp [LiftedLetters.slotPos, selTurns, RecordDatum.posOf, List.getElem?_eq_getElem hiS]

end Slots

section WordLifts

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (mr : MemberReading R₀ RT) (P : DecoProgram)
  (outP : CExpr R₀.signature → H) (pl : H → ℕ × Bool → mr.Lift) (ws : WordProgram)
  (X : CompressedExpansion R₀.signature) (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (PW : ℕ → DecoWord)

/-- **The words of a recipe have their typed letters at the lifts** (Lemma 14.34): a word decorated by its segments,
read from the left lift of its right end `λ` under any members, has the typed word of its letters at that left lift. -/
def SegLettersL : Prop :=
  ∀ (lam : H) (q : ℕ × Bool) (ms : List AccTerm) (ev : AccTerm → mr.M), segDecoWord P (segs q.1) = PW q.1 →
    (portSegsAt segs id q).length = ms.length →
    SelWord.letters (mr.den P (pl lam q) ((segSel (R := R₀) (portSegsAt segs id q) ms).map ev)) =
      T.word ((portWordAt ws q).map X.letterOf) (permLift (outP (.identity q)) lam)

end WordLifts

section Occ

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

/-- The side denotation of one port is the denotation of its segment selection. -/
theorem sideDenL_single (ρ : H) (q : ℕ × Bool) (ms : List AccTerm)
    (hl : ms.length = (portSegsAt segs id q).length) :
    sideDenL mr P outP pl segs ρ [q] ms ev =
      mr.den P (pl ρ q) ((segSel (R := R₀) (portSegsAt segs id q) ms).map ev) := by
  simp only [sideDenL, rowPermL, List.append_nil]
  rw [List.take_of_length_le (le_of_eq hl)]
  congr 2
  simp [permLift]

/-- **An occurrence read at its two sides carries its source to its target at its right lift** (Lemmas 14.34 and 14.37
at the lifts): when the readers of its two sides hold the slots of their letters at the lifts of their words, its
input letters are off the summed letters and its words have their typed letters at the lifts. -/
theorem recipeFlowsL_occ {ρ : H} (l s t offW offV : ℕ) (ms : List AccTerm) (k : Fin R₀.signature.coupons)
    (hL : NT.listOne l = false) (hk : NT.occOf l (ws.word (ra s)) (ws.word (ra t)) = some k)
    (hd : decoderLeg NT ws l (ra t) k = none)
    (hin : R₀.signature.input k = (ws.word (ra s)).map X.letterOf)
    (hout : R₀.signature.output k = (ws.word (ra t)).map X.letterOf) (hnc : carries k = false)
    (hs : segDecoWord P (segs (ra s)) = PW (ra s)) (ht : segDecoWord P (segs (ra t)) = PW (ra t))
    (hl : ms.length = (segs (ra s)).length) (hcv : (cv offV).length = (segs (ra t)).length)
    (hWL : SegLettersL T mr P outP pl ws X segs PW)
    (hcl : ∀ g (τ : TSel R₀.readerCount), TSel.letters τ = R₀.signature.input k →
      (couponOutL ρ k g τ).length = (R₀.signature.output k).length)
    (hun : ∀ a ∈ R₀.signature.input k, sm a = false)
    (hy : ∀ p ∈ passCarriedLL NT ws ra cutsAt segs cw cv mr P outP pl ρ (.coupon l s t) offW offV ms, ∃ t',
      (decoWordAt P p.1.2.1.1 p.1.2.1.2.2)[p.1.2.1.2.1]? = some t' ∧
        slotVal y p.1.2.2 = ((mr.sel p.2 (ev p.1.1) t').2 : ℕ))
    (hylen : offV + nVars (recipeC NT ws ra cutsAt (.coupon l s t)) ≤ y.length) :
    RecipeFlowsL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF sm NT ra cutsAt segs cw
      cv mr P pl ev y O ρ (.coupon l s t) offW offV ms := by
  have hc : recipeC NT ws ra cutsAt (.coupon l s t) = occExpr k := by
    simp [recipeC, translateRecipeCut, couponExpr, hL, hk, hd]
  have hmem : memOut NT ws ra cutsAt segs cw cv (.coupon l s t) offW offV ms = cv offV := by
    simp [memOut, hL, hk]
  have hcar : passCarriedLL NT ws ra cutsAt segs cw cv mr P outP pl ρ (.coupon l s t) offW offV ms =
      mr.carriedAtL P (pl ρ (ra s, false)) offV (segs (ra s)) ms ++
        mr.carriedAtL P (pl ρ (ra t, false)) (offV + (R₀.signature.input k).length + 1) (segs (ra t)) (cv offV) := by
    simp [passCarriedLL, hL, hk, hd]
  rw [hcar] at hy
  set A := mr.den P (pl ρ (ra s, false)) ((segSel (R := R₀) (segs (ra s)) ms).map ev) with hAdef
  set B := mr.den P (pl ρ (ra t, false)) ((segSel (R := R₀) (segs (ra t)) (cv offV)).map ev) with hBdef
  have hsA : sideDenL mr P outP pl segs ρ (srcPorts ra (.coupon l s t)) ms ev = A :=
    sideDenL_single outP segs mr P pl ev ρ (ra s, false) ms (by simpa [portSegsAt] using hl)
  have hsB : sideDenL mr P outP pl segs ρ (tgtPorts ra (.coupon l s t)) (cv offV) ev = B :=
    sideDenL_single outP segs mr P pl ev ρ (ra t, false) (cv offV) (by simpa [portSegsAt] using hcv)
  have hAl : SelWord.letters A = T.word (R₀.signature.input k)
      (permLift (outP (.identity (ra s, false))) ρ) := by
    have := hWL ρ (ra s, false) ms ev hs (by simpa [portSegsAt] using hl.symm)
    simpa [portSegsAt, portWordAt, hin] using this
  have hBl : SelWord.letters B = T.word (R₀.signature.output k)
      (permLift (outP (.identity (ra t, false))) ρ) := by
    have := hWL ρ (ra t, false) (cv offV) ev ht (by simpa [portSegsAt] using hcv.symm)
    simpa [portSegsAt, portWordAt, hout] using this
  have hAlen : A.length = (R₀.signature.input k).length := by
    have := congrArg List.length hAl
    simpa [SelWord.letters, LiftedLetters.length_word] using this
  have hBlen : B.length = (R₀.signature.output k).length := by
    have := congrArg List.length hBl
    simpa [SelWord.letters, LiftedLetters.length_word] using this
  have nv : nVars (occExpr (S := R₀.signature) k) =
      (R₀.signature.input k).length + (1 + (R₀.signature.output k).length) := by
    simp [occExpr, nVars, CExpr.varKinds]
    omega
  have hylen' : offV + ((R₀.signature.input k).length + (1 + (R₀.signature.output k).length)) ≤ y.length := by
    rw [← nv, ← hc]; exact hylen
  have hyi : (y.drop offV).take A.length = selTurns hr A :=
    mr.take_drop_selTurns_reading P hr ev y _ offV (segs (ra s)) ms hl.symm (by rw [hAlen]; omega)
      fun p hp => hy p (List.mem_append_left _ hp)
  have hyo : (y.drop (offV + (R₀.signature.input k).length + 1)).take B.length = selTurns hr B :=
    mr.take_drop_selTurns_reading P hr ev y _ _ (segs (ra t)) (cv offV) hcv.symm (by rw [hBlen]; omega)
      fun p hp => hy p (List.mem_append_right _ hp)
  have hlt : (R₀.signature.input k).length < (y.drop offV).length := by rw [List.length_drop]; omega
  obtain ⟨yk, hyk⟩ : ∃ yk, (y.drop offV).drop (R₀.signature.input k).length =
      yk :: (y.drop offV).drop ((R₀.signature.input k).length + 1) :=
    ⟨_, List.drop_eq_getElem_cons hlt⟩
  have e1 : (y.drop offV).take (R₀.signature.input k).length = selTurns hr A := by rw [← hAlen]; exact hyi
  have e2 : ((y.drop offV).drop ((R₀.signature.input k).length + 1)).take (R₀.signature.output k).length =
      selTurns hr B := by
    rw [List.drop_drop, ← hBlen, ← hyo, Nat.add_assoc]
  have hsplit : (y.drop offV).take ((R₀.signature.input k).length + (1 + (R₀.signature.output k).length)) =
      selTurns hr A ++ yk :: selTurns hr B := by
    rw [List.take_add, e1, hyk, Nat.add_comm 1, List.take_succ_cons, e2]
  simp only [RecipeFlowsL]
  rw [hc, nv, hsplit, hsA, hmem, hsB]
  have hu : sideLetters X ws (srcPorts ra (.coupon l s t)) = R₀.signature.input k := by
    simp [sideLetters, srcPorts, portWordAt, hin]
  have hv : sideLetters X ws (tgtPorts ra (.coupon l s t)) = R₀.signature.output k := by
    simp [sideLetters, tgtPorts, portWordAt, hout]
  rw [hu, hv]
  exact flowAtL_occExpr T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm k hnc hcl hun
    _ _ _ _ A B (slotsOf_selTurns T hreaders hr _ _ A hAl) (slotsOf_selTurns T hreaders hr _ _ B hBl)

end Occ

end SymPlGH.Record.Direct
