module

public import SymPlGH.Even.Direct.Lifted.LiftedFlowAt

/-!
# The occurrences of a recipe at the lifts

Lemmas 14.34 and 14.37, read at the lifts.

An occurrence read at its two sides (`occExpr`) carries no positions: its input reader layer reads the positions of
its input and its output reader layer starts the strands of its outputs at the slots of the tuple, so at the lifts it
carries a word agreeing with its input to the word read by its output layer (`flowAtL_occExpr`). A decoder read at its
output beside the identity of its leg (`decoderExpr`) carries its input to the word of its output layer followed by the
leg it writes (`flowAtL_decoderExpr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Reads

variable {n : ℕ} {readers : Fin n → ℕ} {d : ℕ}

/-- **A reader layer reads a tuple of slots of its letters**: the selected word of its letters at those slots. -/
theorem readsSel_of_bound : ∀ (ls : List (Fin n)) (y : List (Fin d)), y.length = ls.length →
    (∀ i (hi : i < ls.length) (hy : i < y.length), (y[i]'hy).val < readers (ls[i]'hi)) →
    ∃ tw : TSel readers, readsSel ls y = some tw ∧ TSel.letters tw = ls
  | [], [], _, _ => ⟨[], rfl, rfl⟩
  | a :: w, t :: y, hl, hb => by
      have ht : t.val < readers a := hb 0 (by simp) (by simp)
      obtain ⟨tw, h, hle⟩ := readsSel_of_bound w y (by simpa using hl) fun i hi hy =>
        hb (i + 1) (by simpa using hi) (by simpa using hy)
      refine ⟨⟨a, ⟨t.val, ht⟩⟩ :: tw, ?_, ?_⟩
      · simp only [readsSel, ht, ↓reduceDIte, h, Option.map_some]
      · simp [TSel.letters, ← hle]
  | [], _ :: _, hl, _ => absurd hl (by simp)
  | _ :: _, [], hl, _ => absurd hl (by simp)

/-- A read selection has one entry per letter. -/
theorem length_of_readsSel : ∀ (ls : List (Fin n)) (y : List (Fin d)) (tw : TSel readers),
    readsSel ls y = some tw → tw.length = ls.length
  | [], _, tw, h => by simp only [readsSel, Option.some.injEq] at h; subst h; rfl
  | a :: w, t :: y, tw, h => by
      simp only [readsSel] at h
      split_ifs at h with ht
      obtain ⟨tw', h', rfl⟩ := Option.map_eq_some_iff.mp h
      simp [length_of_readsSel w y tw' h']
  | _ :: _, [], _, h => by simp [readsSel] at h

end Reads

section Occ

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (sm : Fin R₀.letters → Bool)

/-- The slots of a tuple of a reader layer, as a bound for its letters and as positions of a typed word. -/
def SlotsOf (ls : List (Fin R₀.letters)) (y : List (Fin d)) (A : SelWord RT) : Prop :=
  y.length = ls.length ∧ A.length = ls.length ∧
    (∀ i (hi : i < ls.length) (hy : i < y.length), (y[i]'hy).val < R₀.readerCount (ls[i]'hi)) ∧
    ∀ i < ls.length, LiftedLetters.slotPos y i = RT.posOf A i

/-- A selection has one variable per letter. -/
theorem nVars_select' {n : ℕ} {S : CouponSignature n} (ls : List (Fin n)) :
    nVars (CExpr.select (S := S) ls) = ls.length := by
  simp [nVars, CExpr.varKinds]

/-- **An occurrence read at its two sides carries its input to the word of its output layer at the lifts**
(Lemma 14.34): when it carries no positions, its input letters are off the summed letters and the tuple reads at its
input layer the positions of the input word and at its output layer those of the output word. -/
theorem flowAtL_occExpr {ρ : H} (k : Fin R₀.signature.coupons) (noCarry : carries k = false)
    (hcl : ∀ g (τ : TSel R₀.readerCount), TSel.letters τ = R₀.signature.input k →
      (couponOutL ρ k g τ).length = (R₀.signature.output k).length)
    (hun : ∀ a ∈ R₀.signature.input k, sm a = false) (yi yo : List (Fin d)) (yk : Fin d) (t : List (Fin d))
    (A B : SelWord RT) (hA : SlotsOf (ls := R₀.signature.input k) yi A)
    (hB : SlotsOf (ls := R₀.signature.output k) yo B) :
    FlowAtL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm ρ (occExpr k)
      (yi ++ yk :: yo) t (R₀.signature.input k) (R₀.signature.output k) A B := by
  intro σ hσ
  obtain ⟨tw, htw, hlw⟩ := readsSel_of_bound (readers := R₀.readerCount) _ yi hA.1 hA.2.2.1
  obtain ⟨two, htwo, hlwo⟩ := readsSel_of_bound (readers := R₀.readerCount) _ yo hB.1 hB.2.2.1
  have hσl : σ.length = (R₀.signature.input k).length := by
    rw [hσ.length, hA.2.1]
  have hyi : (yi ++ yk :: yo).take (R₀.signature.input k).length = yi := by
    rw [← hA.1, List.take_left' rfl]
  have hyr : (yi ++ yk :: yo).drop (R₀.signature.input k).length = yk :: yo := by
    rw [← hA.1, List.drop_left' rfl]
  have htwl : tw.length = (R₀.signature.input k).length := length_of_readsSel _ _ _ htw
  have htwol : two.length = (R₀.signature.output k).length := length_of_readsSel _ _ _ htwo
  have hpos : ∀ i < (R₀.signature.input k).length, σ.pos i = tw.pos i := by
    intro i hi
    have e1 := hσ.2.2 i _ (List.getElem?_eq_getElem hi) (hun _ (List.getElem_mem hi))
    rw [e1, ← hA.2.2.2 i hi, pos_of_readsSel _ _ _ htw i hi]
  refine ⟨?_, ?_⟩
  · simp only [occExpr, LiftedLetters.StrandCompatibleCL, occReadNode, occReadLeg, noCarry, Bool.not_false,
      Bool.or_false, and_true, Bool.false_eq_true, ↓reduceIte, nVars_select']
    rw [hyi, htw]
    exact hpos
  · simp only [occExpr, LiftedLetters.flowCL, nVars_select']
    rw [hyi, htw, hyr]
    have hn1 : nVars (CExpr.occ (S := R₀.signature) k) = 1 := rfl
    simp only [Option.map_some, Option.getD_some, List.drop_eq_nil_of_le (le_of_eq hσl), List.append_nil, hn1,
      List.drop_succ_cons, List.drop_zero]
    rw [htwo]
    simp only [Option.map_some, Option.getD_some]
    have hc := hcl (topCL code act inProgram outP (.occ k) ((yk :: yo).take 1) ρ) tw hlw
    rw [List.drop_eq_nil_of_le (le_of_eq hc), List.append_nil]
    refine ⟨hlwo, hB.2.1, fun i a hi _ => ?_⟩
    have hi' : i < (R₀.signature.output k).length := (List.getElem?_eq_some_iff.mp hi).1
    rw [pos_of_readsSel _ _ _ htwo i hi', hB.2.2.2 i hi']

/-- **A decoder read at its output beside the identity of its leg carries its input at the lifts** (Lemma 14.37):
to the word of its output layer followed by the leg it writes, the leg being summed. -/
theorem flowAtL_decoderExpr {ρ : H} (k : Fin R₀.signature.coupons) (r : ℕ) (noCarry : carries k = false)
    (hcl : ∀ g (τ : TSel R₀.readerCount), TSel.letters τ = R₀.signature.input k →
      TSel.letters (couponOutL ρ k g τ) = R₀.signature.output k)
    (hun : ∀ a ∈ R₀.signature.input k, sm a = false) (leg : List (Fin R₀.letters))
    (hleg : (R₀.signature.output k).drop (R₀.signature.output k).dropLast.length = leg)
    (hsum : ∀ a ∈ leg, sm a = true) (yi yo : List (Fin d)) (yk : Fin d) (t : List (Fin d))
    (A B C : SelWord RT) (hA : SlotsOf (ls := R₀.signature.input k) yi A)
    (hB : SlotsOf (ls := (R₀.signature.output k).dropLast) yo B) (hC : C.length = leg.length) :
    FlowAtL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm ρ (decoderExpr k r)
      (yi ++ yk :: yo) t (R₀.signature.input k) ((R₀.signature.output k).dropLast ++ leg) A (B ++ C) := by
  intro σ hσ
  obtain ⟨tw, htw, hlw⟩ := readsSel_of_bound (readers := R₀.readerCount) _ yi hA.1 hA.2.2.1
  obtain ⟨two, htwo, hlwo⟩ := readsSel_of_bound (readers := R₀.readerCount) _ yo hB.1 hB.2.2.1
  have hσl : σ.length = (R₀.signature.input k).length := by
    rw [hσ.length, hA.2.1]
  have hyi : (yi ++ yk :: yo).take (R₀.signature.input k).length = yi := by
    rw [← hA.1, List.take_left' rfl]
  have hyr : (yi ++ yk :: yo).drop (R₀.signature.input k).length = yk :: yo := by
    rw [← hA.1, List.drop_left' rfl]
  have hpos : ∀ i < (R₀.signature.input k).length, σ.pos i = tw.pos i := by
    intro i hi
    have e1 := hσ.2.2 i _ (List.getElem?_eq_getElem hi) (hun _ (List.getElem_mem hi))
    rw [e1, ← hA.2.2.2 i hi, pos_of_readsSel _ _ _ htw i hi]
  refine ⟨?_, ?_⟩
  · simp only [decoderExpr, LiftedLetters.StrandCompatibleCL, occReadNode, occReadLeg, noCarry, Bool.not_false,
      Bool.or_false, Bool.false_or, and_true, Bool.false_eq_true, ↓reduceIte, nVars_select']
    rw [hyi, htw]
    exact hpos
  · have hc := hcl (topCL code act inProgram outP (.occ k) ((yk :: yo).take 1) ρ) tw hlw
    set W := couponOutL ρ k (topCL code act inProgram outP (.occ k) ((yk :: yo).take 1) ρ) tw with hW
    have hWl : W.length = (R₀.signature.output k).length := by
      have := congrArg List.length hc; simpa [TSel.letters] using this
    have hn1 : nVars (CExpr.occ (S := R₀.signature) k) = 1 := rfl
    have hinS : inLen ws (CExpr.select (S := R₀.signature) (R₀.signature.output k).dropLast) =
        (R₀.signature.output k).dropLast.length := by
      simp [inLen]
    simp only [decoderExpr, LiftedLetters.flowCL, nVars_select']
    rw [hyi, htw, hyr]
    simp only [Option.map_some, Option.getD_some, List.drop_eq_nil_of_le (le_of_eq hσl), List.append_nil, hn1,
      List.drop_succ_cons, List.drop_zero, ← hW]
    rw [show yo.take (R₀.signature.output k).dropLast.length = yo by rw [← hB.1, List.take_length], hinS, htwo]
    have hmvG : ∀ h l (τ : TSel R₀.readerCount), (T.moveSel R₀.readerCount hreaders h l τ).length = τ.length :=
      fun h l τ => by
        have := congrArg List.length (T.letters_moveSel R₀.readerCount hreaders h l τ)
        simpa [TSel.letters] using this
    simp only [Option.map_some, Option.getD_some]
    rw [List.drop_eq_nil_of_le ((hmvG _ _ _).trans_le (List.length_take_le _ _)), List.append_nil]
    have hWd : TSel.letters (W.drop (R₀.signature.output k).dropLast.length) = leg := by
      rw [TSel.letters, List.map_drop, ← TSel.letters, hc, hleg]
    refine SelAgreeL.append sm ⟨hlwo, hB.2.1, fun i a hi _ => ?_⟩ ⟨hWd, hC, fun i a hi hs => ?_⟩
    · have hi' : i < (R₀.signature.output k).dropLast.length := (List.getElem?_eq_some_iff.mp hi).1
      rw [pos_of_readsSel _ _ _ htwo i hi', hB.2.2.2 i hi']
    · rw [hsum a (List.mem_of_getElem? hi)] at hs
      exact absurd hs (by simp)

end Occ

section Turns

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d)

include hreaders in
/-- **A reader layer reads the slots of a typed word of its letters**: at the slots of a selected word whose letters
are the typed word of the letters of the layer at a lift, the layer reads a word with the letters of the layer and the
positions of the selected word. -/
theorem readsSel_selTurns_word : ∀ (u : List (Fin R₀.letters)) (l : H) (S : SelWord RT),
    SelWord.letters S = T.word u l →
    ∃ tw : TSel R₀.readerCount, readsSel u (selTurns hr S) = some tw ∧ TSel.letters tw = u ∧
      ∀ i < u.length, tw.pos i = RT.posOf S i
  | [], _, [], _ => ⟨[], rfl, rfl, fun _ hi => absurd hi (by simp)⟩
  | a :: w, l, s :: S, h => by
      simp only [SelWord.letters, List.map_cons, LiftedLetters.word, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := h
      obtain ⟨tw, htw, hl, hp⟩ := readsSel_selTurns_word w (T.σ a * l) S h2
      have hb : (s.2 : ℕ) < R₀.readerCount a :=
        calc (s.2 : ℕ) < RT.readerCount s.1 := s.2.isLt
          _ = R₀.readerCount a := by rw [h1, hreaders]
      refine ⟨⟨a, ⟨s.2, hb⟩⟩ :: tw, ?_, by simp [TSel.letters, ← hl], fun i hi => ?_⟩
      · simp only [selTurns, List.map_cons, readsSel]
        simp only [hb, ↓reduceDIte]
        simp only [selTurns] at htw
        rw [htw]
        rfl
      · cases i with
        | zero => simp [TSel.pos, RecordDatum.posOf]
        | succ i =>
            have := hp i (by simp only [List.length_cons] at hi; omega)
            simpa [TSel.pos, RecordDatum.posOf] using this
  | [], _, _ :: _, h => absurd h (by simp [SelWord.letters, LiftedLetters.word])
  | _ :: _, _, [], h => absurd h (by simp [SelWord.letters, LiftedLetters.word])

end Turns

section Cup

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

/-- **A read cup starts its strands at the slots of its oracle value at the lifts** (Section 12): when the
oracle value has the typed letters of the word and its dual at a lift, the positions of the target and diagonal
positions, the cup carries the empty word to a word agreeing with its target. -/
theorem flowAtL_cup {ρ : H} (q : ℕ × Bool) (y : List (Fin d)) (l : H) (S B : SelWord RT)
    (hS : SelWord.letters S = T.word ((portWordAt ws q ++ WordNode.dualWord (portWordAt ws q)).map X.letterOf) l)
    (hB : B.length = (portWordAt ws q ++ WordNode.dualWord (portWordAt ws q)).length)
    (hpos : ∀ i < (portWordAt ws q ++ WordNode.dualWord (portWordAt ws q)).length, RT.posOf S i = RT.posOf B i)
    (hdiag : TurnDiag (portWordAt ws q).length (RT.posOf S)) :
    FlowAtL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm ρ (.cup q) y
      (selTurns hr S) [] ((portWordAt ws q ++ WordNode.dualWord (portWordAt ws q)).map X.letterOf) [] B := by
  intro σ _
  obtain ⟨tw, htw, hl, hp⟩ := readsSel_selTurns_word T hreaders hr _ l S hS
  have hlen : ((portWordAt ws q ++ WordNode.dualWord (portWordAt ws q)).map X.letterOf).length =
      (portWordAt ws q).length + (portWordAt ws q).length := by
    simp [length_dualWord]
  refine ⟨?_, ?_⟩
  · simp only [LiftedLetters.StrandCompatibleCL]
    rw [htw]
    exact turnDiag_congr (fun k hk => (hp k (by rw [hlen]; exact hk)).symm) hdiag
  · simp only [LiftedLetters.flowCL, htw, Option.getD_some]
    refine ⟨hl, by rw [hB]; simp, fun i a hi _ => ?_⟩
    have hi' := (List.getElem?_eq_some_iff.mp hi).1
    rw [hp i hi', hpos i (by simpa using hi')]

/-- **A cap reading no slots carries its input to the empty word at the lifts.** -/
theorem flowAtL_cap_noSlots {ρ : H} (q : ℕ × Bool) (y t : List (Fin d)) (u : List (Fin R₀.letters))
    (A : SelWord RT) (h0 : turnCoords X letterCup ws (.cap q) = []) :
    FlowAtL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm ρ (.cap q) y t u [] A [] := by
  intro σ _
  refine ⟨?_, ?_⟩
  · simp only [LiftedLetters.StrandCompatibleCL, h0, ↓reduceIte]
  · exact ⟨rfl, rfl, fun i a hi _ => absurd hi (by simp)⟩

end Cup

end SymPlGH.Record.Direct
