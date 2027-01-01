module

public import SymPlGH.Even.Direct.Lifted.LiftedEntryTyped
public import SymPlGH.Even.Direct.Lifted.LiftedOwnerState
public import SymPlGH.Even.Direct.Lifted.LiftedCutReturns
public import SymPlGH.Even.Direct.Lifted.LiftedCutCapFlow

/-!
# The oracle at the returns of the cut circles at the lifts

Lemma 14.34, read at the typed datum (Lemmas 14.34 and 14.37).

The oracle of a state read at a right lift reads every read cap of a word by the members from a lift of the dual half
of its word (`wv` at a cap). At the cap of a cut, the turn slot of the dual of the cut letter, in the dual half, holds
the position of the first letter of the dual of the cut segment under its member, read at the lift after the segments
before it (`posOf_den_segSel_reading`). When the dual half is typed from that lift, the entry of the return is typed,
and it reads the same slot at the carried lift `tdCl` (`slot_tdCl_of_typed`). So the oracle holds at the return slot
of every cut the slot of its carried letter at `tdCl` (`passCuts_oracleL`), and at an owner with its reads
(`retOracle_ownerL`, the oracle condition `RetOracleL` of the cut pairs).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section Lifts

variable {L : ExactFieldPresentation} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {Λ : Type}
  (outP : CExpr S → H) (wl : H → CExpr S → Λ)

/-- **The key of the cap of a compiled cap is read at the lift of the cap.** -/
theorem wordLiftAtL_cutCap (letter : ℕ × Bool → Fin n) (A : ℕ) (ρ : H) :
    ∀ ts : List (ℕ × ℕ × ℕ), wordLiftAtL outP wl ρ (cutCap (S := S) letter A ts) (4 * ts.length) =
      wl ρ (.cap (A, false))
  | [] => rfl
  | t :: ts => by
      have hn : wordCount (cutLayer (S := S) (letter (t.2.1, false)) A t) = 4 := rfl
      show wordLiftAtL outP wl ρ (.comp (cutLayer (letter (t.2.1, false)) A t) (cutCap letter A ts)) _ = _
      rw [wordLiftAtL_comp_ge outP wl ρ _ _ (by rw [hn]; simp only [List.length_cons]; omega), hn,
        show 4 * (t :: ts).length - 4 = 4 * ts.length by simp only [List.length_cons]; omega]
      exact wordLiftAtL_cutCap letter A ρ ts

/-- **The reads of a node keep the lifts of the keys of the node.** -/
theorem wordLiftAtL_withReads (letter : ℕ × Bool → Fin n) (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ)
    (row : List (ℕ × Bool)) (ρ : H) :
    ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr S) (k : ℕ), k < wordCount c →
      wordLiftAtL outP wl ρ (withReads letter endOf e0 addr row pieces c) k = wordLiftAtL outP wl ρ c k
  | [], _, _, _ => rfl
  | st :: rest, c, k, hk => by
      by_cases hin : readPort endOf st ∈ row
      · have hW : withReads letter endOf e0 addr row (st :: rest) c = withReads letter endOf e0 addr row rest
            (.comp c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row)) := by
          simp only [withReads, List.foldl_cons, hin, ite_true]
        rw [hW, wordLiftAtL_withReads letter endOf e0 addr row ρ rest _ k (by simp only [wordCount]; omega),
          wordLiftAtL_comp_lt outP wl ρ _ _ hk]
      · have hW : withReads letter endOf e0 addr row (st :: rest) c = withReads letter endOf e0 addr row rest c := by
          simp only [withReads, List.foldl_cons, hin, ite_false]
        rw [hW]
        exact wordLiftAtL_withReads letter endOf e0 addr row ρ rest c k hk

end Lifts

section FitsReads

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  (outP : CExpr S → H) (wp : CExpr S → List ℕ) (A : SelAlg R) (O : ℕ → A.Sel) (Q : H → CExpr S → A.Sel → Prop)

/-- **The oracle fits a node at a lift when it fits the node with its reads.** -/
theorem oracleFitsL_of_withReads (letter : ℕ × Bool → Fin n) (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ)
    (row : List (ℕ × Bool)) (ρ : H) :
    ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr S),
      OracleFitsL outP wp A O Q ρ (withReads letter endOf e0 addr row pieces c) 0 → OracleFitsL outP wp A O Q ρ c 0
  | [], _, h => h
  | st :: rest, c, h => by
      by_cases hin : readPort endOf st ∈ row
      · have hW : withReads letter endOf e0 addr row (st :: rest) c = withReads letter endOf e0 addr row rest
            (.comp c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row)) := by
          simp only [withReads, List.foldl_cons, hin, ite_true]
        rw [hW] at h
        exact (oracleFitsL_of_withReads letter endOf e0 addr row ρ rest _ h).1
      · have hW : withReads letter endOf e0 addr row (st :: rest) c = withReads letter endOf e0 addr row rest c := by
          simp only [withReads, List.foldl_cons, hin, ite_false]
        rw [hW] at h
        exact oracleFitsL_of_withReads letter endOf e0 addr row ρ rest c h

end FitsReads

section TD

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (P : DecoProgram) (κ : ℕ → H) (st : ℕ × ℕ → H × Fin R₀.letters)
  (NT : NodeTables R₀.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm) (outP : CExpr R₀.signature → H)
  (pl : H → ℕ × Bool → H)
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm)) (rail : Letter → Bool)
  (X : CompressedExpansion R₀.signature) (carries : Fin R₀.signature.coupons → Bool)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d)
  (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm) → Prop)
  (wv : H → CExpr R₀.signature → DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H) → SelWord RT)

local notation "𝕄" => RT.Perms ⋊[actHom hτ.act hτ.mul] H
local notation "𝓡" => rdTD T lo tl loT hτ pv D₀ untyped hcount P κ

/-- **The oracle holds at the return slot of every cut of a recipe the slot of its carried letter at `tdCl`**
(Lemma 14.34, as `passCuts_oracle`), when no cut lies on a rail word, the read caps are read by the members from the
lift `pl ρ (A, true)` of the dual half of their word, the reader reads the empty word as empty, and the sides of the
atoms are typed: the slot of the dual of the cut letter holds the position of the dual of the cut segment under its
member, read from a lift typing its port with the twist of the member. -/
theorem passCuts_oracleL [RT.PrincipalReaders] (I : TDInputs T lo tl loT hτ pv D₀ untyped P κ st)
    (hws : ∀ a, (P.word a).map Prod.fst = ws.word a)
    (hcutRail : ∀ w, cutsAt w ≠ [] → railWord rail (portWordAt ws (ra w, false)) = false)
    (hwv : ∀ (lam : H) (a : ℕ) (σ : DecoSel R₀ 𝕄), wv lam (.cap (a, false)) σ = (𝓡).den P (pl lam (a, true)) σ)
    (hlit : ∀ (lam : H) (J : CExpr R₀.signature), wv lam J (.lit []) = [])
    (Q : H → CExpr R₀.signature → SelWord RT → Prop) (ev : AccTerm → 𝕄) :
    ∀ (ρ : H) (r : Recipe) (offW offV offT : ℕ) (ms : List AccTerm) (pre post : List (Fin d))
      (O : ℕ → SelWord RT), pre.length = offT →
      WordsOK NT ws ra cutsAt segs P X carries r → AtomsOK NT ws ra cutsAt segs cw cv tabV rail TableOK r offW offV ms →
      ms.length = (r.segSrc segs ra).length →
      SidesTypedLL T lo tl loT hτ pv D₀ untyped hcount P κ st NT ws ra cutsAt segs cw cv outP pl ev ρ r offW offV ms →
      (∀ k, offW ≤ k → k < offW + wordCount (recipeC NT ws ra cutsAt r) →
        O k = wordLiftAtL outP wv ρ (recipeC NT ws ra cutsAt r) (k - offW)
          ((((passTurns NT ws ra cutsAt segs cw cv tabV rail r offW offV ms).lookup k).getD (.lit [])).map ev)) →
      OracleFitsL outP (turnCoords X letterCup ws) (SelAlg.explicit RT) O Q ρ (recipeC NT ws ra cutsAt r) offW →
      ∀ p ∈ passCuts NT ws ra cutsAt segs cw cv X letterCup r offW offV offT ms,
        ∃ u, (decoWordAt P p.1.2.1.1 p.1.2.1.2.2)[p.1.2.1.2.1]? = some u ∧
          slotVal (pre ++ oracleTurns hr (SelAlg.explicit RT) O (recipeC NT ws ra cutsAt r) offW ++ post) p.2 =
            (((𝓡).sel (tdCl T lo tl loT hτ pv D₀ untyped hcount P κ p.1.2.1 (ev p.1.1) : H) (ev p.1.1) u).2 : ℕ)
  | _, .coupon _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, p, hp => by simp [passCuts] at hp
  | _, .identity _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, p, hp => by simp [passCuts] at hp
  | _, .cup _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, p, hp => by simp [passCuts] at hp
  | ρ, .cap w, offW, offV, offT, ms, pre, post, O, hpre, hW, _, hl, hS, hO, _, p, hp => by
      simp only [passCuts, List.mem_map] at hp
      obtain ⟨ci, hci, rfl⟩ := hp
      dsimp only
      have hget : (cutsAt w)[ci.2]? = some ci.1 := List.mem_zipIdx_iff_getElem?.mp hci
      have hcm : ci.1 ∈ cutsAt w := List.mem_of_getElem? hget
      have hrw := hcutRail w (List.ne_nil_of_mem hcm)
      obtain ⟨hWw, hWc⟩ := hW
      obtain ⟨hk, h1, h2, -, h4⟩ := hWc ci.1 hcm
      have hl' : ms.length = (segs (ra w)).length + (segs (ra w)).length := by
        simpa [Expr.segSrc, dualSegs] using hl
      -- the oracle at the compiled cap is the read cap of its word under the arriving members
      have hwc : wordCount (recipeC NT ws ra cutsAt (.cap w)) = 4 * ((cutsAt w).map Prod.snd).length + 1 :=
        wordCount_cutCap _ _ _
      have hOl : ∀ k, offW ≤ k → k < offW + 4 * ((cutsAt w).map Prod.snd).length → O k = [] := by
        intro k hk1 hk2
        rw [List.length_map] at hk2
        rw [hO k hk1 (by rw [hwc, List.length_map]; omega),
          lookup_passTurns_cap_lt NT ws ra cutsAt segs cw cv tabV rail w offW offV ms hk2]
        exact wordLiftAtL_forall outP wv (Q := fun f => f (.lit []) = []) (fun lam J => hlit lam J) _ _ _
      have hOk : O (offW + 4 * ((cutsAt w).map Prod.snd).length) =
          (𝓡).den P (pl ρ (ra w, true)) ((segSel (dualSegs (segs (ra w)) ++ segs (ra w)) ms).map ev) := by
        rw [hO _ (by omega) (by rw [hwc]; omega), List.length_map, lookup_passTurns_cap, hrw]
        simp only [Bool.false_eq_true, ↓reduceIte, Option.getD_some, Nat.add_sub_cancel_left]
        rw [show recipeC NT ws ra cutsAt (.cap w) = cutCap (readLetterAt NT ws) (ra w) ((cutsAt w).map Prod.snd)
          from rfl, show 4 * (cutsAt w).length = 4 * ((cutsAt w).map Prod.snd).length by rw [List.length_map],
          wordLiftAtL_cutCap, hwv]
        rfl
      have hτ' : oracleTurns hr (SelAlg.explicit RT) O (recipeC NT ws ra cutsAt (.cap w)) offW =
          selTurns hr ((𝓡).den P (pl ρ (ra w, true)) ((segSel (dualSegs (segs (ra w)) ++ segs (ra w)) ms).map ev)) := by
        show oracleTurns hr (SelAlg.explicit RT) O
          (cutCap (readLetterAt NT ws) (ra w) ((cutsAt w).map Prod.snd)) offW = _
        rw [oracleTurns_cutCap hr O (readLetterAt NT ws) (ra w) _ offW hOl]
        show selTurns hr (O (offW + 4 * ((cutsAt w).map Prod.snd).length)) = _
        rw [hOk]
      -- the lengths of the segments of the word and of its dual
      have hcl : P.len ((segs (ra w)).getD ci.1.1 (0, false, false, 0)).1 = 1 := by
        have e : (segDecoWord P [(segs (ra w)).getD ci.1.1 (0, false, false, 0)]).length = 1 := by rw [h2]; exact h4
        simpa [segDecoWord] using e
      have hpre' : (((segs (ra w)).map fun s => P.len s.1).take ci.1.1).sum = (ws.word ci.1.2.1).length := by
        rw [← length_labelled ws P hws ci.1.2.1 _ h1]
        simp [segDecoWord, List.length_flatten, List.map_take, Function.comp_def]
      have hsumL : ((segs (ra w)).map fun s => P.len s.1).sum = (ws.word (ra w)).length := by
        rw [← length_labelled ws P hws (ra w) _ hWw]
        simp [segDecoWord, List.length_flatten, Function.comp_def]
      have htk1 : (((segs (ra w)).map fun s => P.len s.1).take (ci.1.1 + 1)).sum =
          (ws.word ci.1.2.1).length + 1 := by
        rw [List.getD_eq_getElem _ _ hk] at hcl
        rw [List.take_add_one, List.sum_append, List.getElem?_map, List.getElem?_eq_getElem hk, hpre']
        simp [hcl]
      have hs1 := List.sum_take_add_sum_drop ((segs (ra w)).map fun s => P.len s.1) (ci.1.1 + 1)
      have hj : (segs (ra w)).length - 1 - ci.1.1 < (dualSegs (segs (ra w))).length := by
        simp only [dualSegs, List.length_reverse, List.length_map]
        omega
      have hsumD : (((dualSegs (segs (ra w))).map fun s => P.len s.1).take
          ((segs (ra w)).length - 1 - ci.1.1)).sum = (ws.word (ra w)).length - 1 - (ws.word ci.1.2.1).length := by
        have hL : ((dualSegs (segs (ra w))).map fun s => P.len s.1) =
            ((segs (ra w)).map fun s => P.len s.1).reverse := by
          simp [dualSegs, List.map_reverse, Function.comp_def]
        rw [hL, List.take_reverse, List.sum_reverse, List.length_map,
          show (segs (ra w)).length - ((segs (ra w)).length - 1 - ci.1.1) = ci.1.1 + 1 by omega]
        omega
      have hdj : (dualSegs (segs (ra w))).getD ((segs (ra w)).length - 1 - ci.1.1) (0, false, false, 0) =
          (((segs (ra w)).getD ci.1.1 (0, false, false, 0)).1, !((segs (ra w)).getD ci.1.1 (0, false, false, 0)).2.1,
            !((segs (ra w)).getD ci.1.1 (0, false, false, 0)).2.2.1,
            ((segs (ra w)).getD ci.1.1 (0, false, false, 0)).2.2.2) := by
        rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk]
        exact getElem_dualSegs _ _ hk hj
      -- the letter of the dual of the cut segment
      have e2 : decoWordAt P ((segs (ra w)).getD ci.1.1 (0, false, false, 0)).1
          ((segs (ra w)).getD ci.1.1 (0, false, false, 0)).2.1 = P.word ci.1.2.2.1 := by
        rw [← h2]
        simp [segDecoWord]
      obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp (show (decoWordAt P ((segs (ra w)).getD ci.1.1
        (0, false, false, 0)).1 ((segs (ra w)).getD ci.1.1 (0, false, false, 0)).2.1).length = 1 by rw [e2]; exact h4)
      have hdual : decoWordAt P ((segs (ra w)).getD ci.1.1 (0, false, false, 0)).1
          (!((segs (ra w)).getD ci.1.1 (0, false, false, 0)).2.1) = [DecoLetter.dual a] := by
        rw [decoWordAt_not, ha]
        rfl
      refine ⟨DecoLetter.dual a, by rw [hdual]; rfl, ?_⟩
      -- the position in the read cap
      have hLlen : (dualSegs (segs (ra w)) ++ segs (ra w)).length = ms.length := by
        simp [dualSegs, hl']
      have hjL : (segs (ra w)).length - 1 - ci.1.1 < (dualSegs (segs (ra w)) ++ segs (ra w)).length := by
        rw [List.length_append]; omega
      have htakeL : (dualSegs (segs (ra w)) ++ segs (ra w)).take ((segs (ra w)).length - 1 - ci.1.1) =
          (dualSegs (segs (ra w))).take ((segs (ra w)).length - 1 - ci.1.1) :=
        List.take_append_of_le_length (le_of_lt hj)
      have hgetL : (dualSegs (segs (ra w)) ++ segs (ra w)).getD ((segs (ra w)).length - 1 - ci.1.1)
          (0, false, false, 0) = (dualSegs (segs (ra w))).getD ((segs (ra w)).length - 1 - ci.1.1)
            (0, false, false, 0) := List.getD_append _ _ _ _ hj
      have hpos := (𝓡).posOf_den_segSel_reading P ev (pl ρ (ra w, true)) (dualSegs (segs (ra w)) ++ segs (ra w)) ms
        hLlen _ hjL (DecoLetter.dual a) (by rw [hgetL, hdj]; dsimp only; rw [hdual]; rfl)
      rw [List.map_append, List.take_append_of_le_length (by rw [List.length_map]; exact le_of_lt hj), hsumD,
        htakeL] at hpos
      have hmem : ms.getD ((segs (ra w)).length - 1 - ci.1.1) .one =
          (ms.take (segs (ra w)).length).getD ((segs (ra w)).length - 1 - ci.1.1) .one := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega)]
      rw [hmem] at hpos
      -- the length of the read cap
      have hW2 : (segDecoWord P (dualSegs (segs (ra w)) ++ segs (ra w))).length =
          (ws.word (ra w)).length + (ws.word (ra w)).length := by
        rw [segDecoWord_append, segDecoWord_dualSegs, List.length_append, List.length_map, List.length_reverse,
          length_labelled ws P hws (ra w) _ hWw]
      have hDl : ((𝓡).den P (pl ρ (ra w, true)) ((segSel (dualSegs (segs (ra w)) ++ segs (ra w)) ms).map ev)).length =
          (ws.word (ra w)).length + (ws.word (ra w)).length :=
        ((congrArg (fun σ => ((𝓡).den P (pl ρ (ra w, true)) σ).length)
          (segSel_map ev (dualSegs (segs (ra w)) ++ segs (ra w)) ms)).trans
          ((𝓡).length_den_segSel_tags P (pl ρ (ra w, true)) (dualSegs (segs (ra w)) ++ segs (ra w))
            (ms.map ev) (hLlen.trans (List.length_map ..).symm))).trans hW2
      have hm : (ws.word ci.1.2.1).length < (ws.word (ra w)).length := by omega
      rw [List.append_assoc, ← slotVal_drop, List.drop_left' hpre, hτ',
        slotVal_selTurns hr _ post (lt_of_lt_of_eq (by omega) hDl.symm), hpos]
      -- the entry of the return is typed: its slot at its lift is its slot at `tdCl`
      have hmT : (segs (ra w)).length - 1 - ci.1.1 < (ms.take (segs (ra w)).length).length := by
        rw [List.length_take]; omega
      have hT := typesPort_of_segsTyped T lo tl loT hτ pv D₀ untyped hcount P κ st ev _ _ _ hS.1 _ hj hmT
      rw [getElem_dualSegs _ _ hk hj] at hT
      have hsl := slot_tdCl_of_typed T lo tl loT hτ pv D₀ untyped hcount P κ st I
        (((segs (ra w)).getD ci.1.1 (0, false, false, 0)).1, 0, !((segs (ra w)).getD ci.1.1 (0, false, false, 0)).2.1)
        (ev ((ms.take (segs (ra w)).length).getD ((segs (ra w)).length - 1 - ci.1.1) .one))
        ((𝓡).after (pl ρ (ra w, true)) (((segDecoWord P ((dualSegs (segs (ra w))).take
          ((segs (ra w)).length - 1 - ci.1.1))).map Prod.fst).map lo))
        (DecoLetter.dual a) (by dsimp only; rw [hdual]; rfl)
        (by
          simp only [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hmT]
          exact hT)
      simp only [List.take_zero] at hsl
      exact hsl
  | ρ, .comp f g, offW, offV, offT, ms, pre, post, O, hpre, hW, hA, hl, hS, hO, hfit, p, hp => by
      obtain ⟨hWf, hWg, htyped⟩ := hW
      obtain ⟨hAf, hAg⟩ := hA
      have wC : wordCount (recipeC NT ws ra cutsAt (.comp f g)) =
          wordCount (recipeC NT ws ra cutsAt f) + wordCount (recipeC NT ws ra cutsAt g) := rfl
      have hrc : recipeC NT ws ra cutsAt (.comp f g) =
          .comp (recipeC NT ws ra cutsAt f) (recipeC NT ws ra cutsAt g) := rfl
      have kf := passTurns_keys NT ws ra cutsAt segs cw cv tabV rail f offW offV ms
      have kg := passTurns_keys NT ws ra cutsAt segs cw cv tabV rail g
        (offW + wordCount (recipeC NT ws ra cutsAt f))
        (offV + nVars (recipeC NT ws ra cutsAt f)) (memOut NT ws ra cutsAt segs cw cv f offW offV ms)
      have hlg : (memOut NT ws ra cutsAt segs cw cv f offW offV ms).length = (g.segSrc segs ra).length := by
        rw [length_memOut NT ws ra cutsAt segs cw cv tabV rail P X carries _ f offW offV ms hWf hAf hl,
          length_eq_of_key htyped]
      obtain ⟨fitF, fitG⟩ := hfit
      have tlen : (oracleTurns hr (SelAlg.explicit RT) O (recipeC NT ws ra cutsAt f) offW).length =
          nTurns X ws letterCup (recipeC NT ws ra cutsAt f) := by
        rw [length_oracleTurns_of_fitsL (outP := outP) (hr := hr) ρ _ offW fitF]
        exact (length_wordCoords ws _).symm
      have hoT : oracleTurns hr (SelAlg.explicit RT) O (recipeC NT ws ra cutsAt (.comp f g)) offW =
          oracleTurns hr (SelAlg.explicit RT) O (recipeC NT ws ra cutsAt f) offW ++
            oracleTurns hr (SelAlg.explicit RT) O (recipeC NT ws ra cutsAt g)
              (offW + wordCount (recipeC NT ws ra cutsAt f)) := by
        show _ ++ _ = _
        rw [nWord_eq_wordCount]
      rw [nWord_eq_wordCount] at fitG
      simp only [passCuts, List.mem_append] at hp
      rw [hoT]
      rcases hp with hp | hp
      · obtain ⟨u, hu, hv⟩ := passCuts_oracleL I hws hcutRail hwv hlit Q ev ρ f offW offV offT ms pre
          (oracleTurns hr (SelAlg.explicit RT) O (recipeC NT ws ra cutsAt g)
            (offW + wordCount (recipeC NT ws ra cutsAt f)) ++ post) O hpre hWf hAf hl hS.1
          (fun k h1 h2 => by
            rw [hO k h1 (by rw [wC]; omega), hrc, wordLiftAtL_comp_lt outP wv ρ _ _ (by omega)]
            simp only [passTurns]
            rw [lookup_append_left_of _ _ k fun e he => by have := kg e he; omega]) fitF p hp
        exact ⟨u, hu, by simpa only [List.append_assoc] using hv⟩
      · obtain ⟨u, hu, hv⟩ := passCuts_oracleL I hws hcutRail hwv hlit Q ev ρ g _ _ _ _
          (pre ++ oracleTurns hr (SelAlg.explicit RT) O (recipeC NT ws ra cutsAt f) offW) post O
          (by rw [List.length_append, hpre, tlen]) hWg hAg hlg hS.2
          (fun k h1 h2 => by
            rw [hO k (by omega) (by rw [wC]; omega), hrc, wordLiftAtL_comp_ge outP wv ρ _ _ (by omega),
              show k - offW - wordCount (recipeC NT ws ra cutsAt f) =
                k - (offW + wordCount (recipeC NT ws ra cutsAt f)) by omega]
            simp only [passTurns]
            rw [lookup_append_right_of _ _ k fun e he => by have := kf e he; omega]) fitG p hp
        exact ⟨u, hu, by simpa only [List.append_assoc] using hv⟩
  | ρ, .tensor f g, offW, offV, offT, ms, pre, post, O, hpre, hW, hA, hl, hS, hO, hfit, p, hp => by
      obtain ⟨hWf, hWg⟩ := hW
      obtain ⟨hAf, hAg⟩ := hA
      have wC : wordCount (recipeC NT ws ra cutsAt (.tensor f g)) =
          wordCount (recipeC NT ws ra cutsAt f) + wordCount (recipeC NT ws ra cutsAt g) := rfl
      have hrc : recipeC NT ws ra cutsAt (.tensor f g) =
          .tensor (recipeC NT ws ra cutsAt f) (recipeC NT ws ra cutsAt g) := rfl
      have hl' : ms.length = (f.segSrc segs ra).length + (g.segSrc segs ra).length := by
        simpa [Expr.segSrc] using hl
      have kf := passTurns_keys NT ws ra cutsAt segs cw cv tabV rail f offW offV
        (armIn NT ws ra cutsAt segs f g offV ms)
      have kg := passTurns_keys NT ws ra cutsAt segs cw cv tabV rail g
        (offW + wordCount (recipeC NT ws ra cutsAt f))
        (offV + nVars (recipeC NT ws ra cutsAt f)) (ms.drop (f.segSrc segs ra).length)
      have hlf : (armIn NT ws ra cutsAt segs f g offV ms).length = (f.segSrc segs ra).length := by
        simp [armIn]; omega
      have hlg : (ms.drop (f.segSrc segs ra).length).length = (g.segSrc segs ra).length := by
        simp; omega
      obtain ⟨fitF, fitG⟩ := hfit
      have tlen : (oracleTurns hr (SelAlg.explicit RT) O (recipeC NT ws ra cutsAt f) offW).length =
          nTurns X ws letterCup (recipeC NT ws ra cutsAt f) := by
        rw [length_oracleTurns_of_fitsL (outP := outP) (hr := hr) _ _ offW fitF]
        exact (length_wordCoords ws _).symm
      have hoT : oracleTurns hr (SelAlg.explicit RT) O (recipeC NT ws ra cutsAt (.tensor f g)) offW =
          oracleTurns hr (SelAlg.explicit RT) O (recipeC NT ws ra cutsAt f) offW ++
            oracleTurns hr (SelAlg.explicit RT) O (recipeC NT ws ra cutsAt g)
              (offW + wordCount (recipeC NT ws ra cutsAt f)) := by
        show _ ++ _ = _
        rw [nWord_eq_wordCount]
      rw [nWord_eq_wordCount] at fitG
      simp only [passCuts, List.mem_append] at hp
      rw [hoT]
      rcases hp with hp | hp
      · obtain ⟨u, hu, hv⟩ := passCuts_oracleL I hws hcutRail hwv hlit Q ev _ f offW offV offT _ pre
          (oracleTurns hr (SelAlg.explicit RT) O (recipeC NT ws ra cutsAt g)
            (offW + wordCount (recipeC NT ws ra cutsAt f)) ++ post) O hpre hWf hAf hlf hS.1
          (fun k h1 h2 => by
            rw [hO k h1 (by rw [wC]; omega), hrc, wordLiftAtL_tensor_lt outP wv ρ _ _ (by omega)]
            simp only [passTurns]
            rw [lookup_append_left_of _ _ k fun e he => by have := kg e he; omega]) fitF p hp
        exact ⟨u, hu, by simpa only [List.append_assoc] using hv⟩
      · obtain ⟨u, hu, hv⟩ := passCuts_oracleL I hws hcutRail hwv hlit Q ev ρ g _ _ _ _
          (pre ++ oracleTurns hr (SelAlg.explicit RT) O (recipeC NT ws ra cutsAt f) offW) post O
          (by rw [List.length_append, hpre, tlen]) hWg hAg hlg hS.2
          (fun k h1 h2 => by
            rw [hO k (by omega) (by rw [wC]; omega), hrc, wordLiftAtL_tensor_ge outP wv ρ _ _ (by omega),
              show k - offW - wordCount (recipeC NT ws ra cutsAt f) =
                k - (offW + wordCount (recipeC NT ws ra cutsAt f)) by omega]
            simp only [passTurns]
            rw [lookup_append_right_of _ _ k fun e he => by have := kf e he; omega]) fitG p hp
        exact ⟨u, hu, by simpa only [List.append_assoc] using hv⟩

/-- **The oracle of an owner with its reads holds at the slot of the return of every cut circle the slot of its
carried letter at `tdCl`** (Lemma 14.34; the condition `RetOracleL` of the cut pairs at the typed datum), when no cut
lies on a rail word, the read caps are read by the members from the lift of the dual half of their word, the reader
reads the empty word as empty, and at every right lift and admissible values the sides of the atoms of the recipe are
typed and the oracle fits the owner. -/
theorem retOracle_ownerL [RT.PrincipalReaders] (I : TDInputs T lo tl loT hτ pv D₀ untyped P κ st)
    (hws : ∀ a, (P.word a).map Prod.fst = ws.word a)
    (hcutRail : ∀ w, cutsAt w ≠ [] → railWord rail (portWordAt ws (ra w, false)) = false)
    (hwv : ∀ (lam : H) (a : ℕ) (σ : DecoSel R₀ 𝕄), wv lam (.cap (a, false)) σ = (𝓡).den P (pl lam (a, true)) σ)
    (hlit : ∀ (lam : H) (J : CExpr R₀.signature), wv lam J (.lit []) = [])
    (recipe : Recipe) (letter : ℕ × Bool → Fin R₀.letters) (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ)
    (row : List (ℕ × Bool)) (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (x : NodeWG R₀.signature R₀)
    (hx1 : x.1 = withReads letter endOf e0 addr row pieces (recipeC NT ws ra cutsAt recipe))
    (hx2 : x.2.2.1 = passTurns NT ws ra cutsAt segs cw cv tabV rail recipe 0 0 [])
    (hW : WordsOK NT ws ra cutsAt segs P X carries recipe)
    (hA : AtomsOK NT ws ra cutsAt segs cw cv tabV rail TableOK recipe 0 0 [])
    (hsrc : recipe.segSrc segs ra = [])
    (Adm : H → CExpr R₀.signature → (ℕ → 𝕄) → (ℕ → 𝕄) → Prop)
    (hside : ∀ (ρ : H) (leaf fr : ℕ → 𝕄), Adm ρ x.1 leaf fr →
      SidesTypedLL T lo tl loT hτ pv D₀ untyped hcount P κ st NT ws ra cutsAt segs cw cv outP pl
        (AccTerm.eval leaf fr) ρ recipe 0 0 [])
    (Q : H → CExpr R₀.signature → SelWord RT → Prop)
    (hfit : ∀ (ρ : H) (leaf fr : ℕ → 𝕄), Adm ρ x.1 leaf fr →
      OracleFitsL outP (turnCoords X letterCup ws) (SelAlg.explicit RT) (nodeOL 𝓡 outP wv ρ leaf fr x) Q ρ x.1 0) :
    ∀ p ∈ passCuts NT ws ra cutsAt segs cw cv X letterCup recipe 0 0 0 [],
      RetOracleL hr outP P 𝓡 Adm wv (fun _ t g => (tdCl T lo tl loT hτ pv D₀ untyped hcount P κ t g : H)) x p.2
        p.1 := by
  intro p hp ρ leaf fr hAd
  have hkeys : ∀ e ∈ passTurns NT ws ra cutsAt segs cw cv tabV rail recipe 0 0 [],
      e.1 < wordCount (recipeC NT ws ra cutsAt recipe) := fun e he => by
    have := (passTurns_keys NT ws ra cutsAt segs cw cv tabV rail recipe 0 0 [] e he).2
    omega
  have hO : ∀ k, 0 ≤ k → k < 0 + wordCount (recipeC NT ws ra cutsAt recipe) →
      nodeOL 𝓡 outP wv ρ leaf fr x k = wordLiftAtL outP wv ρ (recipeC NT ws ra cutsAt recipe) (k - 0)
        ((((passTurns NT ws ra cutsAt segs cw cv tabV rail recipe 0 0 []).lookup k).getD (.lit [])).map
          (AccTerm.eval leaf fr)) := fun k _ hk => by
    show wordLiftAtL outP wv ρ x.1 k (nodeO leaf fr x k) = _
    rw [hx1, wordLiftAtL_withReads outP wv letter endOf e0 addr row ρ pieces _ k (by omega), Nat.sub_zero]
    simp only [nodeO, hx2]
  have hOn : ∀ k, wordCount (recipeC NT ws ra cutsAt recipe) ≤ k → nodeOL 𝓡 outP wv ρ leaf fr x k = [] := by
    intro k hk
    show wordLiftAtL outP wv ρ x.1 k (nodeO leaf fr x k) = []
    simp only [nodeO, hx2]
    rw [lookup_eq_none_of_keys hkeys hk]
    exact wordLiftAtL_forall outP wv (Q := fun f => f (.lit []) = []) (fun lam J => hlit lam J) _ _ _
  have hfc := oracleFitsL_of_withReads outP (turnCoords X letterCup ws) (SelAlg.explicit RT)
    (nodeOL 𝓡 outP wv ρ leaf fr x) Q letter endOf e0 addr row ρ pieces _ (by rw [← hx1]; exact hfit ρ leaf fr hAd)
  obtain ⟨u, hu, hv⟩ := passCuts_oracleL T lo tl loT hτ pv D₀ untyped hcount P κ st NT ws ra cutsAt segs cw cv outP
    pl tabV rail X carries letterCup hr TableOK wv I hws hcutRail hwv hlit Q (AccTerm.eval leaf fr) ρ recipe 0 0 0 []
    [] [] (nodeOL 𝓡 outP wv ρ leaf fr x) rfl hW hA (by rw [hsrc]; rfl) (hside ρ leaf fr hAd) hO hfc p hp
  refine ⟨u, hu, ?_⟩
  rw [hx1, oracleTurns_withReads hr _ letter endOf e0 addr row pieces _ hOn]
  have hv' := hv.symm
  simp only [List.nil_append, List.append_nil] at hv'
  exact hv'

end TD

end SymPlGH.Record.Direct
