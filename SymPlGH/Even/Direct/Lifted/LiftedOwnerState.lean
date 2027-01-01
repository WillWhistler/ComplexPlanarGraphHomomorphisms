module

public import SymPlGH.Even.Direct.Lifted.LiftedOwnerFlow

/-!
# A node of the elimination in order at the lifts from its flow

Lemmas 14.34 and 14.37, read at the lifts.

A node is in order at the lifts (`ElimStateOKL`) once its runs, keys and carried variables are in order, its output
has the permutation of its row, its oracle fits at every right lift, and at every right lift, admissible value and
reading of its variables at which its carried positions hold, it carries the empty word to a word agreeing with its
row off the summed letters, the row being off the summed letters (`elimStateOKL_of_flowAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section StateL

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (P : DecoProgram) (mr : MemberReading R₀ RT)
  (Adm : H → CExpr R₀.signature → (ℕ → mr.M) → (ℕ → mr.M) → Prop)
  (wv : H → CExpr R₀.signature → DecoSel R₀ mr.M → SelWord RT)
  (pl : H → ℕ × Bool → mr.Lift) (segs : ℕ → List (ℕ × Bool)) (addr : ℕ → ℕ)
  (Rd : H → (ℕ → mr.M) → CExpr R₀.signature → List (Fin d) → Prop)
  (Cr : H → CExpr R₀.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → mr.M → Prop)
  {ρ : H}
  (sm : Fin R₀.letters → Bool)

/-- **A node is in order at the lifts from its flow** (Lemmas 14.34 and 14.37 at the lifts). -/
theorem elimStateOKL_of_flowAt (row : List (ℕ × Bool)) (x : NodeWG R₀.signature R₀)
    (runs : List.Forall₂ (fun q ms => ms.length = (segs q.1).length) row x.2.1) (keys : KeysOK x)
    (vars : ∀ e ∈ x.2.2.2, e.2.2 < nVars x.1) (hout : outP x.1 = rowPermL outP addr row)
    (fits : ∀ (ρ : H) (leaf fr : ℕ → mr.M), Adm ρ x.1 leaf fr →
      OracleFitsL outP (turnCoords X letterCup ws) (SelAlg.explicit RT) (nodeOL mr outP wv ρ leaf fr x)
        (TurnLettersL T inProgram outP X ws letterCup) ρ x.1 0)
    (U : List (Fin R₀.letters)) (hun : ∀ a ∈ U, sm a = false)
    (H : ∀ (ρ : H) (leaf fr : ℕ → mr.M) (y : List (Fin d)), Adm ρ x.1 leaf fr → Rd ρ leaf x.1 y →
      (∀ e ∈ x.2.2.2, Cr ρ x.1 y e.2.1 e.2.2 (e.1.eval leaf fr)) →
      FlowAtL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm ρ x.1 y
        (oracleTurns hr (SelAlg.explicit RT) (nodeOL mr outP wv ρ leaf fr x) x.1 0) [] U []
        (rowDenL mr P outP addr pl segs ρ row x.2.1 (AccTerm.eval leaf fr))) :
    ElimStateOKL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv pl segs addr Rd
      Cr ρ row x := by
  refine ⟨runs, keys, vars, hout, fits ρ, fun leaf fr y hA hR hC => ?_⟩
  obtain ⟨hcomp, hflow⟩ := H ρ leaf fr y hA hR hC [] ⟨rfl, rfl, fun i a hi _ => absurd hi (by simp)⟩
  exact ⟨hcomp, hflow.length, hflow.posOf_eq sm hun⟩

end StateL

section Turns

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {n : ℕ} {S : CouponSignature n} {d : ℕ}
  (hr : ∀ a, RT.readerCount a ≤ d) (O : ℕ → SelWord RT)

/-- **A tree of readers reads no turns from an oracle empty at its word nodes.** -/
theorem oracleTurns_readTree : ∀ (c : CExpr S) (off : ℕ), IsReadTree c → (∀ k, off ≤ k → O k = []) →
    oracleTurns hr (SelAlg.explicit RT) O c off = []
  | .identity _, off, _, h => by simp [oracleTurns, h off le_rfl, selTurns, SelAlg.explicit]
  | .read _, _, _, _ => rfl
  | .comp f g, off, hc, h => by
      simp only [oracleTurns]
      rw [oracleTurns_readTree f off hc.1 h,
        oracleTurns_readTree g (off + nWord f) hc.2 fun k hk => h k (by omega), List.append_nil]
  | .tensor f g, off, hc, h => by
      simp only [oracleTurns]
      rw [oracleTurns_readTree f off hc.1 h,
        oracleTurns_readTree g (off + nWord f) hc.2 fun k hk => h k (by omega), List.append_nil]

/-- **The reads of a node read no turns** from an oracle empty after the word nodes of the node. -/
theorem oracleTurns_withReads (letter : ℕ × Bool → Fin n) (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ)
    (row : List (ℕ × Bool)) :
    ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr S), (∀ k, wordCount c ≤ k → O k = []) →
      oracleTurns hr (SelAlg.explicit RT) O (withReads letter endOf e0 addr row pieces c) 0 =
        oracleTurns hr (SelAlg.explicit RT) O c 0
  | [], c, _ => rfl
  | st :: pieces, c, h => by
      have hw : withReads letter endOf e0 addr row (st :: pieces) c =
          withReads letter endOf e0 addr row pieces (if readPort endOf st ∈ row then
            .comp c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row) else c) := by
        simp [withReads, List.foldl_cons]
      rw [hw]
      by_cases hm : readPort endOf st ∈ row
      · simp only [hm, ↓reduceIte]
        rw [oracleTurns_withReads letter endOf e0 addr row pieces _ fun k hk => h k (by simp [wordCount] at hk; omega)]
        simp only [oracleTurns]
        have hp : IsReadTree (readPieceOf (S := S) letter endOf st) := by
          unfold readPieceOf; exact isReadTree_readPiece _ _
        rw [oracleTurns_readTree hr O (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row)
          (0 + nWord c) (isReadTree_readLayer e0 addr _ hp row)
          (fun k hk => h k (by rw [← nWord_eq_wordCount]; omega)), List.append_nil]
      · simp only [hm, ↓reduceIte]
        exact oracleTurns_withReads letter endOf e0 addr row pieces c h

end Turns

section Owner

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
  (segsR : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
  (mr : MemberReading R₀ RT) (P : DecoProgram) (pl : H → ℕ × Bool → mr.Lift) (ev : AccTerm → mr.M)
  (y : List (Fin d)) (O : ℕ → SelWord RT)

end Owner

end SymPlGH.Record.Direct
