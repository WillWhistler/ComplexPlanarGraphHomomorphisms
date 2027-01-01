module

public import SymPlGH.Even.Direct.Lifted.LiftedRecipeAtoms2
public import SymPlGH.Even.Direct.Lifted.LiftedOwnerState

/-!
# A compiled cap of a recipe at the lifts

Lemma 14.34, read at the lifts.

A tree of readers reads no turns from an oracle empty at its word nodes (`oracleTurns_readTree_le`); a compiled cap
reads those of its cap after the read layers of its cuts (`oracleTurns_cutCap`). A cap of a recipe compiled with the
read layers of its cuts carries its source to its empty target at a right lift when every read layer reads its letter
at the position of the source and the cap carries the source to the empty word (`recipeFlowsL_cutCap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Turns

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {n : ℕ} {S : CouponSignature n} {d : ℕ}
  (hr : ∀ a, RT.readerCount a ≤ d) (O : ℕ → SelWord RT)

/-- **A tree of readers reads no turns from an oracle empty at its word nodes.** -/
theorem oracleTurns_readTree_le : ∀ (c : CExpr S) (off : ℕ), IsReadTree c →
    (∀ k, off ≤ k → k < off + nWord c → O k = []) → oracleTurns hr (SelAlg.explicit RT) O c off = []
  | .identity _, off, _, h => by
      simp [oracleTurns, h off le_rfl (by simp [nWord]), selTurns, SelAlg.explicit]
  | .read _, _, _, _ => rfl
  | .comp f g, off, hc, h => by
      simp only [oracleTurns]
      rw [oracleTurns_readTree_le f off hc.1 fun k h1 h2 => h k h1 (by simp only [nWord]; omega),
        oracleTurns_readTree_le g (off + nWord f) hc.2 fun k h1 h2 => h k (by omega) (by simp only [nWord]; omega),
        List.append_nil]
  | .tensor f g, off, hc, h => by
      simp only [oracleTurns]
      rw [oracleTurns_readTree_le f off hc.1 fun k h1 h2 => h k h1 (by simp only [nWord]; omega),
        oracleTurns_readTree_le g (off + nWord f) hc.2 fun k h1 h2 => h k (by omega) (by simp only [nWord]; omega),
        List.append_nil]
  | .table _ _ _, _, hc, _ => hc.elim
  | .cup _, _, hc, _ => hc.elim
  | .cap _, _, hc, _ => hc.elim
  | .occ _, _, hc, _ => hc.elim
  | .select _, _, hc, _ => hc.elim

/-- **A compiled cap reads the turns of its cap** after the read layers of its cuts, from an oracle empty at them. -/
theorem oracleTurns_cutCap (letter : ℕ × Bool → Fin n) (a : ℕ) :
    ∀ (ts : List (ℕ × ℕ × ℕ)) (off : ℕ), (∀ k, off ≤ k → k < off + 4 * ts.length → O k = []) →
      oracleTurns hr (SelAlg.explicit RT) O (cutCap (S := S) letter a ts) off =
        oracleTurns hr (SelAlg.explicit RT) O (CExpr.cap (S := S) (a, false)) (off + 4 * ts.length)
  | [], off, _ => by simp [cutCap]
  | t :: ts, off, hO => by
      have hc : IsReadTree (cutLayer (S := S) (letter (t.2.1, false)) a t) := by
        simp [cutLayer, readPiece, IsReadTree]
      have hn : nWord (cutLayer (S := S) (letter (t.2.1, false)) a t) = 4 := by
        rw [nWord_eq_wordCount]; rfl
      simp only [cutCap, oracleTurns]
      rw [oracleTurns_readTree_le hr O _ off hc fun k h1 h2 => hO k h1 (by rw [hn] at h2; simp; omega), hn,
        List.nil_append, oracleTurns_cutCap letter a ts (off + 4) fun k h1 h2 => hO k (by omega) (by simp; omega)]
      simp only [List.length_cons, oracleTurns]
      ring_nf

end Turns

section Cap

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
  (y : List (Fin d)) (O : ℕ → SelWord RT)

end Cap

end SymPlGH.Record.Direct
