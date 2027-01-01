module

public import SymPlGH.Even.Direct.Lifted.LiftedRecipeFit

/-!
# The atoms of a recipe fit at the lifts

Lemma 14.37, read at the lifts (Lemma 14.34).

An oracle fits at the lifts an identity, an occurrence and a decoder read beside the identity of its leg when it is
empty at their word nodes (`oracleFitsL_identity`, `oracleFitsL_occExpr`, `oracleFitsL_decoderExpr`); a table of
list `1` with its readers when it is empty at the readers and has at the table as many letters as the table has turn
slots (`oracleFitsL_tableCoupon`); a read cup when its value has the typed letters of the cup at the left lift of its
output (`oracleFitsL_cup`); a read cap when its value is empty and the cap has no turn slots, or it has as many turn
slots as letters and its value has the typed letters of the cap at the left lift of its input (`oracleFitsL_cap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature)
  (ws : WordProgram) (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (O : ℕ → SelWord RT) (ρ : H)

/-- A tree of fresh pieces is a tree of readers. -/
theorem isReadTree_of_freshLayer {c : CExpr R₀.signature} (h : IsFreshLayer c) : IsReadTree c := by
  induction h with
  | id _ => trivial
  | read _ _ => exact ⟨trivial, trivial⟩
  | tensor _ _ ihf ihg => exact ⟨ihf, ihg⟩

/-- **An identity fits an oracle empty at it.** -/
theorem oracleFitsL_identity (q : ℕ × Bool) (off : ℕ) (h : O off = []) :
    OracleFitsL outP (turnCoords X letterCup ws) (SelAlg.explicit RT) O (TurnLettersL T inProgram outP X ws letterCup) ρ
      (.identity q) off :=
  ⟨by show (O off).length = _; rw [h]; rfl, trivial⟩

/-- **An occurrence read at its two sides fits every oracle.** -/
theorem oracleFitsL_occExpr (k : Fin R₀.signature.coupons) (off : ℕ) :
    OracleFitsL outP (turnCoords X letterCup ws) (SelAlg.explicit RT) O (TurnLettersL T inProgram outP X ws letterCup) ρ
      (occExpr k) off :=
  ⟨trivial, trivial, trivial⟩

/-- **A decoder read beside the identity of its leg fits an oracle empty at the identity.** -/
theorem oracleFitsL_decoderExpr (k : Fin R₀.signature.coupons) (r off : ℕ) (h : O off = []) :
    OracleFitsL outP (turnCoords X letterCup ws) (SelAlg.explicit RT) O (TurnLettersL T inProgram outP X ws letterCup) ρ
      (decoderExpr k r) off := by
  refine ⟨trivial, trivial, trivial, ?_⟩
  simp only [nWord, Nat.add_zero]
  exact oracleFitsL_identity T inProgram outP X ws letterCup O _ _ off h

/-- **A table of list `1` with its readers fits an oracle empty at its readers** that has, at the table, as many
letters as the table has turn slots. -/
theorem oracleFitsL_tableCoupon (NT : NodeTables R₀.signature) (l s t : ℕ) (hL : NT.listOne l = true) (off : ℕ)
    (hO : ∀ k, off ≤ k → k < off + wordCount (couponExpr NT ws l s t) → k ≠ off + inWords NT ws l s t → O k = [])
    (htab : (O (off + inWords NT ws l s t)).length =
      (turnCoords X letterCup ws (.table l (s, false) (t, false))).length) :
    OracleFitsL outP (turnCoords X letterCup ws) (SelAlg.explicit RT) O (TurnLettersL T inProgram outP X ws letterCup) ρ
      (couponExpr NT ws l s t) off := by
  have hw : ∀ q, turnCoords X letterCup ws (.identity q) = [] := fun _ => rfl
  have hQ : ∀ (ρ : H) q (σ : SelWord RT), TurnLettersL T inProgram outP X ws letterCup ρ (.identity q) σ :=
    fun _ _ _ => trivial
  have hwc := wordCount_couponExpr_listOne (NT := NT) (ws := ws) (l := l) (s := s) (t := t) hL
  have hT : OracleFitsL outP (turnCoords X letterCup ws) (SelAlg.explicit RT) O
      (TurnLettersL T inProgram outP X ws letterCup) ρ (.table l (s, false) (t, false)) (off + inWords NT ws l s t) :=
    ⟨htab, trivial⟩
  have hTE : OracleFitsL outP (turnCoords X letterCup ws) (SelAlg.explicit RT) O
      (TurnLettersL T inProgram outP X ws letterCup) ρ (tableExpr NT ws l s t) (off + inWords NT ws l s t) := by
    cases hrd : freshReadOf NT ws l s t with
    | none => rw [tableExpr_of_none hrd]; exact hT
    | some r =>
        have hwcT : wordCount (tableExpr NT ws l s t) = 1 + wordCount r := by
          rw [tableExpr_of_some hrd]; simp [wordCount]
        rw [tableExpr_of_some hrd]
        refine ⟨hT, oracleFitsL_readTree outP (SelAlg.explicit RT) O hw hQ ρ r _
          (isReadTree_of_freshLayer (isFreshLayer_freshReadOf hrd)) fun k h1 h2 => ?_⟩
        show O k = []
        have h1' : off + inWords NT ws l s t + 1 ≤ k := by simpa [nWord] using h1
        have h2' : k < off + inWords NT ws l s t + 1 + wordCount r := by
          simpa [nWord, nWord_eq_wordCount] using h2
        exact hO k (by omega) (by omega) (by omega)
  cases hi : inReadOf NT ws l s t with
  | none =>
      rw [couponExpr_of_noIn hL hi]
      rw [inWords_of_none hi, Nat.add_zero] at hTE
      exact hTE
  | some ri =>
      have hiw : inWords NT ws l s t = wordCount ri := by simp [inWords, hi]
      rw [couponExpr_of_in hL hi]
      refine ⟨oracleFitsL_readTree outP (SelAlg.explicit RT) O hw hQ ρ ri off
        (isReadTree_of_freshLayer (isFreshLayer_inReadOf hi)) fun k h1 h2 => ?_, ?_⟩
      · rw [nWord_eq_wordCount] at h2
        show O k = []
        exact hO k h1 (by omega) (by omega)
      · rw [nWord_eq_wordCount, ← hiw]
        exact hTE

/-- **A read cup fits an oracle whose value has the typed letters of the cup at the left lift of its output.** -/
theorem oracleFitsL_cup (q : ℕ × Bool) (off : ℕ)
    (h : SelWord.letters (O off) =
      T.word ((portWordAt ws q ++ WordNode.dualWord (portWordAt ws q)).map X.letterOf) (permLift (outP (.cup q)) ρ)) :
    OracleFitsL outP (turnCoords X letterCup ws) (SelAlg.explicit RT) O (TurnLettersL T inProgram outP X ws letterCup) ρ
      (.cup q) off := by
  refine ⟨?_, h⟩
  have hl := congrArg List.length h
  simp only [SelWord.letters, List.length_map, LiftedLetters.length_word] at hl
  show (O off).length = _
  simp [turnCoords, length_readsSlots, hl]

/-- **A read cap fits an oracle** whose value is empty when the cap has no turn slots, and otherwise the cap has as
many turn slots as letters and the value has the typed letters of the cap at the left lift of its input. -/
theorem oracleFitsL_cap (q : ℕ × Bool) (off : ℕ)
    (h : (turnCoords X letterCup ws (.cap q) = [] ∧ O off = []) ∨
      ((turnCoords X letterCup ws (.cap q)).length = (portWordAt ws q).length + (portWordAt ws q).length ∧
        SelWord.letters (O off) = T.word ((WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf)
          (permLift (inProgram (.cap q)) ρ))) :
    OracleFitsL outP (turnCoords X letterCup ws) (SelAlg.explicit RT) O (TurnLettersL T inProgram outP X ws letterCup) ρ
      (.cap q) off := by
  rcases h with ⟨h0, hO⟩ | ⟨hn, hlet⟩
  · exact ⟨by show (O off).length = _; rw [hO, h0]; rfl, fun hne => absurd h0 hne⟩
  · refine ⟨?_, fun _ => hlet⟩
    have hl := congrArg List.length hlet
    simp only [SelWord.letters, List.length_map, LiftedLetters.length_word, List.length_append] at hl
    show (O off).length = _
    rw [hn, hl]
    simp [WordNode.dualWord]

end SymPlGH.Record.Direct
