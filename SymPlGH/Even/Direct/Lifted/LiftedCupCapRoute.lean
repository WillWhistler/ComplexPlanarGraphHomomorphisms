module

public import SymPlGH.Even.Direct.Lifted.LiftedOracleBridge
public import SymPlGH.Even.Direct.Elim.ElimSlots
public import SymPlGH.Even.Direct.LetterFitBridge
public import SymPlGH.Even.Direct.RouteCore.RouteCoreSummed
public import SymPlGH.Even.Direct.RailCap

/-!
# The read cups and read caps of the route have their letters at the running lifts of their turn coordinates

Lemmas 14.23 and 14.37, at the typed datum (Lemma 14.34: the lifts of the letters of a
word run along the word from the left lift of the word). At the route a read cup reads its word in one layer of readers
after its genuine cup, and a cap reads its word in one layer of readers before its genuine cap, or reads nothing at a
rail word. The readers read every letter of the word at the lift before the letter (`nodeSlotLifts_readCup`,
`nodeSlotLifts_readCap`), and the left lift of the word is the lift `cupCapLift` of the cup or cap
(`cupCapLift_cup_eq`, `cupCapLift_cap_eq`). So a value whose letters are those read at its turn coordinates
(`NodeLetterFit`) has them at the running lifts of its turn coordinates from that lift (`cupCapFollows_route`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

section Lift

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] (T : LiftedLetters RT R₀.letters H)
  {X : CompressedExpansion R₀.signature} {ws : WordProgram} {outP : CExpr R₀.signature → H}

omit [Group H] in
/-- The port word of a flipped port is the dual of the port word. -/
theorem portWordAt_flip_dual (q : ℕ × Bool) :
    portWordAt ws (q.1, !q.2) = WordNode.dualWord (portWordAt ws q) := by
  have h := portWordAt_not ws (q.1, !q.2)
  simp only [Bool.not_not] at h
  exact h

/-- **The lift of a read cup is the left lift of its output word.** -/
theorem cupCapLift_cup_eq (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c)) (lam : H) (q : ℕ × Bool) :
    cupCapLift outP lam (.cup q) =
      leftLift T.σ ((portWordAt ws q ++ WordNode.dualWord (portWordAt ws q)).map X.letterOf) lam := by
  rw [List.map_append, leftLift_append, ← portWordAt_flip_dual]
  simp only [cupCapLift, hout, outLettersC]
  rfl

/-- **The lift of a read cap is the left lift of its input word.** -/
theorem cupCapLift_cap_eq (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c)) (lam : H) (q : ℕ × Bool) :
    cupCapLift outP lam (.cap q) =
      leftLift T.σ ((WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf) lam := by
  rw [List.map_append, leftLift_append, ← portWordAt_flip_dual]
  simp only [cupCapLift, hout, outLettersC]
  rfl

/-- The lifts before the letters of a word are its running lifts from its left lift. -/
theorem getD_posLifts_run (w : List (Fin R₀.letters)) (lam : H) {i : ℕ} (hi : i < w.length) :
    (posLifts T w lam).getD i 1 = wordPerm T.σ (w.take i) * leftLift T.σ w lam := by
  have h := wordPerm_mul_leftLift_append T.σ (w.take i) (w.drop i) lam
  rw [List.take_append_drop] at h
  rw [getD_posLifts T w lam hi, h]

end Lift

section Route

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] (T : LiftedLetters RT R₀.letters H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram) (P : DecoProgram) (outP : CExpr R₀.signature → H)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (letterCap : ∀ a : Letter, OExpr R₀.signature [X.letterOf (dualLetter a), X.letterOf a] []) (rail : Letter → Bool)

/-- **At the route the read cups and read caps have their letters at the running lifts of their turn coordinates**
(Lemmas 14.23 and 14.34): at a word node whose value carries the letters read at its turn coordinates and has no
repeated reference. -/
theorem cupCapFollows_route (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c))
    (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hcapX : ∀ w, X.cap w = some (wordCapAt X.letterOf letterCap rail w))
    (hcup_r : ∀ a, readSlots (letterCup a) = []) (hcapR : ∀ a, readSlots (letterCap a) = [])
    (turns : List (ℕ × DecoSel R₀ ℕ)) (off : ℕ) (lam : H) (J : CExpr R₀.signature)
    (hlet : NodeLetterFit X ws (turnCoords X letterCup ws) turns P J off)
    (hnd : EvenProg.NoDupRef ((turns.lookup off).getD (.lit []))) :
    CupCapFollows T X.letterOf P X ws (turnCoords X letterCup ws) outP lam J ((turns.lookup off).getD (.lit [])) := by
  cases J with
  | cup q =>
      refine ⟨hnd, fun i hi => ?_⟩
      have hE : CExpr.expandVars X ws (.cup q) =
          some (⟨_, _, readCup X.letterOf letterCup (portWordAt ws q)⟩, []) := by
        simp only [CExpr.expandVars, hcupX, Option.map_some]
      have hL := letters_eq_readLetters hE (turnCoords_eq_readSlots hcupX hcup_r (.cup q) trivial hE) hlet
      have hv : Expr.readLetters (readCup X.letterOf letterCup (portWordAt ws q)) =
          (portWordAt ws q ++ WordNode.dualWord (portWordAt ws q)).map X.letterOf := by
        show Expr.readLetters (wordCup X.letterOf letterCup _) ++ Expr.readLetters (readsOn _) = _
        rw [readLetters_eq_nil (readSlots_wordCup_of hcup_r _), readLetters_readsOn, List.nil_append]
      rw [hL, hv] at hi ⊢
      rw [nodeSlotLifts_readCup T X ws letterCup q (hcupX _) lam, getD_posLifts_run T _ lam hi,
        cupCapLift_cup_eq T hout]
  | cap q =>
      refine ⟨hnd, fun i hi => ?_⟩
      have hE : CExpr.expandVars X ws (.cap q) =
          some (⟨_, _, wordCapAt X.letterOf letterCap rail (portWordAt ws q)⟩, []) := by
        simp only [CExpr.expandVars, hcapX, Option.map_some]
      have hL := letters_eq_readLetters hE (turnCoords_eq_readSlots hcupX hcup_r (.cap q) trivial hE) hlet
      cases hr : railWord rail (portWordAt ws q) with
      | true =>
          rw [hL, wordCapAt_of_railWord hr, readLetters_eq_nil (readSlots_wordCap_of hcapR _)] at hi
          exact absurd hi (Nat.not_lt_zero _)
      | false =>
          have hv : Expr.readLetters (wordCapAt X.letterOf letterCap rail (portWordAt ws q)) =
              (WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf := by
            rw [wordCapAt_of_not_railWord hr]
            show Expr.readLetters (readsOn _) ++ Expr.readLetters (wordCap X.letterOf letterCap _) = _
            rw [readLetters_eq_nil (readSlots_wordCap_of hcapR _), readLetters_readsOn, List.append_nil]
          rw [hL, hv] at hi ⊢
          rw [nodeSlotLifts_readCap T X ws letterCup letterCap q (by rw [hcapX, wordCapAt_of_not_railWord hr])
            (readSlots_wordCap_of hcapR _) lam, getD_posLifts_run T _ lam hi, cupCapLift_cap_eq T hout]
  | _ => trivial

end Route

end SymPlGH.Record.Direct
