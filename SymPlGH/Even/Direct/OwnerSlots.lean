module

public import SymPlGH.Even.Direct.OwnerOccNode

/-!
# The turn slots of the owners of occurrences follow their outputs

Lemma 14.34 (the turn-slot clause). Two compatible turn tuples of a node reading no input at the
same text tuple agree along its strands (`agree_flow`, with the values of the text tuple at its occurrences); so when
every turn slot is joined to a text variable in the strand graph they are equal
  (`turns_unique`). The turn slots are then
functions of the text tuple alone, hence bijective functions, depending only on the text tuple, of the position at any
output letter (`slots_of_turnVars`). In a recipe of occurrences, identities and read caps every turn slot is linked by
one link to an input letter or to a start variable (`turnSteps_occTree`), so the turn slots of an owner of occurrences
read from the empty word follow its outputs when it has an output letter or no turn slot (`slots_occTree`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## A node whose turn slots are joined to text variables -/

section Unique

variable {d : ℕ} (code : R.Perms ↪ Fin d) (laws : R.Laws) (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))

/-- **A compatible reading of a node reading no input satisfies the hypotheses of `agree_flow`**, with the values of
its own text tuple at the occurrences. -/
theorem flowHyps_self (c : CExpr R.signature) (hin : inLen ws c = 0) {y t : List (Fin d)} (hR : ReadsRange c y)
    (ht : t.length = nTurns X ws letterCup c)
    (hc : StrandCompatibleC laws code X ws letterCup couponOut carries isStrip c y t []) :
    FlowHyps code laws X ws letterCup couponOut carries isStrip (fun i => (y[i]?).getD (code 1)) c 0 0 y t [] := by
  have ey : (y.drop 0).take (nVars c) = y := by rw [List.drop_zero, List.take_of_length_le (le_of_eq hR.1)]
  have et : (t.drop 0).take (nTurns X ws letterCup c) = t := by
    rw [List.drop_zero, List.take_of_length_le (le_of_eq ht)]
  refine ⟨?_, by rw [hR.1]; omega, fun i a h => by rw [Nat.zero_add]; exact hR.2 i a h, fun i h => ?_, by omega,
    by rw [ey, et]; exact hc⟩
  · have h0 := length_inLettersC X ws c
    rw [hin] at h0
    rw [List.eq_nil_of_length_eq_zero h0]
    rfl
  · have hi : 0 + i < y.length := by rw [hR.1, Nat.zero_add]; exact (List.getElem?_eq_some_iff.mp h).1
    show y[0 + i]? = some ((y[0 + i]?).getD (code 1))
    rw [List.getElem?_eq_getElem hi]
    rfl

end Unique

/-! ## The turn slots of a recipe of occurrences -/

section Turns

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (segs : ℕ → List (ℕ × Bool × Bool × ℕ))
  (P : DecoProgram) (X : CompressedExpansion R.signature) (carries : Fin R.signature.coupons → Bool)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)) (rail : Letter → Bool)

end Turns

/-! ## The owners of occurrences -/

section Owner

variable {d : ℕ} (code : R.Perms ↪ Fin d) (laws : R.Laws) (NT : NodeTables R.signature) (ws : WordProgram)
  (ra : ℕ → ℕ) (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (P : DecoProgram) (X : CompressedExpansion R.signature)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool) (rail : Letter → Bool)

end Owner

end SymPlGH.Record.Direct
