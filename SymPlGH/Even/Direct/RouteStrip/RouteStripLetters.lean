module

public import SymPlGH.Even.Direct.LetterFitStripPerms
public import SymPlGH.Even.Direct.Typed.TypedReadFold
public import SymPlGH.Even.Direct.LetterFitEntries

/-!
# The letters and the lifts of the strips of the route

See Lemma 14.37 (the strip reads the far word and the reversed dual word),
Lemma 14.37 (the letter fit), at the lifts of the letters (Lemmas 13.25 and 14.37).

* `readLetters_readFold_good`: the read gate of a word `W` of good letters reads `W` followed by its reversed dual
  word, so with `decoSelLetters_of_nodeLetterFit` the letters of the value of a strip are those;
* `leftLift_readFoldOut`: the output word of the read gate at a leg port does not move the right lift, so the lifts of
  the turn coordinates of a strip run from its right lift.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Strip

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {leg : List (Fin R₀.letters) → Prop} {good : Fin R₀.letters → Prop}
  {lineT : Fin RT.letters → Bool} {far dualL : Fin R₀.letters → Fin R₀.letters}
  {nextPort : Fin R₀.letters → List (Fin R₀.letters) → List (Fin R₀.letters)}
  {gate : ∀ (a : Fin R₀.letters) (Q : List (Fin R₀.letters)),
    OExpr R₀.signature Q ([far a] ++ (nextPort a Q ++ [dualL a]))}

/-- **The read letters of a strip** (Lemma 14.37): the read gate of a word `W` of good letters reads `W` followed by its
reversed dual word. -/
theorem readLetters_readFold_good (laws : TypedGateLaws T leg good lineT far dualL nextPort gate)
    (hgR : ∀ a Q, readSlots (gate a Q) = []) {W : List (Fin R₀.letters)} (hW : ∀ a ∈ W, good a)
    (Q : List (Fin R₀.letters)) :
    Expr.readLetters (readFold far dualL nextPort gate W Q) = W ++ (W.map dualL).reverse := by
  rw [readLetters_readFold far dualL nextPort gate hgR W Q, laws.map_far_good hW]

/-- The inner port of a word at a leg port is the leg port. -/
theorem innerPort_of_leg (laws : TypedGateLaws T leg good lineT far dualL nextPort gate) :
    ∀ (W : List (Fin R₀.letters)) (Q : List (Fin R₀.letters)), leg Q → innerPort nextPort W Q = Q
  | [], _, _ => rfl
  | a :: W, Q, hQ => by
      show innerPort nextPort W (nextPort a Q) = Q
      rw [laws.fix a Q hQ]
      exact innerPort_of_leg laws W Q hQ

/-- **The output word of the read gate of a word of good letters at a leg port does not move the right lift**
(Lemma 14.37): the far word, the leg and the reversed dual word have the permutations `π`, `1`,
`π⁻¹`. -/
theorem leftLift_readFoldOut (laws : TypedGateLaws T leg good lineT far dualL nextPort gate)
    {W : List (Fin R₀.letters)} (hW : ∀ a ∈ W, good a) {Q : List (Fin R₀.letters)} (hQ : leg Q) (ρ : H) :
    leftLift T.σ (W.map far ++ (innerPort nextPort W Q ++ (W.map dualL).reverse)) ρ = ρ := by
  rw [leftLift, wordPerm_append, wordPerm_append, laws.map_far_good hW, innerPort_of_leg T laws W Q hQ,
    laws.perm_leg Q hQ, laws.wordPerm_dualRev W hW, mul_one, inv_mul_cancel, inv_one, one_mul]

end Strip

end SymPlGH.Record.Direct
