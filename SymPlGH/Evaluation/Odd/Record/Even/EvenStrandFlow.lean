module

public import SymPlGH.Evaluation.Odd.Record.StrandTurnCoords
public import SymPlGH.Evaluation.Odd.Record.LiftedStrandLive
/-!
# The carried positions of a compressed expression

See Section 13.

The carried positions at the output of a node of a compressed expression (`flowC`), read from the tuple `y` of
the variables of the text and the tuple `t` of the slots of the turns (the reader layers of the read cups and
read caps), both consumed positionally: an occurrence writes the positions of its table, a reader and a reader
layer their slots, a fold the positions of its expansion, a read cup the slots of its reader layer, a read cap
nothing; a composite chains its arms and a tensor product moves the input of its first arm by the list of the
second. At a consistent labelling whose selected labels and turn slots are the tuples, they are the output
selected word of the expansion (`flowC_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.NativeOwner
open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram Forced ForcedR OExpr castTarget castSource Letter
  Word readsOn readsSlots readsPos wordCup wordCap readCup readCap dualLetter portWordAt)
open scoped BigOperators Kronecker
open RecordDatum (trivialLetters_readerCount)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)

section Flow

variable (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool)

open Classical in
/-- **The carried positions at the output of a node** from the tuple of the text and the tuple of the turn
slots. -/
def flowC : CExpr R.signature → List (Fin d) → List (Fin d) → SelWord R → SelWord R
  | .occ k, y, _, σ => couponOut k (topC code (.occ k) y) σ
  | .read a, y, _, _ =>
      match y.head? with
      | some t => if ht : t.val < R.readerCount a then [⟨a, ⟨t.val, ht⟩⟩] else []
      | none => []
  | .select ls, y, _, σ =>
      match readsLabels ls y with
      | some ℓ => outSel couponOut (readsOn ls) ℓ σ
      | none => []
  | .identity _, _, _, σ => σ
  | .cup q, _, t, _ =>
      match readsLabels ((portWordAt ws q ++ WordNode.dualWord (portWordAt ws q)).map X.letterOf) t with
      | some ℓ => outSel couponOut (readsOn _) ℓ []
      | none => []
  | .cap _, _, _, _ => []
  | .table l s t', _, τ, σ =>
      match CExpr.expandVars X ws (.table l s t') with
      | some (⟨_, _, E⟩, _) =>
          match slotLabels (laws := laws) E τ with
          | some ℓ => outSel couponOut E ℓ σ
          | none => σ
      | none => σ
  | .comp f g, y, t, σ =>
      flowC g (y.drop (nVars f)) (t.drop (nTurns X ws letterCup f))
        (flowC f (y.take (nVars f)) (t.take (nTurns X ws letterCup f)) σ)
  | .tensor f g, y, t, σ =>
      flowC f (y.take (nVars f)) (t.take (nTurns X ws letterCup f))
          (SelWord.move (topC code g (y.drop (nVars f))) (σ.take (inLen ws f))) ++
        flowC g (y.drop (nVars f)) (t.drop (nTurns X ws letterCup f)) (σ.drop (inLen ws f))

end Flow

/-! ## The carried positions at the trivial lifts -/

section Trivial

end Trivial

section FlowSpec

variable {X : CompressedExpansion R.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCap : ∀ a : Letter, OExpr R.signature [X.letterOf (dualLetter a), X.letterOf a] []}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}

end FlowSpec

end SymPlGH.Evaluation.Odd.Record
