module

public import SymPlGH.Even.Direct.Replay.ReplayLiveStarts

/-!
# The carried positions of the layout of the text

See Section 14. The carried positions of the text layout of a state are those of the
final entries whose strand starts at a variable of the text: the accumulated word (the member times the decorations of
the letter, compiled after the oracle values), the start variable and the piece variable (`layoutFull`). A carried
slot of such an entry at the reading of the starts is a carried position at the assignment (`carries_of_slot`), so
every assignment at which the record does not vanish lies in `Z_*` (`textRecord_eq_zero_of_not_carried`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## The values of the text -/

section Values

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)

end Values

/-! ## The layout -/

section Layout

variable {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ) (capOf : MacroState → ℕ → CExpr R.signature)
  (segsOf : MacroState → ℕ → List (ℕ × Bool)) (entOf : MacroState → ℕ × Bool → List Bool)
  (nodePorts : MacroState → MacroVertex → List (List AccTerm))
  (nodeTurns : MacroState → MacroVertex → List (ℕ × DecoSel R AccTerm))
  (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ))
  (nodeMarks : MacroState → MacroVertex → StartMarks) (decoWord : MacroState → ℕ → AccTerm)

/-- The product of the decorations of a letter, outermost first. -/
def decoProd (dw : ℕ → AccTerm) : List ℕ → AccTerm
  | [] => .one
  | h :: hs => .mul (dw h) (decoProd dw hs)

/-- The decorated letter of a carried entry. -/
def entryLetter (P : DecoProgram) (e : AccTerm × (ℕ × ℕ × Bool) × ℕ) : DecoLetter :=
  (decoWordAt P e.2.1.1 e.2.1.2.2).getD e.2.1.2.1 ((0, false), (0, 0), [])

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (laws : R.Laws)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool) (rrOf : MacroState → ℕ × Bool → ℕ → ℕ)
  (rdOf : MacroState → ℕ × Bool → List Bool)

end Layout

end SymPlGH.Record.Direct
