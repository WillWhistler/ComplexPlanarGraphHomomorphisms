module

public import SymPlGH.Even.Direct.OwnerStartConn

/-!
# The live owners with the starts at the ends their segments leave

Lemmas 14.34 and 14.36.

An owner with cut circles is live with its reads and its starts `nodeMarksOfF` (`live_ownerNodeD`): its start marks are
its carried positions but the returns at its start variables (`recipeStartF`), distinct, reading the letters of their
decorated letters and carrying the unit; every carried variable reaches an output letter or a start variable, and every
leaving output letter of two slots or more an entering output letter or a start variable.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

section Node

variable {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ)
  (segsAt : MacroState → ℕ → List (ℕ × Bool × Bool × ℕ))
  (memOf : MacroState → MacroVertex → ℕ × Bool × Bool × ℕ → AccTerm)
  (tabVOf : MacroState → MacroVertex → ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm))
  (rail : Letter → Bool) (segsOf : MacroState → ℕ → List (ℕ × Bool)) (entOf : MacroState → ℕ × Bool → List Bool)
  (rr : MacroState → ℕ × Bool → ℕ → ℕ) (rdOf : MacroState → ℕ × Bool → List Bool)
  {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (laws : R.Laws)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool) (D : DecoReading R)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))

end Node

end SymPlGH.Record.Direct
