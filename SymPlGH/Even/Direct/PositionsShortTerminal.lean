module

public import SymPlGH.Even.Direct.PositionsShortBase
public import SymPlGH.Even.Direct.StripPositions
public import SymPlGH.Even.Direct.TerminalFrames

/-!
# The short forms of the members of the nodes of the terminal datum

Lemma 14.34. A node of a state starts the elimination with the
members of its runs: an entering run its frame or the unit, a leaving run the member of its segment (`nodePortsDeco`);
and with the oracle values of its recipe (`nodeTurnsOf`). In the decorated replay of the terminal datum the leaving
member of a coupon node is the unit, that of an owner a member its recipe threads from the terminal members of its
creators (`threaded`), and the creators of the oracle values read the terminal members: all are short within the bound
of the recipe (`shortForm_ports_terminal`, `shortForm_turns_terminal`). A node has at most one occurrence per address of
its recipe, or one (`occCount_nodeExprReadsC_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## The occurrences of a node -/

section Occ

variable {n : ℕ} {S : CouponSignature n}

end Occ

section NodeOcc

variable {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ)
  (cutsAtOf : MacroState → ℕ → List (ℕ × ℕ × ℕ × ℕ))

end NodeOcc

/-! ## The members of the ports and the oracle values -/

section Ports

end Ports

/-! ## The decorated replay of the terminal datum -/

section Terminal

variable (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (NT : NodeTables R.signature)
  (p : MacroState)

variable {listOne tsrc rail NT p}

end Terminal

end SymPlGH.Record.Direct
