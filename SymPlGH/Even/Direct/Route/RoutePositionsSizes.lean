module

public import SymPlGH.Even.Direct.PositionsShortTerminal
public import SymPlGH.Even.Direct.PositionsFarSizes
public import SymPlGH.Even.Direct.Core.CoreRayProgram

/-!
# The sizes of the members of the far words, and the position theorem at the route

Section 14 step 414. In the decorated replay of a
state, ranked as the passages of its strands rank its segments, every member of every oracle value of the compiled
expression has a representative free of frames within the bound of the elimination (`decoFinalW_members_short`): short
members at the start, at most as many elimination steps as ribbons, the ports and the occurrences counted. For the
terminal datum the start is short within the bound of the recipes, and all counts are bounded by the total `W` of the
lengths of the words of the owners and the number `k` of ribbons: the members have representatives within
`memberBound W k`, a polynomial of degree four (`decoFinalW_terminal_short`). At the route both are at most the length
of the labelled program, so the far lengths and the members are bounded by `3000 N^4`, and the position theorem holds
(`routePositions`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-! ## Lists -/

/-- A pair found by a lookup lies in the list. -/
alias pair_mem_of_lookup := SymPlGH.Record.Direct.CoreProg.mem_of_lookup_eq_some

section Bounds

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## The bound -/

end Bounds

/-! ## The members of the oracle values of the decorated replay -/

section Deco

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)

end Deco

/-! ## The counts of the terminal datum -/

section Counts

end Counts

section Terminal

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (T : ReplayTable K) (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ)
  (coreOf : ℕ → Option CoreKind) (rail' : Letter → Bool)
  (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (NT : NodeTables R.signature)
  (p : MacroState)

end Terminal

/-! ## The route -/

section Route

end Route

end SymPlGH.Record.Direct
