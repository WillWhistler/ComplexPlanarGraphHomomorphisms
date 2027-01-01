module

public import SymPlGH.Problem.Spectator.SpectatorSlotWriter
public import SymPlGH.Problem.Cyclic.CyclicTaggedEncoding
public import SymPlGH.Problem.TwoSorted.TwoSortedFlaggedPlaneInput
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery

/-!
# Closed spectator recovery on encoded tagged inputs

The original mark rows pay for the spectator spin slots, and the
original edge rows pay for their parity contributions. The same
input can be evaluated with the spectator, or its nonzero scalar can
be removed in the fixed working field.
-/

@[expose] public section

namespace SymPlGH.TwoSorted.CyclicTaggedInput

open SymPlGH.TwoSorted.Spectator
open SymPlGH SymPlGH.Bridge SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open scoped Classical BigOperators

noncomputable section

variable {l r period : ℕ} {P : Presentation l r} {R : ResiduePalette P}

private abbrev B := boolBitEncoding
private abbrev LB := listBitEncoding B
private abbrev N := natBitEncoding
private abbrev Markers := listBitEncoding N
private abbrev ValueBits (P : Presentation l r) := valueBitEncoding P.field.toValueCodecPresentation

end
end SymPlGH.TwoSorted.CyclicTaggedInput
