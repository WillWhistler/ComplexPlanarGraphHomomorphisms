module

public import SymPlGH.Problem.DecoratedRootSplice
public import SymPlGH.Problem.Fielded.FieldedDegreeTwoFanClock

/-!
# Write the root rows of the numbered degree-two successor

The selected original flags identify the central root and the
two opposite roots. The centre is read separately at its former
host incidence. The opposite roots splice at their original flags.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

abbrev N_fieldedDegreeTwoRootRoster := natBitEncoding
private abbrev Two := prodBitEncoding N_fieldedDegreeTwoRootRoster N_fieldedDegreeTwoRootRoster
abbrev FieldedDegreeTwoRootRoster.Slot := physicalRootPortBits
open FieldedDegreeTwoRootRoster
abbrev FieldedDegreeTwoRootRoster.Word := listBitEncoding Slot
abbrev FieldedDegreeTwoRootRoster.Words := listBitEncoding Word
abbrev FieldedDegreeTwoRootRoster.Step := fieldedCheckerboardStepBits
abbrev Input_fieldedDegreeTwoRootRoster := prodBitEncoding Step Words

attribute [local irreducible] degreeTwoStepRootCutsProgram degreeTwoStepAnchorProgram

def FieldedDegreeTwoRootRoster.originalFlag : Program ℕ DecoratedRootSlot N_fieldedDegreeTwoRootRoster Slot :=
  (constant N_fieldedDegreeTwoRootRoster boolBitEncoding false).fanout (Program.identity N_fieldedDegreeTwoRootRoster)

/-- Keep the complete central root for the host subtree, together
with the successor root roster in the same original addresses. -/
def degreeTwoStepRootRosterProgram :
    Program (FieldedCheckerboardStep × List (List DecoratedRootSlot))
      (List DecoratedRootSlot × List (List DecoratedRootSlot)) Input_fieldedDegreeTwoRootRoster (prodBitEncoding Word Words) := by
  let step := projectFirst Step Words
  let roots := projectSecond Step Words
  let cut := degreeTwoStepRootCutsProgram.comp step
  let centre := (projectFirst N_fieldedDegreeTwoRootRoster N_fieldedDegreeTwoRootRoster).comp cut
  let opposite := (projectSecond N_fieldedDegreeTwoRootRoster N_fieldedDegreeTwoRootRoster).comp cut
  let incoming := degreeTwoStepAnchorProgram.comp step
  let rootAt (site : Program (FieldedCheckerboardStep × List (List DecoratedRootSlot)) ℕ Input_fieldedDegreeTwoRootRoster N_fieldedDegreeTwoRootRoster) :=
    (rootWordContainingPortProgram Slot).comp ((originalFlag.comp site).fanout roots)
  let splice := degreeTwoDecoratedRootJoinProgram.comp (((rootAt opposite).fanout opposite).fanout
    ((rootAt incoming).fanout incoming))
  let keep := retainedFramedFilter Input_fieldedDegreeTwoRootRoster Word roots (by
    let retained := projectFirst Input_fieldedDegreeTwoRootRoster Word
    let row := projectSecond Input_fieldedDegreeTwoRootRoster Word
    let contains (site : Program (FieldedCheckerboardStep × List (List DecoratedRootSlot)) ℕ Input_fieldedDegreeTwoRootRoster N_fieldedDegreeTwoRootRoster) :=
      (rootWordHasPortProgram Slot).comp ((originalFlag.comp (site.comp retained)).fanout row)
    let touched := orBoolProgram.comp ((contains centre).fanout
      (orBoolProgram.comp ((contains opposite).fanout (contains incoming))))
    exact (ofFiniteDomain boolBitEncoding boolBitEncoding Bool.not).comp touched)
  let new := (singletonFramedList Word).comp splice
  exact (rootAt centre).fanout ((appendFramedList Word).comp (keep.fanout new))

end SymPlGH.Record
