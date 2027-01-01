module

public import SymPlGH.Problem.Chronological.ChronologicalBlackBigonPorts
public import SymPlGH.Problem.Chronological.ChronologicalBigonRoots
public import SymPlGH.Problem.Cyclic.CyclicOpenedLeafSlots

/-!
# Graft the two paid groups at the original black-bigon sockets

The two ends have original flag numbers, which determine their
shores even after core renumbering. The fringe directory appends
one entry for each group in the common word table.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source.MapCode SymPlGH.Complexity.Structured SymPlGH.TwoSorted

abbrev N_blackBigonRootGrafts := natBitEncoding
abbrev Pair_blackBigonRootGrafts := prodBitEncoding N_blackBigonRootGrafts N_blackBigonRootGrafts
abbrev BlackBigonRootGrafts.Step := fieldedCheckerboardStepBits
open BlackBigonRootGrafts
abbrev BlackBigonRootGrafts.Names := listBitEncoding N_blackBigonRootGrafts
abbrev BlackBigonRootGrafts.Grafts := listBitEncoding Pair_blackBigonRootGrafts
abbrev BlackBigonRootGrafts.Slots := listBitEncoding physicalRootPortBits
abbrev BlackBigonRootGrafts.Roots := listBitEncoding Slots
abbrev StepBase := prodBitEncoding Step N_blackBigonRootGrafts

def paidBigonGraft :
    Program ((ℕ × ℕ) × ℕ) (ℕ × ℕ) (prodBitEncoding Pair_blackBigonRootGrafts N_blackBigonRootGrafts) Pair_blackBigonRootGrafts := by
  let flag := projectSecond Pair_blackBigonRootGrafts N_blackBigonRootGrafts
  let numbers := projectFirst Pair_blackBigonRootGrafts N_blackBigonRootGrafts
  let left := (projectFirst N_blackBigonRootGrafts N_blackBigonRootGrafts).comp numbers
  let right := (projectSecond N_blackBigonRootGrafts N_blackBigonRootGrafts).comp numbers
  let shore := (ofFiniteDomain boolBitEncoding boolBitEncoding Bool.not).comp (parity.comp flag)
  exact flag.fanout ((selectByBool N_blackBigonRootGrafts).comp (shore.fanout (right.fanout left)))

/-- The fresh occurrence numbers are the next two entries
of the fringe directory, with the left group first. -/
def blackBigonStepGraftsProgram : Program (FieldedCheckerboardStep × ℕ) (List (ℕ × ℕ)) StepBase Grafts := by
  let step := projectFirst Step N_blackBigonRootGrafts
  let fresh := projectSecond Step N_blackBigonRootGrafts
  let numbers := fresh.fanout (add.comp (fresh.fanout (constant StepBase N_blackBigonRootGrafts 1)))
  let corners := (projectFirst Pair_blackBigonRootGrafts Pair_blackBigonRootGrafts).comp (blackBigonStepSlotsProgram.comp step)
  let one := (projectFirst N_blackBigonRootGrafts N_blackBigonRootGrafts).comp corners
  let two := (projectSecond N_blackBigonRootGrafts N_blackBigonRootGrafts).comp corners
  let graft (d : Program (FieldedCheckerboardStep × ℕ) ℕ StepBase N_blackBigonRootGrafts) := paidBigonGraft.comp (numbers.fanout d)
  exact (consFramedList Pair_blackBigonRootGrafts).comp ((graft one).fanout ((singletonFramedList Pair_blackBigonRootGrafts).comp (graft two)))

/-- The input of the root graft. -/
abbrev BlackBigonRootGraftInput :=
  (FieldedCheckerboardStep × List (List DecoratedRootSlot)) × ((ℕ × ℕ) × List ℕ)

/-- The bit encoding of `BlackBigonRootGraftInput`. -/
abbrev blackBigonRootGraftInputBits : BitEncoding BlackBigonRootGraftInput :=
  prodBitEncoding (prodBitEncoding Step Roots) (prodBitEncoding Pair_blackBigonRootGrafts Names)

/-- Write the successor root rows and save the actual grouped
word addresses at the two newly introduced fringe occurrences. -/
def blackBigonRootGraftProgram :
    Program BlackBigonRootGraftInput (List (List DecoratedRootSlot) × List ℕ)
      blackBigonRootGraftInputBits (prodBitEncoding Roots Names) := by
  let physical := projectFirst (prodBitEncoding Step Roots) (prodBitEncoding Pair_blackBigonRootGrafts Names)
  let stored := projectSecond (prodBitEncoding Step Roots) (prodBitEncoding Pair_blackBigonRootGrafts Names)
  let step := (projectFirst Step Roots).comp physical
  let root := (projectSecond Step Roots).comp physical
  let handles := (projectFirst Pair_blackBigonRootGrafts Names).comp stored
  let saved := (projectSecond Pair_blackBigonRootGrafts Names).comp stored
  let start := (lengthFramedList N_blackBigonRootGrafts).comp saved
  let grafts := blackBigonStepGraftsProgram.comp (step.fanout start)
  let write := bigonStepRootRosterProgram.comp ((step.fanout grafts).fanout root)
  let new := (consFramedList N_blackBigonRootGrafts).comp (((projectFirst N_blackBigonRootGrafts N_blackBigonRootGrafts).comp handles).fanout
    ((singletonFramedList N_blackBigonRootGrafts).comp ((projectSecond N_blackBigonRootGrafts N_blackBigonRootGrafts).comp handles)))
  exact write.fanout ((appendFramedList N_blackBigonRootGrafts).comp (saved.fanout new))

end SymPlGH.Record
