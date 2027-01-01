module

public import SymPlGH.Problem.BlackBigon.BlackBigonProjectedArcTapes
public import SymPlGH.Problem.BlackBigon.BlackBigonProjectedTrace
public import SymPlGH.Problem.BlackBigon.BlackBigonArchivedValue
public import SymPlGH.Problem.BlackBigon.BlackBigonProjectedFactorCut
public import SymPlGH.Problem.Projected.ProjectedHostFactorTapes
public import SymPlGH.Problem.Terminal.TerminalProjectedStripReads
/-!
# Group a resolved black bigon at its two original flags

The same paid replay consumes its two computed complete arc
tapes. It returns the existing two root handles and the
ordered right-corner sweep visits.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry SymPlGH.TwoSorted.MarkedOwnerCut
open Matrix SymPlGH.Record.SavedHostTree
open scoped BigOperators

abbrev N_blackBigonProjectedReplay := natBitEncoding
abbrev BlackBigonProjectedReplay.Step := fieldedCheckerboardStepBits
open BlackBigonProjectedReplay
abbrev BlackBigonProjectedReplay.Tape := listBitEncoding projectedHostTokenBits
abbrev Raw_blackBigonProjectedReplay := listBitEncoding archivedHostTokenBits
abbrev BlackBigonProjectedReplay.Arcs := prodBitEncoding Raw_blackBigonProjectedReplay Raw_blackBigonProjectedReplay
abbrev BlackBigonProjectedReplay.WordState := prodBitEncoding groupedWordStateBits
  (prodBitEncoding (listBitEncoding N_blackBigonProjectedReplay) (listBitEncoding N_blackBigonProjectedReplay))
abbrev BlackBigonProjectedReplay.Host := prodBitEncoding Step Tape
abbrev Input_blackBigonProjectedReplay := prodBitEncoding WordState Host
abbrev Output_blackBigonProjectedReplay := prodBitEncoding sortedFringeGroupedStateBits (listBitEncoding archivedHostLeafPathBits)

/-- The input of the projected replay. -/
abbrev BlackBigonProjectedReplayInput := (GroupedWordState × (List ℕ × List ℕ)) ×
    (FieldedCheckerboardStep × List ProjectedHostToken)
/-- The output of the projected replay. -/
abbrev BlackBigonProjectedReplayOutput := ((AddressedWord × (ℕ × ℕ)) × List ℕ) × List ArchivedHostLeafPath

/-- The bit encoding of `BlackBigonProjectedReplayInput`. -/
abbrev blackBigonProjectedReplayInputBits : BitEncoding BlackBigonProjectedReplayInput := Input_blackBigonProjectedReplay
/-- The bit encoding of `BlackBigonProjectedReplayOutput`. -/
abbrev blackBigonProjectedReplayOutputBits : BitEncoding BlackBigonProjectedReplayOutput := Output_blackBigonProjectedReplay

/-- The empty replay output. -/
def BlackBigonProjectedReplayOutput.empty : BlackBigonProjectedReplayOutput := ((([],0,0),[]),[])

/-- The grouping reads the two arcs of the supplied
resolved row at the same printed cut. -/
def leftBasedBlackBigonProjectedReplayProgram : Program BlackBigonProjectedReplayInput
    (Option BlackBigonProjectedReplayOutput) Input_blackBigonProjectedReplay (optionBitEncoding Output_blackBigonProjectedReplay) := by
  let patch := projectSecond WordState Host
  let words := projectFirst WordState Host
  let step := (projectFirst Step Tape).comp patch
  let arcs := blackBigonProjectedArcsProgram.comp patch
  let found := (optionIsSome Arcs).comp arcs
  let opened := (optionGetD Arcs ([],[])).comp arcs
  let replay := leftBasedBlackBigonReplayProgram.comp (words.fanout (step.fanout opened))
  let out := optionBitEncoding Output_blackBigonProjectedReplay
  exact (selectByBool out).comp (found.fanout (((optionSome Output_blackBigonProjectedReplay).comp replay).fanout (constant Input_blackBigonProjectedReplay out none)))

attribute [local irreducible] leftBasedBlackBigonReplayProgram blackBigonProjectedArcsProgram

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  {n : ℕ} {words : WordDag ℕ n} {letters : ℕ → PortRow R}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)
  (directory : ℕ → NativeArchivedHostStrip words letters sources one)
  (fringe : (f : ArchivedHostFringe) → NativeHostFringeAt (sources := sources) (one := one)
    (nativeFringeControl L V f.2.1))

attribute [local irreducible] leftBasedBlackBigonProjectedReplayProgram
  blackBigonStepSlotsProgram blackBigonProjectedMarksProgram

end SymPlGH.Record
