module

public import SymPlGH.Problem.Native.NativeHostCornerSweepTape
public import SymPlGH.Problem.BlackBigon.BlackBigonArchivedGroupWords
public import SymPlGH.Problem.Chronological.ChronologicalOriginalCutColours
public import SymPlGH.Problem.Cyclic.CyclicOpenedLeafSlots

/-!
# Base a black-bigon trace at its original left socket

The numerical move can nominate either end. Rebase the two
opened arcs at the left socket using the original flag shore.
The corner sweep then always moves the right corner along
the first arc, and the stable sort orders right before left.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.PermutationSystem
open SymPlGH.Complexity.Structured SymPlGH.CopyPartition SymPlGH.NativeOwner
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry Matrix

section OriginalShores

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev Input := FieldedEvenEdgefulInput R
private abbrev source (x : Input R) := publicBlockFaceMap x.val.val.graph
private abbrev trace (x : Input R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] fieldedEvenCheckerboardTraceProgram blackBigonStepSlotsProgram

end OriginalShores

abbrev N_blackBigonLeftBasedHost := natBitEncoding
abbrev B_blackBigonLeftBasedHost := boolBitEncoding
abbrev BlackBigonLeftBasedHost.Token := FixedRecordInstruction Unit (Option ArchivedHostFringe) ℕ Unit
open BlackBigonLeftBasedHost
abbrev BlackBigonLeftBasedHost.Tokens := listBitEncoding (layeredHostInstructionBits archivedHostFringeBits)
abbrev BlackBigonLeftBasedHost.Arcs := prodBitEncoding Tokens Tokens
abbrev Step_blackBigonLeftBasedHost := fieldedCheckerboardStepBits
abbrev BlackBigonLeftBasedHost.EncodedInput := prodBitEncoding Step_blackBigonLeftBasedHost Arcs

/-- Keep the ordered arc from the left socket to the right
socket first, using the shore of the original printed flag. -/
def blackBigonLeftBasedHostProgram : Program (FieldedCheckerboardStep × (List Token × List Token))
    (List Token × List Token) EncodedInput Arcs := by
  let corner := (projectFirst (prodBitEncoding N_blackBigonLeftBasedHost N_blackBigonLeftBasedHost) (prodBitEncoding N_blackBigonLeftBasedHost N_blackBigonLeftBasedHost)).comp
    (blackBigonStepSlotsProgram.comp (projectFirst Step_blackBigonLeftBasedHost Arcs))
  let first := (projectFirst N_blackBigonLeftBasedHost N_blackBigonLeftBasedHost).comp corner
  let isRight := ((ofFiniteDomain B_blackBigonLeftBasedHost B_blackBigonLeftBasedHost Bool.not).comp parity).comp first
  let arcs := projectSecond Step_blackBigonLeftBasedHost Arcs
  let swapped := ((projectSecond Tokens Tokens).comp arcs).fanout ((projectFirst Tokens Tokens).comp arcs)
  exact (selectByBool Arcs).comp (isRight.fanout (swapped.fanout arcs))

abbrev BlackBigonLeftBasedHost.WordState := prodBitEncoding groupedWordStateBits
  (prodBitEncoding (listBitEncoding N_blackBigonLeftBasedHost) (listBitEncoding N_blackBigonLeftBasedHost))
abbrev BlackBigonLeftBasedHost.Visits := listBitEncoding archivedHostLeafPathBits
abbrev GroupedOutput := prodBitEncoding sortedFringeGroupedStateBits Visits
abbrev ReplayInput := prodBitEncoding WordState EncodedInput

/-- The based arc choice pays for the two grouped words and
the inverse right-corner crossings on that very same input. -/
def leftBasedBlackBigonReplayProgram :
    Program ((GroupedWordState × (List ℕ × List ℕ)) × (FieldedCheckerboardStep × (List Token × List Token)))
      (((AddressedWord × (ℕ × ℕ)) × List ℕ) × List ArchivedHostLeafPath) ReplayInput GroupedOutput := by
  let state := projectFirst WordState EncodedInput
  let arcs := blackBigonLeftBasedHostProgram.comp (projectSecond WordState EncodedInput)
  let grouped := archivedHostGroupedProgram.comp (state.fanout arcs)
  let front := (projectFirst Tokens Tokens).comp arcs
  let visits := cornerSweepTapeProgram.comp ((constant ReplayInput B_blackBigonLeftBasedHost true).fanout front)
  exact grouped.fanout visits

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  {n : ℕ} {words : WordDag ℕ n} {letters : ℕ → PortRow R}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)
  (directory : ℕ → NativeArchivedHostStrip words letters sources one)
  (fringe : (f : ArchivedHostFringe) → NativeHostFringeAt (sources := sources) (one := one)
    (nativeFringeControl L V f.2.1))

end SymPlGH.Record
