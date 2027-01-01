module

public import SymPlGH.Problem.Checkerboard.CheckerboardReplayState
public import SymPlGH.Problem.OpenFoldedWrappedArcs
public import SymPlGH.Problem.OpenFoldedFanReplay
public import SymPlGH.Complexity.Structured.OptionMapWithRetained

/-!
# Read and clear both folded stem stacks at the numbered cut

The original shared archives select the live host. The same
registry that opens its corners seeds the two successive fans.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.NativeOwner
open SymPlGH.Complexity.Structured SymPlGH.TwoSorted SymPlGH.Record.ProjectedHostCornerContext

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

abbrev N_checkerboardReplayOpenFoldFans := natBitEncoding
abbrev CheckerboardReplayOpenFoldFans.Names := listBitEncoding N_checkerboardReplayOpenFoldFans
open CheckerboardReplayOpenFoldFans
abbrev CheckerboardReplayOpenFoldFans.Step := fieldedCheckerboardStepBits
abbrev Roots_checkerboardReplayOpenFoldFans := rootRosterBits
abbrev CheckerboardReplayOpenFoldFans.Bound := boundHostStateBits
abbrev CheckerboardReplayOpenFoldFans.Storage := hostOccurrenceStorageBits
abbrev Rows_checkerboardReplayOpenFoldFans := listBitEncoding (listBitEncoding projectedHostLocalInstructionBits)
abbrev Raw_checkerboardReplayOpenFoldFans := listBitEncoding (listBitEncoding archivedHostLocalInstructionBits)
abbrev CheckerboardReplayOpenFoldFans.Layouts := liveHostSlotDirectoryBits
abbrev Path_checkerboardReplayOpenFoldFans := decoderStripPathsBits
abbrev CheckerboardReplayOpenFoldFans.Carry := blackBigonStackFanCarryBits
abbrev Word_checkerboardReplayOpenFoldFans := prodBitEncoding addressedWordBits Names
private abbrev Paths := prodBitEncoding Path_checkerboardReplayOpenFoldFans Path_checkerboardReplayOpenFoldFans
abbrev CheckerboardReplayOpenFoldFans.States := prodBitEncoding blackBigonStackFanOuterStateBits blackBigonStackFanOuterStateBits
abbrev CheckerboardReplayOpenFoldFans.Arc := degreeTwoWrappedArcsOutputBits

/-- The output of the open-fold fan reader. -/
abbrev CheckerboardOpenFoldFansOutput :=
  DegreeTwoWrappedArcsOutput × (BlackBigonStackFanOuterState × BlackBigonStackFanOuterState)

abbrev S_checkerboardReplayOpenFoldFans (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) :=
  checkerboardReplayStateBits G k

abbrev Request_checkerboardReplayOpenFoldFans (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) :=
  prodBitEncoding (S_checkerboardReplayOpenFoldFans G k) Step

abbrev CheckerboardReplayOpenFoldFans.Payments (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) :=
  listBitEncoding (checkerboardReplayPaymentBits G k)

abbrev CheckerboardReplayOpenFoldFans.Banks (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) :=
  prodBitEncoding checkerboardReplayHostsBits (prodBitEncoding checkerboardReplayWordsBits (Payments G k))

def enteringBanks : Program (CheckerboardReplayState G k × FieldedCheckerboardStep)
    (CheckerboardReplayHosts × (CheckerboardReplayWords × List (CheckerboardReplayPayment G k)))
    (Request_checkerboardReplayOpenFoldFans G k) (Banks G k) :=
  (projectSecond (prodBitEncoding N_checkerboardReplayOpenFoldFans N_checkerboardReplayOpenFoldFans) (Banks G k)).comp (projectFirst (S_checkerboardReplayOpenFoldFans G k) Step)

def enteringWords : Program (CheckerboardReplayState G k × FieldedCheckerboardStep)
    CheckerboardReplayWords (Request_checkerboardReplayOpenFoldFans G k) checkerboardReplayWordsBits :=
  (projectFirst checkerboardReplayWordsBits (Payments G k)).comp
    ((projectSecond checkerboardReplayHostsBits (prodBitEncoding checkerboardReplayWordsBits (Payments G k))).comp
      (enteringBanks (G := G) (k := k)))

def enteringHosts : Program (CheckerboardReplayState G k × FieldedCheckerboardStep)
    CheckerboardReplayHosts (Request_checkerboardReplayOpenFoldFans G k) checkerboardReplayHostsBits :=
  (projectFirst checkerboardReplayHostsBits (prodBitEncoding checkerboardReplayWordsBits (Payments G k))).comp
    (enteringBanks (G := G) (k := k))

def selectOpenFoldArcs : Program (CheckerboardReplayState G k × FieldedCheckerboardStep)
    (Option DegreeTwoWrappedArcsOutput) (Request_checkerboardReplayOpenFoldFans G k) (optionBitEncoding Arc) := by
  let archives := (projectFirst checkerboardReplayArchivesBits Layouts).comp
    ((projectSecond (prodBitEncoding Roots_checkerboardReplayOpenFoldFans Bound) (prodBitEncoding checkerboardReplayArchivesBits Layouts)).comp
      (enteringHosts (G := G) (k := k)))
  let projected := (projectSecond Raw_checkerboardReplayOpenFoldFans (prodBitEncoding Rows_checkerboardReplayOpenFoldFans Rows_checkerboardReplayOpenFoldFans)).comp archives
  let carry := (projectFirst Carry Path_checkerboardReplayOpenFoldFans).comp (enteringWords (G := G) (k := k))
  let registry := (projectSecond Path_checkerboardReplayOpenFoldFans Names).comp ((projectSecond Word_checkerboardReplayOpenFoldFans (prodBitEncoding Path_checkerboardReplayOpenFoldFans Names)).comp carry)
  let step := projectSecond (S_checkerboardReplayOpenFoldFans G k) Step
  exact foldedWhiteWrappedArcsProgram.comp ((step.fanout projected).fanout registry)

def replayOpenFoldArcs : Program (DegreeTwoWrappedArcsOutput ×
    (CheckerboardReplayState G k × FieldedCheckerboardStep))
        (BlackBigonStackFanOuterState × BlackBigonStackFanOuterState)
    (prodBitEncoding Arc (Request_checkerboardReplayOpenFoldFans G k)) States := by
  let before := projectSecond Arc (Request_checkerboardReplayOpenFoldFans G k)
  let roots := (projectFirst (prodBitEncoding Roots_checkerboardReplayOpenFoldFans Bound)
      (prodBitEncoding checkerboardReplayArchivesBits Layouts)).comp
    ((enteringHosts (G := G) (k := k)).comp before)
  let core := (projectFirst Roots_checkerboardReplayOpenFoldFans Bound).comp roots
  let storage := (projectFirst Storage boundHostRosterBits).comp ((projectSecond Roots_checkerboardReplayOpenFoldFans Bound).comp roots)
  let fringe := (projectFirst rootFringeDirectoryBits (listBitEncoding hostPassageBindingBits)).comp storage
  let next := ((lengthFramedList N_checkerboardReplayOpenFoldFans).comp (projectFirst Names (listBitEncoding boolBitEncoding))).comp fringe
  let clock := ((projectSecond (S_checkerboardReplayOpenFoldFans G k) Step).comp before).fanout (core.fanout next)
  let tapes := prodBitEncoding (listBitEncoding projectedHostTokenBits) (listBitEncoding projectedHostTokenBits)
  let opened := (projectFirst projectedCornerPairOpenOutputBits tapes).comp
    ((projectSecond N_checkerboardReplayOpenFoldFans (prodBitEncoding projectedCornerPairOpenOutputBits tapes)).comp (projectFirst Arc (Request_checkerboardReplayOpenFoldFans G k)))
  let data := (enteringWords (G := G) (k := k)).comp before
  let carry := (projectFirst Carry Path_checkerboardReplayOpenFoldFans).comp data
  let handles := (projectFirst Word_checkerboardReplayOpenFoldFans (prodBitEncoding Path_checkerboardReplayOpenFoldFans Names)).comp carry
  let paths := ((projectFirst Path_checkerboardReplayOpenFoldFans Names).comp ((projectSecond Word_checkerboardReplayOpenFoldFans (prodBitEncoding Path_checkerboardReplayOpenFoldFans Names)).comp carry)).fanout
    ((projectSecond Carry Path_checkerboardReplayOpenFoldFans).comp data)
  exact foldedWhiteOpenFanReplayProgram.comp ((clock.fanout opened).fanout (handles.fanout paths))

set_option maxRecDepth 2700 in
/-- Recover the two original host arcs and replay their open
stacks on the word and path banks of the same entering state. -/
def checkerboardOpenFoldFansProgram : Program (CheckerboardReplayState G k × FieldedCheckerboardStep)
    (Option CheckerboardOpenFoldFansOutput) (Request_checkerboardReplayOpenFoldFans G k) (optionBitEncoding (prodBitEncoding Arc States)) :=
  (mapOptionWithRetained (replayOpenFoldArcs (G := G) (k := k)) (0,([],[],[],[]),[],[])).comp
    ((selectOpenFoldArcs (G := G) (k := k)).fanout (Program.identity (Request_checkerboardReplayOpenFoldFans G k)))

attribute [local irreducible] foldedWhiteWrappedArcsProgram foldedWhiteOpenFanReplayProgram

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev Input := FieldedEvenEdgefulInput R
private abbrev source (x : Input R) := publicBlockFaceMap x.val.val.graph
private abbrev trace (x : Input R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram checkerboardOpenFoldFansProgram
  foldedWhiteStepSlotsProgram foldedWhiteCroppedRootRosterProgram

end SymPlGH.Record
