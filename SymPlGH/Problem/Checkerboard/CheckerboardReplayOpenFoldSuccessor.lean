module

public import SymPlGH.Problem.Checkerboard.CheckerboardReplayOpenFoldHost
public import SymPlGH.Problem.OpenFoldedProjectedSuccessor

/-!
# Bind the emitted folded host in the same replay state

The saved owner is installed on the retained host row. Its
passage records Y at the original exit. VY remains available
as the separate loop for reading the enclosed tensor.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Complexity.Structured

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

abbrev N_checkerboardReplayOpenFoldSuccessor := natBitEncoding
abbrev CheckerboardReplayOpenFoldSuccessor.Step := fieldedCheckerboardStepBits
open CheckerboardReplayOpenFoldSuccessor
abbrev CheckerboardReplayOpenFoldSuccessor.Raw := listBitEncoding (listBitEncoding archivedHostLocalInstructionBits)
abbrev Rows_checkerboardReplayOpenFoldSuccessor := listBitEncoding (listBitEncoding projectedHostLocalInstructionBits)
abbrev CheckerboardReplayOpenFoldSuccessor.Bounds := boundHostStateBits
abbrev Roots_checkerboardReplayOpenFoldSuccessor := rootRosterBits
abbrev CheckerboardReplayOpenFoldSuccessor.Layouts := liveHostSlotDirectoryBits
abbrev CheckerboardReplayOpenFoldSuccessor.PathState := blackBigonStackFanOuterStateBits
abbrev CheckerboardReplayOpenFoldSuccessor.Arc := degreeTwoWrappedArcsOutputBits
abbrev CheckerboardReplayOpenFoldSuccessor.Tape := listBitEncoding projectedHostTokenBits
abbrev CheckerboardReplayOpenFoldSuccessor.Saved := prodBitEncoding N_checkerboardReplayOpenFoldSuccessor (prodBitEncoding Raw Rows_checkerboardReplayOpenFoldSuccessor)
abbrev CheckerboardReplayOpenFoldSuccessor.ClockResult := prodBitEncoding Arc (prodBitEncoding PathState PathState)
abbrev Prepared_checkerboardReplayOpenFoldSuccessor := prodBitEncoding Saved foldedWhiteLoopWordsBits
abbrev CheckerboardReplayOpenFoldSuccessor.Host := prodBitEncoding ClockResult Prepared_checkerboardReplayOpenFoldSuccessor
abbrev CheckerboardReplayOpenFoldSuccessor.Bound := prodBitEncoding Bounds Rows_checkerboardReplayOpenFoldSuccessor

/-- The output of the open-fold successor. -/
abbrev CheckerboardOpenFoldSuccessorOutput :=
  CheckerboardOpenFoldHostOutput × (BoundHostState × List (List ProjectedHostLocalInstruction))

/-- The bit encoding of `CheckerboardOpenFoldSuccessorOutput`, as pairs of `Host` and `Bound`. -/
abbrev checkerboardOpenFoldSuccessorOutputBits : BitEncoding CheckerboardOpenFoldSuccessorOutput :=
  prodBitEncoding Host Bound

abbrev CheckerboardReplayOpenFoldSuccessor.Payments (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) :=
  listBitEncoding (checkerboardReplayPaymentBits G k)

abbrev Request_checkerboardReplayOpenFoldSuccessor (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) :=
  prodBitEncoding (checkerboardReplayStateBits G k) Step

set_option maxRecDepth 2600 in
def installOpenFoldHostProgram :
    Program (CheckerboardOpenFoldHostOutput × (CheckerboardReplayState G k × FieldedCheckerboardStep))
      (BoundHostState × List (List ProjectedHostLocalInstruction)) (prodBitEncoding Host (Request_checkerboardReplayOpenFoldSuccessor G k)) Bound := by
  let output := projectFirst Host (Request_checkerboardReplayOpenFoldSuccessor G k)
  let arc := (projectFirst Arc (prodBitEncoding PathState PathState)).comp ((projectFirst ClockResult Prepared_checkerboardReplayOpenFoldSuccessor).comp
      output)
  let arcParts := prodBitEncoding projectedCornerPairOpenOutputBits (prodBitEncoding Tape Tape)
  let index := (projectFirst N_checkerboardReplayOpenFoldSuccessor arcParts).comp arc
  let exterior := (projectFirst Tape Tape).comp
    ((projectSecond projectedCornerPairOpenOutputBits (prodBitEncoding Tape Tape)).comp
        ((projectSecond N_checkerboardReplayOpenFoldSuccessor arcParts).comp arc))
  let prepared := (projectSecond ClockResult Prepared_checkerboardReplayOpenFoldSuccessor).comp output
  let owner := ((projectFirst N_checkerboardReplayOpenFoldSuccessor (prodBitEncoding Raw Rows_checkerboardReplayOpenFoldSuccessor)).comp
      (projectFirst Saved foldedWhiteLoopWordsBits)).comp prepared
  let words := (projectSecond Saved foldedWhiteLoopWordsBits).comp prepared
  let handles := (projectSecond addressedWordBits (prodBitEncoding N_checkerboardReplayOpenFoldSuccessor (prodBitEncoding N_checkerboardReplayOpenFoldSuccessor N_checkerboardReplayOpenFoldSuccessor))).comp words
  let saved := (projectFirst N_checkerboardReplayOpenFoldSuccessor N_checkerboardReplayOpenFoldSuccessor).comp ((projectSecond N_checkerboardReplayOpenFoldSuccessor (prodBitEncoding N_checkerboardReplayOpenFoldSuccessor N_checkerboardReplayOpenFoldSuccessor)).comp handles)
  let request := projectSecond Host (Request_checkerboardReplayOpenFoldSuccessor G k)
  let step := (projectSecond (checkerboardReplayStateBits G k) Step).comp request
  let data := prodBitEncoding checkerboardReplayHostsBits (prodBitEncoding checkerboardReplayWordsBits (Payments G k))
  let view := (projectSecond (prodBitEncoding N_checkerboardReplayOpenFoldSuccessor N_checkerboardReplayOpenFoldSuccessor) data).comp ((projectFirst (checkerboardReplayStateBits G k)
      Step).comp request)
  let hosts := (projectFirst checkerboardReplayHostsBits
      (prodBitEncoding checkerboardReplayWordsBits (Payments G k))).comp view
  let bound := (projectSecond Roots_checkerboardReplayOpenFoldSuccessor Bounds).comp
    ((projectFirst (prodBitEncoding Roots_checkerboardReplayOpenFoldSuccessor Bounds) (prodBitEncoding checkerboardReplayArchivesBits Layouts)).comp hosts)
  let archive := (projectFirst checkerboardReplayArchivesBits Layouts).comp
    ((projectSecond (prodBitEncoding Roots_checkerboardReplayOpenFoldSuccessor Bounds) (prodBitEncoding checkerboardReplayArchivesBits Layouts)).comp hosts)
  let live := (projectSecond Rows_checkerboardReplayOpenFoldSuccessor Rows_checkerboardReplayOpenFoldSuccessor).comp ((projectSecond Raw (prodBitEncoding Rows_checkerboardReplayOpenFoldSuccessor Rows_checkerboardReplayOpenFoldSuccessor)).comp archive)
  let action := step.fanout (index.fanout ((owner.fanout saved).fanout exterior))
  exact foldedWhiteProjectedSuccessorProgram.comp (action.fanout (bound.fanout live))

set_option maxRecDepth 2600 in
/-- The projected successor consumes the same saved output as
the loop writer, keeping its original live row index. -/
def checkerboardOpenFoldSuccessorProgram :
    Program (CheckerboardReplayState G k × FieldedCheckerboardStep)
      (Option CheckerboardOpenFoldSuccessorOutput) (Request_checkerboardReplayOpenFoldSuccessor G k) (optionBitEncoding (prodBitEncoding Host Bound)) :=
  (mapOptionWithRetained (installOpenFoldHostProgram (G := G) (k := k))
    (((0,([],[],[],[]),[],[]),default,default),(0,[],[]),[],0,0,0)).comp
    ((checkerboardOpenFoldHostProgram (G := G) (k := k)).fanout (Program.identity (Request_checkerboardReplayOpenFoldSuccessor G k)))

attribute [local irreducible] checkerboardOpenFoldHostProgram foldedWhiteProjectedSuccessorProgram

end SymPlGH.Record
