module

public import SymPlGH.Bridge.FieldCappedWitnessPivotFold
public import SymPlGH.Bridge.Compact.CompactCandidateWitnessPhysicalPrefix
public import SymPlGH.Bridge.Compact.CompactAcceptedStatePhysicalSemantics
public import SymPlGH.Core.ExactPivotCompactInsert
public import SymPlGH.Core.Finite.FiniteGeneratorFeatureRound
public import SymPlGH.Core.BoundedMonomialMatrixAction
public import SymPlGH.Core.ExactPivotSearch
public import SymPlGH.Bridge.Compact.CompactRawWitnessRowsProgram
public import SymPlGH.Bridge.FieldCompactSampleWeightsProgram

/-!
# Total physical target solver with a supplied unary cap

This standard-TM2 program reads a raw compact accepted state, a
unary witnessed-fold size cap, and a target coordinate row. It
reconstructs the physical witnessed pivot rows, runs the total capped
fold, and compacts repeated sample labels. Its output is the numeric
remainder and the compact coefficient row in retained-sample order.
No semantic promise about the input is needed to construct the
machine; exactness on genuine compact states uses a prefix cap proof.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- An accepted state together with a unary cap and a target row. -/
abbrev RawCompactCappedTargetInput (A K : Type) :=
  RawCompactAcceptedState A K × (ℕ × List K)

/-- The bit encoding of `RawCompactCappedTargetInput A K`. -/
noncomputable def rawCompactCappedTargetInputEncoding
    {A K : Type} (aEncoding : BitEncoding A)
    (fieldEncoding : BitEncoding K) :
    BitEncoding (RawCompactCappedTargetInput A K) :=
  prodBitEncoding
    (rawCompactAcceptedStateEncoding aEncoding fieldEncoding)
    (prodBitEncoding unaryNatBitEncoding
      (listBitEncoding fieldEncoding))

/-- A composable standard-TM2 target reduction and compaction.
The cap is a literal unary input resource. -/
noncomputable def rawCompactCappedTargetSolverProgram
    {d : ℕ} (P : Presentation d)
    {A : Type} [DecidableEq A] [BEq A] [LawfulBEq A]
    (aEncoding : BitEncoding A) :
    Program (RawCompactCappedTargetInput A P.K)
      (List P.K × List P.K)
      (rawCompactCappedTargetInputEncoding aEncoding P.bitEncoding)
      (prodBitEncoding (listBitEncoding P.bitEncoding)
        (listBitEncoding P.bitEncoding)) := by
  let E := P.bitEncoding
  let L := listBitEncoding E
  let W := listBitEncoding (prodBitEncoding aEncoding E)
  let S := prodBitEncoding L W
  let C := cappedWitnessStateEncoding P aEncoding
  let R := cappedWitnessEntryEncoding P aEncoding
  let SampleList := listBitEncoding aEncoding
  let PivotRow := prodBitEncoding natBitEncoding L
  let PivotRows := listBitEncoding PivotRow
  let WeightRows := listBitEncoding W
  let RawTail := prodBitEncoding PivotRows WeightRows
  let Raw := rawCompactAcceptedStateEncoding aEncoding E
  let Tail := prodBitEncoding unaryNatBitEncoding L
  let Input := rawCompactCappedTargetInputEncoding aEncoding E
  let old : Program _ _ Input Raw := projectFirst Raw Tail
  let supplied : Program _ _ Input Tail := projectSecond Raw Tail
  let cap : Program _ _ Input unaryNatBitEncoding :=
    (projectFirst unaryNatBitEncoding L).comp supplied
  let target : Program _ _ Input L :=
    (projectSecond unaryNatBitEncoding L).comp supplied
  let initial : Program _ _ Input S :=
    target.fanout (constant Input W [])
  let rows : Program _ _ Input (listBitEncoding R) :=
    (rawCompactWitnessRowsProgram P aEncoding).comp old
  let folded : Program _ _ Input C :=
    (cappedWitnessPivotFoldProgram P aEncoding).comp
      ((cap.fanout initial).fanout rows)
  let reduced : Program _ _ Input S :=
    (projectSecond unaryNatBitEncoding S).comp folded
  let remainder : Program _ _ Input L :=
    (projectFirst L W).comp reduced
  let weights : Program _ _ Input W :=
    (projectSecond L W).comp reduced
  let samples : Program _ _ Input SampleList :=
    (projectFirst SampleList RawTail).comp old
  let compact : Program _ _ Input L :=
    (fieldCompactSampleWeightsProgram P aEncoding).comp
      (samples.fanout weights)
  exact remainder.fanout compact

end SymPlGH.Bridge
