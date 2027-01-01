module

public import SymPlGH.Bridge.Compact.CompactCappedTargetSolverProgram
public import SymPlGH.Bridge.FieldWitnessPivotStepProgram
public import SymPlGH.Bridge.CoordinateOrderedPivotFoldCorrect
public import SymPlGH.Core.ExactPivotWitnessReduction
public import SymPlGH.Core.ExactPivotCompactBasis
public import SymPlGH.Bridge.FieldCompactSampleWeightsProgram
public import SymPlGH.Core.ExactPivotOptionRelabel
public import SymPlGH.Bridge.Compact.CompactCandidatePrefixPositions
public import SymPlGH.Bridge.FieldPivotRowFoldScalarEnvelope
public import SymPlGH.Core.ExactPivotCompactInsert
public import SymPlGH.Core.Finite.FiniteGeneratorFeatureRound
public import SymPlGH.Core.BoundedMonomialMatrixAction
public import SymPlGH.Core.ExactPivotSearch
public import SymPlGH.Bridge.PositiveWordTestedFeatureSquareSize
public import SymPlGH.Bridge.FixedTargetSelectedWitnessSize
public import SymPlGH.Bridge.TestedFeatureSquarePadding
public import SymPlGH.Bridge.Compact.CompactAcceptedStateAppendProgram
public import SymPlGH.Encoding.List
public import SymPlGH.Bridge.Compact.CompactAcceptedStatePhysicalSemantics
public import SymPlGH.Bridge.Compact.CompactWitnessZeroAwareSize
public import SymPlGH.Bridge.Finite.FinitePivotOrderCompletion
public import SymPlGH.Bridge.Compact.CompactActualPivotFoldPrefix
public import SymPlGH.Bridge.Compact.CompactGeneratedPivotFoldTime
public import SymPlGH.Statement.FieldInverseProgram
public import SymPlGH.Statement.FieldListProductProgram
public import SymPlGH.Statement.FieldListSumProgram
public import SymPlGH.Bridge.Compact.CompactCandidateWitnessPhysicalPrefix
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget

/-!
# Source-paid unary cap for the physical target solver

This total standard-TM2 program reads an explicitly encoded source
packet, a raw compact state, and a target coordinate row. It prints
the unary monomial cap from the *complete* input word, then runs the
capped target solver. The source packet must carry any varying degree
and generator metadata used by the desired height bound. Exactness
on an actual compact basis has an explicit cap-domination premise.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- A source together with an accepted state and a target row. -/
abbrev RawCompactSourceTargetInput (Source A K : Type) :=
  Source × (RawCompactAcceptedState A K × List K)

/-- The bit encoding of `RawCompactSourceTargetInput Source A K`. -/
noncomputable def rawCompactSourceTargetInputEncoding
    {Source A K : Type} (sourceEncoding : BitEncoding Source)
    (aEncoding : BitEncoding A)
    (fieldEncoding : BitEncoding K) :
    BitEncoding (RawCompactSourceTargetInput Source A K) :=
  prodBitEncoding sourceEncoding
    (prodBitEncoding
      (rawCompactAcceptedStateEncoding aEncoding fieldEncoding)
      (listBitEncoding fieldEncoding))

/-- A complete-source-word cap producer composed with exact field
target reduction and duplicate-label compaction. -/
noncomputable def rawCompactTargetWithSourceCapProgram
    {d : ℕ} (P : Presentation d)
    {Source A : Type}
    [DecidableEq A] [BEq A] [LawfulBEq A]
    (sourceEncoding : BitEncoding Source)
    (aEncoding : BitEncoding A)
    (boundConstant exponent : ℕ) :
    Program (RawCompactSourceTargetInput Source A P.K)
      (List P.K × List P.K)
      (rawCompactSourceTargetInputEncoding
        sourceEncoding aEncoding P.bitEncoding)
      (prodBitEncoding (listBitEncoding P.bitEncoding)
        (listBitEncoding P.bitEncoding)) := by
  let E := P.bitEncoding
  let L := listBitEncoding E
  let Raw := rawCompactAcceptedStateEncoding aEncoding E
  let Tail := prodBitEncoding Raw L
  let Input := rawCompactSourceTargetInputEncoding
    sourceEncoding aEncoding E
  let sourceTarget : Program _ _ Input Tail :=
    projectSecond sourceEncoding Tail
  let raw : Program _ _ Input Raw :=
    (projectFirst Raw L).comp sourceTarget
  let target : Program _ _ Input L :=
    (projectSecond Raw L).comp sourceTarget
  let cap : Program _ _ Input unaryNatBitEncoding :=
    physicalMonomialBudget Input boundConstant exponent
  exact (rawCompactCappedTargetSolverProgram P aEncoding).comp
    (raw.fanout (cap.fanout target))

/-- The target program with a source cap computes the capped target. -/
@[simp] theorem rawCompactTargetWithSourceCapProgram_run
    {d : ℕ} (P : Presentation d)
    {Source A : Type}
    [DecidableEq A] [BEq A] [LawfulBEq A]
    (sourceEncoding : BitEncoding Source)
    (aEncoding : BitEncoding A)
    (boundConstant exponent : ℕ)
    (source : Source)
    (raw : RawCompactAcceptedState A P.K)
    (target : List P.K) :
    let Input := rawCompactSourceTargetInputEncoding
      sourceEncoding aEncoding P.bitEncoding
    (rawCompactTargetWithSourceCapProgram P sourceEncoding
      aEncoding boundConstant exponent).run
        (source, (raw, target)) =
      (rawCompactCappedTargetSolverProgram P aEncoding).run
        (raw,
          (boundConstant *
            (Input.size (source, (raw, target)) + 1) ^ exponent,
           target)) := by
  change (rawCompactCappedTargetSolverProgram P aEncoding).run
      (raw,
        ((physicalMonomialBudget
          (rawCompactSourceTargetInputEncoding sourceEncoding
            aEncoding P.bitEncoding)
          boundConstant exponent).run (source, (raw, target)),
         target)) = _
  rw [physicalMonomialBudget_run]

end SymPlGH.Bridge
