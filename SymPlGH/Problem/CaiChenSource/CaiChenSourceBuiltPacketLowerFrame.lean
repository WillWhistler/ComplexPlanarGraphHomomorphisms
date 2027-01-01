module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourceBuiltPacketProvenance
public import SymPlGH.Problem.CaiChen.CaiChenHigherRetainedSourceProgram
public import SymPlGH.Problem.CaiChen.CaiChenPacketRecordLowerPhysicalSource
public import SymPlGH.Problem.CaiChen.CaiChenMarginalClassPreservation

/-!
# Lower support frame from a stored source-built packet

The packet's literal constructor provenance certifies the tagged
class sweep stored in its runtime bytes. Reading that stored packet
with the scalar-independent lower-frame program gives a correct
frame, even though the scalar client itself may vary by suffix.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

set_option maxRecDepth 4096

/-- A direct source-built packet's stored tagged entries produce
the lower support frame. The scalar Program is used only in the
proof of the packet's provenance, not by the lower-frame reader. -/
theorem sourceBuiltPacketRecord_lowerFrame
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (certificate : FiniteTypeStructuralCertificate P L)
    (hfinite : L.FiniteFrameAt (d * d))
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (hcommon : ∀ (n : ℕ)
      (relation : (Fin n → Fin d) → Prop),
      NonplanarPPRelation P L n relation →
        PreservesRelation operation relation)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (scalarConstant exponent : ℕ)
    (houtput : ∀ query :
      OriginalMarginalRowContext P L × Fin d,
      P.bitEncoding.size (scalar.run query) ≤
        scalarConstant *
          ((prodBitEncoding
            (originalMarginalRowContextEncoding P L)
            (finBitEncoding d)).size query + 1) ^ exponent)
    (rayReset : PublicAdaptivePhysicalFullState P L)
    (cacheReset : PhysicalTypeSearchFullState
      (ExactOriginalRaySource P L scalar) d)
    (classReset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (ExactOriginalRaySource P L scalar)) d)
    (source : SplitLocalPhysicalSource P L operation scalar)
    (input : CheckedRawCSP L)
    (rowArity suffix : ℕ)
    (hbase : source.val.1 = (input, suffix))
    (hhigh : ((rowArity + 1) + 1) + suffix =
      input.val.variableCount)
    (hlow : (rowArity + 1) + (suffix + 1) =
      input.val.variableCount) :
    let record :=
      (sourceBuiltCompletedPacketRecordProgramAt P L
        hfinite fallback operation hmalTsev scalar
        scalarConstant exponent houtput rayReset cacheReset
        classReset).run source
    let rows := (packetRecordDescendingFrameProgram P L
      fallback operation).run record
    (∀ row ∈ rows, row.length = rowArity) ∧
    MalTsevFrame
      (fun pre : Fin rowArity → Fin d =>
        nonplanarRowVector
          (input.val.nonplanarMarginal L input.property
            (rowArity + 1) (suffix + 1) hlow)
          pre ≠ 0)
      (fun pre => List.ofFn pre ∈ rows) := by
  let retained := (sourceBuiltHigherRetainedProgramAt P L
    hfinite fallback operation hmalTsev scalar
    scalarConstant exponent houtput rayReset cacheReset).run
      source
  let record := (sourceBuiltCompletedPacketRecordProgramAt
    P L hfinite fallback operation hmalTsev scalar
    scalarConstant exponent houtput rayReset cacheReset
    classReset).run source
  have hrecord : record =
      (completedHigherPacketRecordProgram P L scalar
        fallback operation classReset).run retained := by
    rfl
  have hretainedBase : retained.1.val.val.1 =
      (input, suffix) :=
    (sourceBuiltHigherRetainedProgram_at_base P L hfinite
      fallback operation hmalTsev scalar scalarConstant
      exponent houtput rayReset cacheReset source).trans
        hbase
  have hprefix : originalMarginalPrefixArity P L
      retained.1.val.val.1 = rowArity + 1 := by
    rw [hretainedBase]
    exact originalMarginalPrefixArity_eq_highSplit P L
      input rowArity suffix hhigh
  have hpositive : 0 < originalMarginalPrefixArity P L
      retained.1.val.val.1 := by omega
  have hvalid : IsValidOriginalMarginalPhysicalRecordAt
      P L operation scalar fallback
        (retained.1.val, retained.2) :=
    sourceBuiltHigherRetainedProgram_at_valid P L certificate
      hfinite fallback operation hmalTsev scalar
      scalarConstant exponent houtput rayReset cacheReset
      source
  obtain ⟨hphysical, hcache, hclosed, hroot⟩ := hvalid
  have hphysicalSaved := hphysical
  obtain ⟨_, _, hpreservesSupport, hmarkers, hrows,
    hframe⟩ := hphysical
  have hclass : ∀ classId : Fin d,
      PreservesRelation operation
        (OriginalMarginalRayClassFiber P L scalar fallback
          retained.1.val classId) := by
    intro classId
    exact originalMarginalRayClassFiber_preserves_of_commonOperation
      P L hfinite scalar fallback retained.1.val
      retained.1.property.1 retained.1.property.2
      operation hmalTsev hcommon classId
  have hpreservesLower : PreservesRelation operation
      (fun pre : Fin (rowArity + 1) → Fin d =>
        sumLastRow P
          (input.val.nonplanarMarginal L input.property
            ((rowArity + 1) + 1) suffix hhigh) pre ≠ 0) :=
    originalMarginalSumLast_preserves_of_commonOperation
      P L operation hcommon input rowArity suffix hhigh
  have hrow : ∀ row ∈
      (packetRecordDescendingFrameProgram P L fallback
        operation).run record,
      row.length = rowArity := by
    rw [hrecord]
    intro row hmem
    have h :=
      completedHigherPacketRecordProgram_descendingFrame_row_length
        P L certificate scalar fallback operation hmalTsev
        classReset retained hpositive
        ⟨hphysicalSaved, hcache, hclosed, hroot⟩ hclass
        row hmem
    simpa only [hprefix, Nat.add_sub_cancel_right] using h
  have hsupport : MalTsevFrame
      (fun pre : Fin rowArity → Fin d =>
        nonplanarRowVector
          (input.val.nonplanarMarginal L input.property
            (rowArity + 1) (suffix + 1) hlow) pre ≠ 0)
      (fun pre => List.ofFn pre ∈
        (packetRecordDescendingFrameProgram P L fallback
          operation).run record) := by
    rw [hrecord]
    exact completedHigherPacketRecordProgram_descendingFrame
      P L certificate scalar fallback operation hmalTsev
      classReset retained.1 input rowArity suffix
      hretainedBase hhigh hlow hpreservesLower
      hpreservesSupport retained.2.1.1 hmarkers
      retained.2.1.2 hrows hframe retained.2.2
      hcache hclosed hroot hclass
  exact ⟨hrow, hsupport⟩

/-- The stored packet's descending frame has a uniform row-count
bound in the original checked CSP, independently of the scalar
client used at this split. -/
theorem sourceBuiltPacketRecord_lowerFrame_rows_le_source
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (certificate : FiniteTypeStructuralCertificate P L)
    (hfinite : L.FiniteFrameAt (d * d))
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (hcommon : ∀ (n : ℕ)
      (relation : (Fin n → Fin d) → Prop),
      NonplanarPPRelation P L n relation →
        PreservesRelation operation relation)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (scalarConstant exponent : ℕ)
    (houtput : ∀ query :
      OriginalMarginalRowContext P L × Fin d,
      P.bitEncoding.size (scalar.run query) ≤
        scalarConstant *
          ((prodBitEncoding
            (originalMarginalRowContextEncoding P L)
            (finBitEncoding d)).size query + 1) ^ exponent)
    (rayReset : PublicAdaptivePhysicalFullState P L)
    (cacheReset : PhysicalTypeSearchFullState
      (ExactOriginalRaySource P L scalar) d)
    (classReset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (ExactOriginalRaySource P L scalar)) d)
    (source : SplitLocalPhysicalSource P L operation scalar)
    (input : CheckedRawCSP L) (suffix : ℕ)
    (hbase : source.val.1 = (input, suffix))
    (hpositive : 0 < originalMarginalPrefixArity P L
      source.val.1) :
    ((packetRecordDescendingFrameProgram P L fallback
      operation).run
        ((sourceBuiltCompletedPacketRecordProgramAt P L
          hfinite fallback operation hmalTsev scalar
          scalarConstant exponent houtput rayReset cacheReset
          classReset).run source)).length ≤
      expandedAmbientFrameRowBudget d
        ((checkedRawCSPBitEncoding L).size input) := by
  let retained := (sourceBuiltHigherRetainedProgramAt P L
    hfinite fallback operation hmalTsev scalar
    scalarConstant exponent houtput rayReset cacheReset).run
      source
  have hrecord :
      (sourceBuiltCompletedPacketRecordProgramAt P L
        hfinite fallback operation hmalTsev scalar
        scalarConstant exponent houtput rayReset cacheReset
        classReset).run source =
      (completedHigherPacketRecordProgram P L scalar
        fallback operation classReset).run retained := by
    rfl
  have hretainedBase : retained.1.val.val.1 =
      (input, suffix) :=
    (sourceBuiltHigherRetainedProgram_at_base P L hfinite
      fallback operation hmalTsev scalar scalarConstant
      exponent houtput rayReset cacheReset source).trans
        hbase
  have hpositive' : 0 < originalMarginalPrefixArity P L
      retained.1.val.val.1 := by
    rw [hretainedBase, ← hbase]
    exact hpositive
  have hvalid : IsValidOriginalMarginalPhysicalRecordAt
      P L operation scalar fallback
        (retained.1.val, retained.2) :=
    sourceBuiltHigherRetainedProgram_at_valid P L certificate
      hfinite fallback operation hmalTsev scalar
      scalarConstant exponent houtput rayReset cacheReset
      source
  have hclass : ∀ classId : Fin d,
      PreservesRelation operation
        (OriginalMarginalRayClassFiber P L scalar fallback
          retained.1.val classId) := by
    intro classId
    exact originalMarginalRayClassFiber_preserves_of_commonOperation
      P L hfinite scalar fallback retained.1.val
      retained.1.property.1 retained.1.property.2
      operation hmalTsev hcommon classId
  rw [hrecord]
  have hbound :=
    completedHigherPacketRecordProgram_descendingFrame_rows_le_source
      P L certificate scalar fallback operation hmalTsev
      classReset retained hpositive' hvalid hclass
  rw [hretainedBase] at hbound
  exact hbound

end SymPlGH.Problem.CaiChen
