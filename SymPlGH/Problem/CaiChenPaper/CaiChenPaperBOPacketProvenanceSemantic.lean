module

public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOPacketProvenance
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOPacketExactRows
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOClassPreservation

/-!
# Exact rows and physical validity from paper-BO provenance

One language-wide Mal'tsev operation supplies class preservation for
every source-built packet. The stored bytes then satisfy the exact
packet equations at their indicated split.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Complexity.Structured

/-- A source-built packet record under block orthogonality has exact rows. -/
theorem isPaperBOSourceBuiltPacketRecordAt_hasExactRows
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (hcommon : ∀ (n : ℕ)
      (relation : (Fin n → Fin d) → Prop),
      NonplanarPPRelation P L n relation →
        PreservesRelation operation relation)
    (input : CheckedRawCSP L) (index : ℕ)
    (record : OriginalMarginalPacketRecord P L)
    (hrecord : IsPaperBOSourceBuiltPacketRecordAt P L hBO
      fallback operation hmalTsev input index record)
    (hpositive : 0 < originalMarginalPrefixArity P L
      (input, index)) :
    HasExactOriginalMarginalPacketRecordAt P L fallback
      operation input index record := by
  obtain ⟨scalar, scalarConstant, exponent, houtput,
    rayReset, cacheReset, classReset, source, hbase,
    rfl⟩ := hrecord
  let table :=
    (certifiedPhysicalRayTableSourceProgramAtOfPaperBO
      P L hBO fallback operation hmalTsev scalar
      scalarConstant exponent houtput rayReset).run source
  have hpositiveSource : 0 < originalMarginalPrefixArity
      P L source.val.1 := by
    rw [hbase]
    exact hpositive
  have hclass : ∀ classId : Fin d,
      PreservesRelation operation
        (OriginalMarginalRayClassFiber P L scalar fallback
          table.val classId) := by
    intro classId
    exact originalMarginalRayClassFiber_preserves_of_commonOperation_of_paperBO
      P L hBO scalar fallback table.val
        table.property.1 table.property.2 operation
        hmalTsev hcommon classId
  exact sourceBuiltCompletedPacketRecordProgram_at_hasExactRows_of_paperBO
    P L hBO fallback operation hmalTsev scalar
      scalarConstant exponent houtput rayReset cacheReset
      classReset source hpositiveSource hclass input index hbase

end SymPlGH.Problem.CaiChen
