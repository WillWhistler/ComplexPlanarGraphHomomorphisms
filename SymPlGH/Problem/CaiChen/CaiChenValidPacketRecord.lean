module

public import SymPlGH.Problem.CaiChen.CaiChenValidPacketStack
public import SymPlGH.Problem.CaiChen.CaiChenHigherClassPacketAt

/-!
# Exact packet contract of one completed record

The physical record printer stores the completed source and the
tagged class entries. The class-family certificate supplies the
packet equation at every prefix of the represented split.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Printing a completed split whose entries form a physical class
family yields the exact packet contract for its record. -/
theorem completedHigherPacketRecordProgram_hasExactRows
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (reset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (ExactOriginalRaySource P L scalar)) d)
    (source : ExactOriginalRaySource P L scalar)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (cache : List (List (List (Fin d))))
    (input : CheckedRawCSP L)
    (index : ℕ)
    (hbase : source.val.val.1 = (input, index))
    (hfamily : IsPhysicalHigherClassEntryFamily
      P (originalSplitMarginal P L source.val.val.1
        source.property.1)
      (originalMarginalHigherPacketAt P L scalar fallback
        source.val source.property.1 source.property.2)
      operation
      ((originalMarginalHigherClassSweepProgramAt
        P L scalar fallback operation reset).run
          (source, ((markers, rows), cache)))) :
    HasExactOriginalMarginalPacketRecordAt P L fallback
      operation input index
      ((completedHigherPacketRecordProgram P L scalar fallback
        operation reset).run
          (source, ((markers, rows), cache))) := by
  rw [completedHigherPacketRecordProgram_run]
  constructor
  · exact hbase
  · intro pre hlength
    let f : Fin (originalMarginalPrefixArity P L
      source.val.val.1) → Fin d :=
      Encoding.Table.entry pre hlength
    have hword : List.ofFn f = pre :=
      Encoding.Table.ofFn_entry pre hlength
    obtain ⟨hzero, hsome⟩ :=
      higherClassNormalizedPacketSelector_exactAt P L scalar
        fallback operation hmalTsev source
        ((originalMarginalHigherClassSweepProgramAt P L
          scalar fallback operation reset).run
            (source, ((markers, rows), cache)))
        hfamily f
    constructor
    · intro hnone child
      rw [hword] at hzero
      exact hzero hnone child
    · intro pivot printed hpresent
      rw [hword] at hsome
      exact hsome pivot printed hpresent

end SymPlGH.Problem.CaiChen
