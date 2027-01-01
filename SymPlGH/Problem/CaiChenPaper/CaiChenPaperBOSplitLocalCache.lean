module

public import SymPlGH.Problem.CaiChenSplit.CaiChenSplitLocalFreshTypeCache
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSplitLocalLabel

/-!
# Split-local physical type cache under paper Block Orthogonality

The fixed-table type search uses only the current marginal's exact
scalar client. Paper BO supplies Type Partition for its costed labels;
the complete table and support frame remain explicit inputs.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Complexity.Structured

/-- The source-paid split-local cache is faithful, successor-closed,
and root-complete under paper BO, for a supplied ray table and
support frame. -/
theorem originalMarginalFreshTypeCacheProgram_at_valid_of_paperBO
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (reset : PhysicalTypeSearchFullState
      (ExactOriginalRaySource P L scalar) d)
    (source : ExactOriginalRaySource P L scalar)
    (hpreserves : PreservesRelation operation
      (OriginalMarginalRowSupported P L
        source.val.val.1))
    (markers : List Unit)
    (hlen : markers.length =
      originalMarginalPrefixArity P L source.val.val.1)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows,
      row.length =
        originalMarginalPrefixArity P L source.val.val.1)
    (hframe : MalTsevFrame
      (OriginalMarginalRowSupported P L
        source.val.val.1)
      (fun tuple => List.ofFn tuple ∈ rows)) :
    let cache :=
      (originalMarginalFreshTypeCacheProgramAt P L scalar
        default operation reset).run
          (source, (markers, rows))
    let support := OriginalMarginalRowSupported P L
      source.val.val.1
    let label := suppliedRayClassLabel P
      (prodBitEncoding (checkedRawCSPBitEncoding L)
        natBitEncoding)
      (originalMarginalCoordinateRowProgram P L scalar)
      default source.val
    IsFaithfulPhysicalTypeCache support label cache ∧
      IsSuccessorClosedTypeList support label
        (physicalKnownTypes cache) ∧
      physicalKnownTypes cache
        ⟨0, Nat.zero_lt_succ
          (originalMarginalPrefixArity P L
            source.val.val.1)⟩ =
        levelTypes support label 0 := by
  exact originalMarginalFreshTypeCacheProgram_at_valid_of_partition
    P L scalar default operation hmalTsev reset source
    hpreserves
    (originalMarginalSuppliedRayLabel_typePartition_at_of_paperBO
      P L hBO scalar default source.val
      source.property.1 source.property.2)
    markers hlen rows hrows hframe

end SymPlGH.Problem.CaiChen
