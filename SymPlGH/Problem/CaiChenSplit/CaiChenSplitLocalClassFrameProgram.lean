module

public import SymPlGH.Problem.CaiChenSplit.CaiChenSplitLocalRayLabelOracle
public import SymPlGH.Problem.CaiChen.CaiChenOriginalMarginalRayClassFrame

/-!
# One class-frame program on a split-certified source

The generic source program carries the complete physical table,
ambient support frame, type cache, and a class name. The source's
scalar certificate is erased by the input encoding.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- One source-paid physical class-frame program, with scalar
exactness required only at the encoded ray table's own split. -/
noncomputable def originalMarginalRayClassFullFrameProgramAt
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (reset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (ExactOriginalRaySource P L scalar)) d) :
    Program
      (ClassFrameSource (ExactOriginalRaySource P L scalar) d)
      (List (List (Fin d)))
      (classFrameSourceEncoding
        (exactOriginalRaySourceEncoding P L scalar) d)
      (listBitEncoding
        (listBitEncoding (finBitEncoding d))) :=
  classFrameSourceProgram
    (exactOriginalRaySourceEncoding P L scalar)
    d fallback operation
    (fun source => originalMarginalPrefixArity P L
      source.val.val.1)
    (fun source pre => OriginalMarginalRowSupported P L
      source.val.val.1 pre)
    (fun source pre => suppliedRayClassLabel P
      (prodBitEncoding (checkedRawCSPBitEncoding L)
        natBitEncoding)
      (originalMarginalCoordinateRowProgram P L scalar)
      fallback source.val pre)
    (originalMarginalRayLabelOracleAt P L scalar fallback)
    reset

end SymPlGH.Problem.CaiChen
