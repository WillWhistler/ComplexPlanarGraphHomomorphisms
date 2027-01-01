module

public import SymPlGH.Problem.CaiChenClass.CaiChenClassFrameSourceSemantic
public import SymPlGH.Problem.CaiChen.CaiChenOriginalMarginalPermutation
public import SymPlGH.Problem.CaiChen.CaiChenRayLabelFiberPreservation

/-!
# Complete frames of original-marginal ray classes

A fixed exact presentation, physical complete ray table, exact scalar
program, support frame, and original-order type cache feed one costed
class-frame program. Finite type supplies Type Partition in every
selected coordinate order. The class-preservation premise stays
explicit for the supplied common Mal'tsev operation.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity.Structured
open SymPlGH.Statement

/-- The selected nonzero ray class of one original weighted
marginal, named by its supplied complete physical ray table. -/
def OriginalMarginalRayClassFiber
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (fallback : Fin d)
    (source : OriginalRaySource P L)
    (classId : Fin d) :
    (Fin (originalMarginalPrefixArity P L
      source.val.1) → Fin d) → Prop :=
  LabelledClassFiber
    (OriginalMarginalRowSupported P L source.val.1)
    (suppliedRayClassLabel P
      (prodBitEncoding (checkedRawCSPBitEncoding L)
        natBitEncoding)
      (originalMarginalCoordinateRowProgram P L scalar)
      fallback source)
    classId

/-- All selected-coordinate seeds and original-order co-prefix
group rows from one encoded original marginal source. -/
noncomputable def originalMarginalRayClassFullFrameProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (hscalar : ∀ (input : CheckedRawCSP L)
        (rowArity suffix : ℕ)
        (_hcount : (rowArity + 1) + suffix =
          input.val.variableCount)
        (pre : Fin rowArity → Fin d)
        (colour : Fin d),
      scalar.run
        ((((input, suffix), List.ofFn pre), colour)) =
          suffixMarginal (rawListWeight L input) suffix
            (List.ofFn pre ++ [colour]))
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (reset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (OriginalRaySource P L)) d) :
    Program
      (ClassFrameSource (OriginalRaySource P L) d)
      (List (List (Fin d)))
      (classFrameSourceEncoding
        (originalRaySourceEncoding P L) d)
      (listBitEncoding
        (listBitEncoding (finBitEncoding d))) :=
  classFrameSourceProgram
    (originalRaySourceEncoding P L) d fallback operation
    (fun source : OriginalRaySource P L =>
      originalMarginalPrefixArity P L source.val.1)
    (fun source pre =>
      OriginalMarginalRowSupported P L source.val.1 pre)
    (suppliedRayClassLabel P
      (prodBitEncoding (checkedRawCSPBitEncoding L)
        natBitEncoding)
      (originalMarginalCoordinateRowProgram P L scalar)
      fallback)
    (originalMarginalRayLabelOracle P L scalar hscalar
      fallback)
    reset

end SymPlGH.Problem.CaiChen
