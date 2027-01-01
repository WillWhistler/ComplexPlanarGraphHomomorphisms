module

public import SymPlGH.Problem.CaiChen.CaiChenSuppliedRayClassLabelOracle
public import SymPlGH.Problem.Nonplanar.NonplanarCSPRowRayRegistryProgram
public import SymPlGH.Problem.Nonplanar.NonplanarCSPMarginalCoordinateWriter
public import SymPlGH.Problem.Nonplanar.NonplanarCSPMarginalClassIndexProgram
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Original-language marginal labels from certified row tables

The generic supplied-table construction applies directly to the
original weighted CSP marginals. Its scalar client must evaluate the
chosen suffix marginal exactly. The table is an encoded resource with
a proof-erased coverage certificate; constructing that table during
the descending Cai–Chen recurrence is a separate task.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Complexity.Structured

/-- The number of prefix variables before one last row coordinate
and the supplied suffix. Invalid contexts are handled by the zero
row below. -/
def originalMarginalPrefixArity
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (base : CheckedRawCSP L × ℕ) : ℕ :=
  base.1.val.variableCount - (base.2 + 1)

/-- The original, unpurified marginal row. It is zero when the
declared suffix leaves no last row coordinate. -/
noncomputable def originalMarginalRowValue
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (base : CheckedRawCSP L × ℕ)
    (pre : Fin (originalMarginalPrefixArity P L base) → Fin d) :
    Fin d → P.K :=
  if hcount :
      (originalMarginalPrefixArity P L base + 1) + base.2 =
        base.1.val.variableCount then
    nonplanarRowVector
      (base.1.val.nonplanarMarginal L base.1.property
        (originalMarginalPrefixArity P L base + 1)
        base.2 hcount) pre
  else 0

/-- The rows for which a Cai–Chen class label is required. A zero
original marginal row has no projective class. -/
def OriginalMarginalRowSupported
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (base : CheckedRawCSP L × ℕ)
    (pre : Fin (originalMarginalPrefixArity P L base) → Fin d) :
    Prop :=
  originalMarginalRowValue P L base pre ≠ 0

/-- At a valid split, the exact scalar client prints every entry of
the original marginal row, including a zero row. -/
theorem originalMarginalRowWriter_exact_of_valid
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (base : CheckedRawCSP L × ℕ)
    (hcount :
      (originalMarginalPrefixArity P L base + 1) + base.2 =
        base.1.val.variableCount)
    (pre : Fin (originalMarginalPrefixArity P L base) → Fin d)
    (hscalar : ∀ colour : Fin d,
      scalar.run ((((base.1, base.2), List.ofFn pre), colour)) =
        suffixMarginal (rawListWeight L base.1) base.2
          (List.ofFn pre ++ [colour])) :
    (originalMarginalCoordinateRowProgram P L scalar).run
      (base, List.ofFn pre) =
        List.ofFn (originalMarginalRowValue P L base pre) := by
  rcases base with ⟨input, suffix⟩
  rw [originalMarginalCoordinateRowProgram_exact
    P L scalar input
    (originalMarginalPrefixArity P L (input, suffix))
    suffix hcount pre hscalar]
  simp [originalMarginalRowValue, hcount]

/-- A costed scalar client exact on every valid original-language
suffix marginal yields an exact physical row on supported prefixes.
The requirement is about the original weighted language. -/
theorem originalMarginalRowWriter_exact_on_support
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
    (base : CheckedRawCSP L × ℕ)
    (pre : Fin (originalMarginalPrefixArity P L base) → Fin d)
    (hsupport : OriginalMarginalRowSupported P L base pre) :
    (originalMarginalCoordinateRowProgram P L scalar).run
      (base, List.ofFn pre) =
        List.ofFn (originalMarginalRowValue P L base pre) := by
  by_cases hcount :
      (originalMarginalPrefixArity P L base + 1) + base.2 =
        base.1.val.variableCount
  · exact originalMarginalRowWriter_exact_of_valid
      P L scalar base hcount pre
      (hscalar base.1 _ base.2 hcount pre)
  · have hzero : originalMarginalRowValue P L base pre = 0 := by
      simp [originalMarginalRowValue, hcount]
    exact False.elim (hsupport hzero)

/-- The standard-TM2 class-label oracle for the original weighted
language, conditional on the descending marginal scalar client and
a certified physical representative table. -/
noncomputable def originalMarginalRayLabelOracle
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
    (default : Fin d) :
    CostedClassLabelOracle
      {source : RayClassTableContext P
          (CheckedRawCSP L × ℕ) //
        IsCompleteRayClassTable P
          (originalMarginalPrefixArity P L)
          (OriginalMarginalRowSupported P L)
          (originalMarginalRowValue P L) source}
      (BitEncoding.restrict
        (rayClassTableContextEncoding P
          (prodBitEncoding (checkedRawCSPBitEncoding L)
            natBitEncoding))
        (IsCompleteRayClassTable P
          (originalMarginalPrefixArity P L)
          (OriginalMarginalRowSupported P L)
          (originalMarginalRowValue P L)))
      d
      (fun source => originalMarginalPrefixArity P L
        source.val.1)
      (fun source pre => OriginalMarginalRowSupported
        P L source.val.1 pre)
      (suppliedRayClassLabel P
        (prodBitEncoding (checkedRawCSPBitEncoding L)
          natBitEncoding)
        (originalMarginalCoordinateRowProgram P L scalar)
        default) :=
  suppliedRayClassLabelOracle P
    (prodBitEncoding (checkedRawCSPBitEncoding L)
      natBitEncoding)
    (originalMarginalPrefixArity P L)
    (OriginalMarginalRowSupported P L)
    (originalMarginalRowValue P L)
    (originalMarginalCoordinateRowProgram P L scalar)
    (originalMarginalRowWriter_exact_on_support
      P L scalar hscalar)
    default

/-- Print a physical field-row table for every supplied prefix
witness. The source pays for the CSP code, suffix, all prefix words,
and all field coordinates. -/
noncomputable def originalMarginalRepresentativeRowsProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding) :
    Program
      ((CheckedRawCSP L × ℕ) × List (List (Fin d)))
      (List (List P.K))
      (prodBitEncoding
        (prodBitEncoding (checkedRawCSPBitEncoding L)
          natBitEncoding)
        (listBitEncoding
          (listBitEncoding (finBitEncoding d))))
      (listBitEncoding (listBitEncoding P.bitEncoding)) :=
  retainedWordRow
    (originalMarginalCoordinateRowProgram P L scalar)

/-- The representative rows program writes the representative rows of the original marginal
    classes. -/
@[simp] theorem originalMarginalRepresentativeRowsProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (base : CheckedRawCSP L × ℕ)
    (representatives : List (List (Fin d))) :
    (originalMarginalRepresentativeRowsProgram P L scalar).run
      (base, representatives) =
    representatives.map fun pre =>
      (originalMarginalCoordinateRowProgram P L scalar).run
        (base, pre) := by
  rfl

/-- The incremental original-language class query evaluates the
current marginal row and updates the physical ray registry. This
needs no precomputed covering table. -/
noncomputable def originalMarginalIncrementalRayLabelProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding) :
    Program
      (OriginalMarginalClassContext P L × List (Fin d))
      (List (List P.K) × ℕ)
      (prodBitEncoding
        (originalMarginalClassContextEncoding P L)
        (listBitEncoding (finBitEncoding d)))
      (prodBitEncoding
        (listBitEncoding (listBitEncoding P.bitEncoding))
        natBitEncoding) :=
  incrementalRowRayLabelProgram P
    (prodBitEncoding (checkedRawCSPBitEncoding L)
      natBitEncoding)
    (originalMarginalCoordinateRowProgram P L scalar)

end SymPlGH.Problem.CaiChen
