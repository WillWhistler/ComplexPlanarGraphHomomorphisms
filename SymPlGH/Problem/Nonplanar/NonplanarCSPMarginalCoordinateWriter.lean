module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPMarginalRowBridge
public import SymPlGH.Problem.Nonplanar.NonplanarCSPPurificationStructured
public import SymPlGH.Problem.Nonplanar.NonplanarCSPRowRayCompareTotal
public import SymPlGH.Problem.Nonplanar.NonplanarRowRays
public import SymPlGH.Statement.FieldArithmeticProgram
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Source-paid coordinate rows from exact scalar clients

The fixed finite domain supplies exactly `d` colour markers. A retained
word-row host calls a supplied fixed-presentation scalar program on each
marker. This construction prices every field output in `P.bitEncoding`;
it assumes no class-label or marginal-evaluation oracle.

For the original weighted CSP language, an explicit correctness premise
for the scalar client identifies the row with the official nonplanar
marginal. The premise is automatic only after a costed scalar evaluator
has been constructed at the relevant suffix level.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Print one fixed-domain row from a source-paid scalar client. The
client is called once for each colour in increasing order. -/
noncomputable def fixedFieldCoordinateRowProgram
    {d : ℕ} (P : Presentation d)
    {Context : Type} (contextEncoding : BitEncoding Context)
    (scalar : Program (Context × Fin d) P.K
      (prodBitEncoding contextEncoding (finBitEncoding d))
      P.bitEncoding) :
    Program Context (List P.K)
      contextEncoding (listBitEncoding P.bitEncoding) := by
  let markers : Program Context (List (Fin d))
      contextEncoding (listBitEncoding (finBitEncoding d)) :=
    constant contextEncoding
      (listBitEncoding (finBitEncoding d))
      (List.finRange d)
  exact (retainedWordRow scalar).comp
    ((Program.identity contextEncoding).fanout markers)

/-- The coordinate row program writes the field coordinates. -/
@[simp] theorem fixedFieldCoordinateRowProgram_run
    {d : ℕ} (P : Presentation d)
    {Context : Type} (contextEncoding : BitEncoding Context)
    (scalar : Program (Context × Fin d) P.K
      (prodBitEncoding contextEncoding (finBitEncoding d))
      P.bitEncoding) (context : Context) :
    (fixedFieldCoordinateRowProgram P contextEncoding scalar).run
      context =
        List.ofFn (fun colour : Fin d =>
          scalar.run (context, colour)) := by
  simp [fixedFieldCoordinateRowProgram,
    List.ofFn_eq_map]

/-- The physical context of one original-language marginal row: a
checked public code, the suffix count, and the list prefix before the
last colour. -/
abbrev OriginalMarginalRowContext
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  (CheckedRawCSP L × ℕ) × List (Fin d)

/-- The public code and every variable prefix retain their own framed
bytes. The fixed presentation determines the field-output encoding. -/
noncomputable def originalMarginalRowContextEncoding
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :
    BitEncoding (OriginalMarginalRowContext P L) :=
  prodBitEncoding
    (prodBitEncoding (checkedRawCSPBitEncoding L)
      natBitEncoding)
    (listBitEncoding (finBitEncoding d))

/-- Assemble exact original-language marginal coordinates from a
supplied source-paid scalar evaluator. -/
noncomputable def originalMarginalCoordinateRowProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding) :
    Program (OriginalMarginalRowContext P L) (List P.K)
      (originalMarginalRowContextEncoding P L)
      (listBitEncoding P.bitEncoding) :=
  fixedFieldCoordinateRowProgram P
    (originalMarginalRowContextEncoding P L) scalar

/-- If the scalar client computes each exact suffix marginal, the
printed row is literally the original-language row, including zero
coordinates and the empty domain. -/
theorem originalMarginalCoordinateRowProgram_exact
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (input : CheckedRawCSP L)
    (rowArity suffix : ℕ)
    (hcount : (rowArity + 1) + suffix =
      input.val.variableCount)
    (pre : Fin rowArity → Fin d)
    (hscalar : ∀ colour : Fin d,
      scalar.run
        ((((input, suffix), List.ofFn pre), colour)) =
          suffixMarginal (rawListWeight L input) suffix
            (List.ofFn pre ++ [colour])) :
    (originalMarginalCoordinateRowProgram P L scalar).run
      ((input, suffix), List.ofFn pre) =
        List.ofFn
          (nonplanarRowVector
            (input.val.nonplanarMarginal L input.property
              (rowArity + 1) suffix hcount) pre) := by
  rw [originalMarginalCoordinateRowProgram,
    fixedFieldCoordinateRowProgram_run]
  congr 1
  funext colour
  rw [hscalar colour]
  have hlist :
      List.ofFn (Fin.snoc pre colour) =
        List.ofFn pre ++ [colour] := by
    rw [List.ofFn_succ']
    simp
  rw [← hlist]
  exact rawListWeight_suffixMarginal_eq_nonplanarMarginal
    L input (rowArity + 1) suffix hcount
    (Fin.snoc pre colour)

end SymPlGH.Problem.CaiChen
