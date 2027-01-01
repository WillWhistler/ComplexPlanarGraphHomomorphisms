module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPMarginalCoordinateWriter
public import SymPlGH.Problem.Nonplanar.NonplanarCSPRowRayFirstIndex
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Original-language marginal class index from supplied representatives

The source contains a checked public CSP code, a suffix count, a
physical table of candidate field rows, and a pre assignment.
A supplied exact scalar evaluator prints the target marginal row.
The program compares it against the physical table and returns the
first matching index. Completeness of that table is a separate
mathematical and algorithmic obligation.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Complexity.Structured

/-- Public marginal context extended by a physically encoded list of
candidate class rows. -/
abbrev OriginalMarginalClassContext
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  (CheckedRawCSP L × ℕ) × List (List P.K)

/-- The bit encoding of `OriginalMarginalClassContext P L`. -/
noncomputable def originalMarginalClassContextEncoding
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :
    BitEncoding (OriginalMarginalClassContext P L) :=
  prodBitEncoding
    (prodBitEncoding (checkedRawCSPBitEncoding L)
      natBitEncoding)
    (listBitEncoding (listBitEncoding P.bitEncoding))

/-- Evaluate the original marginal row and find its first nonzero
projective-ray match in the supplied physical representative table. -/
noncomputable def originalMarginalClassIndexProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding) :
    Program
      (OriginalMarginalClassContext P L × List (Fin d)) ℕ
      (prodBitEncoding
        (originalMarginalClassContextEncoding P L)
        (listBitEncoding (finBitEncoding d)))
      natBitEncoding := by
  let Base := prodBitEncoding
    (checkedRawCSPBitEncoding L) natBitEncoding
  let Row := listBitEncoding P.bitEncoding
  let Reps := listBitEncoding Row
  let Tuple := listBitEncoding (finBitEncoding d)
  let Context := originalMarginalClassContextEncoding P L
  let Input := prodBitEncoding Context Tuple
  let supplied : Program _ (OriginalMarginalClassContext P L)
      Input Context := projectFirst Context Tuple
  let base : Program _ (CheckedRawCSP L × ℕ)
      Input Base :=
    (projectFirst Base Reps).comp supplied
  let representatives : Program _ (List (List P.K))
      Input Reps :=
    (projectSecond Base Reps).comp supplied
  let pre : Program _ (List (Fin d)) Input Tuple :=
    projectSecond Context Tuple
  let target : Program _ (List P.K) Input Row :=
    (originalMarginalCoordinateRowProgram P L scalar).comp
      (base.fanout pre)
  exact (firstNonzeroRowRayIndexProgram P).comp
    (target.fanout representatives)

/-- The marginal class index program returns the index of the first supplied representative ray
    matching the coordinate row of the prefix. -/
@[simp] theorem originalMarginalClassIndexProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (input : CheckedRawCSP L) (suffix : ℕ)
    (representatives : List (List P.K))
    (pre : List (Fin d)) :
    (originalMarginalClassIndexProgram P L scalar).run
      (((input, suffix), representatives), pre) =
    (firstNonzeroRowRayIndexProgram P).run
      ((originalMarginalCoordinateRowProgram P L scalar).run
        ((input, suffix), pre), representatives) := by
  rfl

end SymPlGH.Problem.CaiChen
