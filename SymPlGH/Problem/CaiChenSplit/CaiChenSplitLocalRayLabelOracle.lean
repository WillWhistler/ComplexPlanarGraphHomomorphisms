module

public import SymPlGH.Problem.CaiChenSplit.CaiChenSplitLocalSuppliedRayLabel

/-!
# Costed labels on split-certified ray tables

The class-label oracle is uniform over encoded ray tables whose own
original marginal split has an exact scalar client. Its input proof
is erased; table rows, CSP code, suffix, and prefix tuple retain their
ordinary encodings. No exactness at unrelated splits is assumed.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- The scalar is exact at the table's own original marginal split. -/
def HasExactOriginalRayScalar
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (source : OriginalRaySource P L) : Prop :=
  ((originalMarginalPrefixArity P L source.val.1 + 1) +
      source.val.1.2 =
        source.val.1.1.val.variableCount) ∧
    IsExactOriginalMarginalScalarAt P L scalar source.val.1

/-- Ray sources of the original marginal with exact scalars. -/
abbrev ExactOriginalRaySource
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding) :=
  {source : OriginalRaySource P L //
    HasExactOriginalRayScalar P L scalar source}

/-- The bit encoding of `ExactOriginalRaySource P L scalar`. -/
noncomputable def exactOriginalRaySourceEncoding
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding) :
    BitEncoding (ExactOriginalRaySource P L scalar) :=
  BitEncoding.restrict (originalRaySourceEncoding P L)
    (HasExactOriginalRayScalar P L scalar)

/-- The table-relative first-ray-index program is a costed oracle
over split-certified inputs. Its correctness uses only the scalar
certificate carried by the queried table. -/
noncomputable def originalMarginalRayLabelOracleAt
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (default : Fin d) :
    CostedClassLabelOracle
      (ExactOriginalRaySource P L scalar)
      (exactOriginalRaySourceEncoding P L scalar)
      d
      (fun source => originalMarginalPrefixArity P L
        source.val.val.1)
      (fun source pre => OriginalMarginalRowSupported P L
        source.val.val.1 pre)
      (fun source pre => suppliedRayClassLabel P
        (prodBitEncoding (checkedRawCSPBitEncoding L)
          natBitEncoding)
        (originalMarginalCoordinateRowProgram P L scalar)
        default source.val pre) where
  program := by
    let raw := suppliedRayClassIndexProgram P
      (prodBitEncoding (checkedRawCSPBitEncoding L)
        natBitEncoding)
      (originalMarginalCoordinateRowProgram P L scalar)
    exact raw.restrictFirstInput.restrictFirstInput
  correct := by
    intro source tuple hsupport
    let table := source.val
    obtain ⟨hcount, hscalar⟩ := source.property
    obtain ⟨representatives, hphysical, hbounded,
      hcoverage⟩ := table.property
    obtain ⟨representative, hmember, htarget,
      hnonzero, hray⟩ := hcoverage tuple hsupport
    have hrow :
        (originalMarginalCoordinateRowProgram P L scalar).run
          (table.val.1, List.ofFn tuple) =
        List.ofFn (originalMarginalRowValue P L
          table.val.1 tuple) :=
      originalMarginalRowWriter_exact_of_valid
        P L scalar table.val.1 hcount tuple
          (hscalar tuple)
    have hindex :
        (suppliedRayClassIndexProgram P
          (prodBitEncoding (checkedRawCSPBitEncoding L)
            natBitEncoding)
          (originalMarginalCoordinateRowProgram P L scalar)).run
            (table.val, List.ofFn tuple) < d := by
      change (firstNonzeroRowRayIndexProgram P).run
        ((originalMarginalCoordinateRowProgram P L scalar).run
          (table.val.1, List.ofFn tuple), table.val.2) < d
      rw [hrow, hphysical]
      exact (firstNonzeroRowRayIndexProgram_lt_of_match
        P (originalMarginalRowValue P L
          table.val.1 tuple) representatives
          ⟨representative, hmember, htarget,
            hnonzero, hray⟩).trans_le hbounded
    change
      (suppliedRayClassIndexProgram P
        (prodBitEncoding (checkedRawCSPBitEncoding L)
          natBitEncoding)
        (originalMarginalCoordinateRowProgram P L scalar)).run
          (table.val, List.ofFn tuple) =
      (suppliedRayClassLabel P
        (prodBitEncoding (checkedRawCSPBitEncoding L)
          natBitEncoding)
        (originalMarginalCoordinateRowProgram P L scalar)
        default table tuple).val
    simp [suppliedRayClassLabel, hindex]

end SymPlGH.Problem.CaiChen
