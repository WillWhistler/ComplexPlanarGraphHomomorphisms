module

public import SymPlGH.Bridge.CanonicalMatrixCoordinateOrder
public import SymPlGH.Bridge.FixedMatrixActionPublicEntryProgram
public import SymPlGH.Statement.FieldPowerProgram
public import SymPlGH.Complexity.Structured.FixedProgramList

/-!
# Source-paid features of a fixed target matrix

The interpolation target matrix is fixed. A bounded monomial is
specified by its canonical binary exponent row and a unary degree.
Each exponent is converted to a source-paid unary marker row; exact
fixed-field powers and one fixed-length product compute the feature.
This produces the target pivot values used by the compact Cramer
coefficient solver, without assuming their exact field encodings as
external input data.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Compute the power of one fixed target matrix entry from a
canonical bounded exponent row. The degree is encoded in unary. -/
noncomputable def fixedTargetFeatureFactorProgram
    {d : ℕ} (P : Presentation d)
    (B : Matrix X X P.K) (ij : X × X) :
    Program (List ℕ × ℕ) P.K
      (prodBitEncoding (listBitEncoding natBitEncoding)
        unaryNatBitEncoding) P.bitEncoding := by
  let Input := prodBitEncoding (listBitEncoding natBitEncoding)
    unaryNatBitEncoding
  let count := matrixActionDegreeAtProgram ij
  let markers := unaryMarkers.comp count
  let value := constant Input P.bitEncoding (B ij.1 ij.2)
  exact P.fieldPowerMarkersProgram.comp (value.fanout markers)

/-- The feature factor program computes the factor of the target entry at a bounded exponent. -/
theorem fixedTargetFeatureFactorProgram_run_bounded
    {d : ℕ} (P : Presentation d)
    (B : Matrix X X P.K) (ij : X × X)
    (n : ℕ) (e : BoundedMonomialExponent (X × X) n) :
    (fixedTargetFeatureFactorProgram P B ij).run
        (boundedExponentBinaryCoordinates n e, n) =
      B ij.1 ij.2 ^ (e.1 ij).val := by
  simp only [fixedTargetFeatureFactorProgram,
    Program.comp_run, Program.fanout_run,
    constant_run, P.fieldPowerMarkersProgram_run,
    unaryMarkers, List.length_replicate]
  rw [matrixActionDegreeAtProgram_run_bounded]

/-- Compute one target feature using a fixed coordinate order. -/
noncomputable def fixedTargetFeatureProgram
    {d : ℕ} (P : Presentation d)
    (B : Matrix X X P.K)
    (coordinates : List (X × X)) :
    Program (List ℕ × ℕ) P.K
      (prodBitEncoding (listBitEncoding natBitEncoding)
        unaryNatBitEncoding) P.bitEncoding := by
  let Input := prodBitEncoding (listBitEncoding natBitEncoding)
    unaryNatBitEncoding
  let factors := listFixedPrograms Input P.bitEncoding
    (coordinates.map (fixedTargetFeatureFactorProgram P B))
  exact P.fieldListProduct.comp factors

/-- The feature program computes the target feature at a bounded exponent. -/
theorem fixedTargetFeatureProgram_run_bounded
    {d : ℕ} (P : Presentation d)
    (B : Matrix X X P.K)
    (coordinates : List (X × X))
    (n : ℕ) (e : BoundedMonomialExponent (X × X) n) :
    (fixedTargetFeatureProgram P B coordinates).run
        (boundedExponentBinaryCoordinates n e, n) =
      (coordinates.map fun ij =>
        B ij.1 ij.2 ^ (e.1 ij).val).prod := by
  simp only [fixedTargetFeatureProgram, Program.comp_run,
    P.fieldListProduct_run, listFixedPrograms_run,
    List.map_map]
  congr 1
  apply List.map_congr_left
  intro ij _
  exact fixedTargetFeatureFactorProgram_run_bounded P B ij n e

/-- Canonical complete fixed-coordinate program for the target
bounded monomial. Its only varying input is a canonical binary row
and the unary degree. -/
noncomputable def canonicalFixedTargetFeatureProgram
    {d : ℕ} (P : Presentation d)
    (B : Matrix X X P.K) :
    Program (List ℕ × ℕ) P.K
      (prodBitEncoding (listBitEncoding natBitEncoding)
        unaryNatBitEncoding) P.bitEncoding :=
  fixedTargetFeatureProgram P B canonicalMatrixCoordinates

/-- The fixed target feature program computes the target feature row. -/
theorem canonicalFixedTargetFeatureProgram_run
    {d : ℕ} (P : Presentation d)
    (B : Matrix X X P.K)
    (n : ℕ) (e : BoundedMonomialExponent (X × X) n) :
    (canonicalFixedTargetFeatureProgram P B).run
        (boundedExponentBinaryCoordinates n e, n) =
      boundedMonomialFeatureVector (X × X) P.K n
        (matrixCoordinates B) e := by
  rw [canonicalFixedTargetFeatureProgram,
    fixedTargetFeatureProgram_run_bounded]
  rw [← List.prod_toFinset
    (fun ij : X × X => B ij.1 ij.2 ^ (e.1 ij).val)
      canonicalMatrixCoordinates_nodup]
  rw [canonicalMatrixCoordinates_cover]
  simp only [boundedMonomialFeatureVector_apply,
    matrixCoordinates]

end SymPlGH.Bridge
