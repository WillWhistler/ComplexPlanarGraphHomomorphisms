module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinarySignedSparseData
public import SymPlGH.Bridge.Gaussian.GaussianOrdinarySuppliedAssembly

/-!
# One-Pfaffian ordinary matchgate assembly from concrete sparse data

The checked physical compiler prints all local records, and a
supplied costed signing prints one `±1` wire record per edge. The
planar contraction identity is a premise of this interface and is
proved for the corrected signing in `GaussianOrdinaryCorrectedAssembly`.
An additional costed Boolean bit pays for the global phase. The
two-parallel-edge counterexample proves the phase-only unit-wire
identity false, even on a genuine plane input.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Core.Gaussian
open SymPlGH.Problem
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Algorithm.Pfaffian.Gaussian
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity

variable {P : Presentation 2}

/-- The semantic condition for a supplied signed-wire one-Pfaffian
compiler. It uses the exact left-then-right chart order,
`2e,2e+1` wire endpoints, and the auxiliary suffix printed by the
programs above. The signing is a separate costed input resource;
this definition asserts no general Kasteleyn construction. -/
def OrdinaryPlanarContractionIdentity
    (tables : OrdinaryBorderedMatchgatePalette P)
    (signing : OrdinaryCostedWireSigning P)
    (phase : Program (PlaneInput P) Bool
      (planeInputBitEncoding P) boolBitEncoding) : Prop :=
  ∀ input : PlaneInput P,
    ∀ {m : ℕ},
      ((planeInputOrdinarySignedSparseDataProgram
        tables signing).run input).1 =
        List.range (2 * m) →
      holant P.palette input.val =
        (if phase.run input then (-1 : P.K) else 1) *
        (planeInputOrdinaryScalarProductProgram tables).run input *
          pfaffian
            (sparseQuadraticMatrix m
              (((planeInputOrdinarySignedSparseDataProgram
                tables signing).run
                input).2.1 ++
               ((planeInputOrdinarySignedSparseDataProgram
                tables signing).run
                input).2.2))

/-- Convert the supplied sign bit to the exact fixed-field phase and
multiply it by the computed whole-palette chart scalar product. -/
noncomputable def ordinarySignedScalarProgram
    (tables : OrdinaryBorderedMatchgatePalette P)
    (phase : Program (PlaneInput P) Bool
      (planeInputBitEncoding P) boolBitEncoding) :
    Program (PlaneInput P) P.K
      (planeInputBitEncoding P) P.bitEncoding := by
  let negative := constant
    (planeInputBitEncoding P) P.bitEncoding (-1 : P.K)
  let positive := constant
    (planeInputBitEncoding P) P.bitEncoding (1 : P.K)
  let sign := (selectByBool P.bitEncoding).comp
    (phase.fanout (negative.fanout positive))
  exact P.multiplicationProgram.comp
    (sign.fanout
      (planeInputOrdinaryScalarProductProgram tables))

/-- The signed scalar program multiplies the scalar by the sign of the phase. -/
@[simp] theorem ordinarySignedScalarProgram_run
    (tables : OrdinaryBorderedMatchgatePalette P)
    (phase : Program (PlaneInput P) Bool
      (planeInputBitEncoding P) boolBitEncoding)
    (input : PlaneInput P) :
    (ordinarySignedScalarProgram tables phase).run input =
      (if phase.run input then (-1 : P.K) else 1) *
        (planeInputOrdinaryScalarProductProgram tables).run input := rfl

/-- The certified matrix backend uses the total local-plus-wire
matrix only. The separate wire Pfaffian needed in the graded route is
absent from this ordinary Boolean assembly. -/
noncomputable def ordinaryPresentedTotalRowsProgram
    (tables : OrdinaryBorderedMatchgatePalette P)
    (signing : OrdinaryCostedWireSigning P) :
    Program (PlaneInput P) (PresentedSkewEvenRows P)
      (planeInputBitEncoding P)
      (presentedSkewEvenRowsEncoding P) :=
  ((projectSecond
    (presentedSkewEvenRowsEncoding P)
    (presentedSkewEvenRowsEncoding P)).comp
      (certifiedGaussianMatricesProgram P)).comp
        (certifiedOrdinarySignedSparseDataProgram
          tables signing)

/-- The total rows program computes the presented rows of the certified matrices. -/
@[simp] theorem ordinaryPresentedTotalRowsProgram_run
    (tables : OrdinaryBorderedMatchgatePalette P)
    (signing : OrdinaryCostedWireSigning P)
    (input : PlaneInput P) :
    (ordinaryPresentedTotalRowsProgram
      tables signing).run input =
      (certifiedGaussianMatrices P
        (certifiedOrdinarySignedSparseData
          tables signing input)).2 := rfl

/-- The total rows are the rows of the sparse quadratic matrix. -/
theorem ordinaryPresentedTotalRowsProgram_rows
    (tables : OrdinaryBorderedMatchgatePalette P)
    (signing : OrdinaryCostedWireSigning P)
    (input : PlaneInput P)
    {m : ℕ}
    (hmode :
      ((planeInputOrdinarySignedSparseDataProgram
        tables signing).run input).1 =
        List.range (2 * m)) :
    ((ordinaryPresentedTotalRowsProgram
      tables signing).run input).val =
      presentationMatrixRows
        (sparseQuadraticMatrix m
          (((planeInputOrdinarySignedSparseDataProgram
            tables signing).run
            input).2.1 ++
           ((planeInputOrdinarySignedSparseDataProgram
            tables signing).run
            input).2.2)) := by
  rw [ordinaryPresentedTotalRowsProgram_run]
  have hrows := certifiedGaussianMatrices_total_rows P
    (certifiedOrdinarySignedSparseData
      tables signing input) hmode
  simpa only [certifiedOrdinarySignedSparseData,
    sparseQuadraticMatrix_append] using hrows

/-- A concrete, costed single-Pfaffian compiler from supplied
per-edge signs and a separately supplied planar contraction identity.
No evaluator is hidden in either field. -/
noncomputable def ordinaryOnePfaffianAssembly
    (tables : OrdinaryBorderedMatchgatePalette P)
    (signing : OrdinaryCostedWireSigning P)
    (phase : Program (PlaneInput P) Bool
      (planeInputBitEncoding P) boolBitEncoding)
    (hcontraction : OrdinaryPlanarContractionIdentity
      tables signing phase) :
    SuppliedOrdinaryPfaffianAssembly P where
  compiler :=
    (ordinaryPresentedTotalRowsProgram
      tables signing).fanout
      (ordinarySignedScalarProgram tables phase)
  pfaffianIdentity := by
    intro input m matrix hrows
    obtain ⟨actualM, hmode, _, _⟩ :=
      (certifiedOrdinarySignedSparseData
        tables signing input).property
    have hactualRows :=
      ordinaryPresentedTotalRowsProgram_rows
        tables signing input hmode
    have hlength := congrArg List.length
      (hrows.symm.trans hactualRows)
    have hm : m = actualM := by
      simp only [presentationMatrixRows,
        List.length_ofFn] at hlength
      omega
    subst m
    have hmatrix : matrix =
        sparseQuadraticMatrix actualM
          (((planeInputOrdinarySignedSparseDataProgram
            tables signing).run
            input).2.1 ++
           ((planeInputOrdinarySignedSparseDataProgram
            tables signing).run
            input).2.2) :=
      SymPlGH.Bridge.presentationMatrixRows_injective
        (hrows.symm.trans hactualRows)
    subst matrix
    exact hcontraction input hmode

/-- The exact fixed-field Pfaffian TM2 closes the challenge's FP
branch once a costed wire signing and its planar contraction identity
are supplied. -/
theorem ordinaryOnePfaffianAssembly_hasPolynomialTimeAlgorithm
    (tables : OrdinaryBorderedMatchgatePalette P)
    (signing : OrdinaryCostedWireSigning P)
    (phase : Program (PlaneInput P) Bool
      (planeInputBitEncoding P) boolBitEncoding)
    (hcontraction : OrdinaryPlanarContractionIdentity
      tables signing phase) :
    HasPolynomialTimeAlgorithm P :=
  (ordinaryOnePfaffianAssembly tables signing phase
    hcontraction).hasPolynomialTimeAlgorithm

end SymPlGH.Bridge.Gaussian
