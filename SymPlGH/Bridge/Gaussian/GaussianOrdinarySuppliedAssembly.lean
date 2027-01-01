module

public import SymPlGH.Bridge.Gaussian.GaussianSparsePfaffianEvaluator
public import SymPlGH.Bridge.Challenge.ChallengeValueMachine
public import SymPlGH.Bridge.Challenge.ChallengeFramedEvaluator
public import SymPlGH.Bridge.Presented.PresentedPfaffianEvaluator

/-!
# Ordinary planar matchgate assembly interface

The graded Fock evaluator assumes occupation parity is the physical
wire parity. An ordinary Boolean Holant wire is all even, so its
matchgate presentation cannot be supplied through that graded Fock
interface. This module gives the ordinary route its own assembly
contract while reusing the certified exact-field sparse Pfaffian
backend and the challenge's public encodings.

Constructing the compiler and proving its Pfaffian identity from a
common ordinary matchgate presentation are separate tasks. The
identity is an explicit resource; no arbitrary palette is asserted to
be matchgate evaluable.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Algorithm.Pfaffian.Gaussian
open SymPlGH.Complexity.Structured
open SymPlGH.Bridge

noncomputable abbrev ordinaryGaussianPacketEncoding
    {d : ℕ} (P : Presentation d) :=
  prodBitEncoding (certifiedSparseMatrixDataEncoding P)
    (listBitEncoding P.bitEncoding)

/-- The direct one-Pfaffian packet used by the ordinary matchgate
assembly theorem. -/
noncomputable abbrev ordinaryPfaffianPacketEncoding
    {d : ℕ} (P : Presentation d) :=
  prodBitEncoding (presentedSkewEvenRowsEncoding P) P.bitEncoding

/-- A direct ordinary planar matchgate compilation to one certified
skew matrix and one scalar. This matches the usual one-Pfaffian FKT
statement; its exact identity is a separate mathematical resource. -/
structure SuppliedOrdinaryPfaffianAssembly
    {d : ℕ} (P : Presentation d) where
  compiler : Program
    (PlaneInput P) (PresentedSkewEvenRows P × P.K)
    (planeInputBitEncoding P)
    (ordinaryPfaffianPacketEncoding P)
  pfaffianIdentity : ∀ input : PlaneInput P,
    ∀ {m : ℕ}
      (matrix : Matrix (Fin (2 * m)) (Fin (2 * m)) P.K),
      (compiler.run input).1.val = presentationMatrixRows matrix →
      holant P.palette input.val =
        (compiler.run input).2 * pfaffian matrix

/-- Apply the certified one-Pfaffian TM2 and exact-field
multiplication to the supplied packet. -/
noncomputable def SuppliedOrdinaryPfaffianAssembly.backendProgram
    {d : ℕ} {P : Presentation d}
    (assembly : SuppliedOrdinaryPfaffianAssembly P) :
    Program (PlaneInput P) P.K
      (planeInputBitEncoding P) P.bitEncoding := by
  let Rows := presentedSkewEvenRowsEncoding P
  let Value := P.bitEncoding
  let packet := ordinaryPfaffianPacketEncoding P
  let rows : Program _ _ (planeInputBitEncoding P) Rows :=
    (projectFirst Rows Value).comp assembly.compiler
  let scalar : Program _ _ (planeInputBitEncoding P) Value :=
    (projectSecond Rows Value).comp assembly.compiler
  let matrixValue := (certifiedPresentedPfaffianFoldProgram P).comp rows
  exact P.multiplicationProgram.comp (scalar.fanout matrixValue)

/-- The backend program of a supplied Pfaffian assembly computes the Holant value. -/
theorem SuppliedOrdinaryPfaffianAssembly.backendProgram_correct
    {d : ℕ} {P : Presentation d}
    (assembly : SuppliedOrdinaryPfaffianAssembly P)
    (input : PlaneInput P) :
    assembly.backendProgram.run input =
      holant P.palette input.val := by
  obtain ⟨m, matrix, hrows, hskew⟩ :=
    (assembly.compiler.run input).1.property
  change (assembly.compiler.run input).2 *
      (certifiedPresentedPfaffianFoldProgram P).run
        (assembly.compiler.run input).1 = _
  have hpfaff :
      (certifiedPresentedPfaffianFoldProgram P).run
        (assembly.compiler.run input).1 = pfaffian matrix := by
    have hcertificate :
        (assembly.compiler.run input).1 =
          ⟨presentationMatrixRows matrix,
            ⟨m, matrix, rfl, hskew⟩⟩ := by
      apply Subtype.ext
      exact hrows
    rw [hcertificate]
    exact certifiedPresentedPfaffianFoldProgram_eq_pfaffian
      P matrix hskew
  rw [hpfaff]
  exact (assembly.pfaffianIdentity input matrix hrows).symm

/-- The direct ordinary packet uses the challenge's exact field output
encoding and proves the literal FP branch. -/
noncomputable def SuppliedOrdinaryPfaffianAssembly.officialProgram
    {d : ℕ} {P : Presentation d}
    (assembly : SuppliedOrdinaryPfaffianAssembly P) :
    Program (PlaneInput P) P.K
      (planeInputBitEncoding P) (valueBitEncoding P) :=
  ((presentation_value_encoding_adapters P).toStatementProgram).comp
    assembly.backendProgram

/-- The official program of a supplied Pfaffian assembly computes the Holant value. -/
@[simp] theorem SuppliedOrdinaryPfaffianAssembly.officialProgram_run
    {d : ℕ} {P : Presentation d}
    (assembly : SuppliedOrdinaryPfaffianAssembly P)
    (input : PlaneInput P) :
    assembly.officialProgram.run input =
      holant P.palette input.val := by
  rw [officialProgram, Program.comp_run]
  exact assembly.backendProgram_correct input

/-- A supplied Pfaffian assembly gives a polynomial-time algorithm. -/
theorem SuppliedOrdinaryPfaffianAssembly.hasPolynomialTimeAlgorithm
    {d : ℕ} {P : Presentation d}
    (assembly : SuppliedOrdinaryPfaffianAssembly P) :
    HasPolynomialTimeAlgorithm P := by
  apply (hasPolynomialTimeAlgorithm_iff_inFP P).2
  exact (assembly.officialProgram.transport
    (fun input => holant P.palette input.val)
    assembly.officialProgram_run).polytime

/-- A costed ordinary planar-to-Pfaffian compilation, including the
exact value identity in its chosen sign and chart convention. -/
structure SuppliedOrdinarySparsePfaffianAssembly
    {d : ℕ} (P : Presentation d) where
  compiler : Program
    (PlaneInput P)
    (CertifiedSparseMatrixData P × List P.K)
    (planeInputBitEncoding P)
    (ordinaryGaussianPacketEncoding P)
  pfaffianIdentity : ∀ input : PlaneInput P,
    ∀ {m : ℕ},
    (compiler.run input).1.val.1 = List.range (2 * m) →
      holant P.palette input.val =
        (((compiler.run input).2.prod *
          pfaffian (sparseQuadraticMatrix m
            (compiler.run input).1.val.2.2)) *
          pfaffian
            (sparseQuadraticMatrix m
              (compiler.run input).1.val.2.1 +
             sparseQuadraticMatrix m
              (compiler.run input).1.val.2.2))

/-- The numerical machine is exactly the fixed-field
Gaussian Pfaffian backend. -/
noncomputable def SuppliedOrdinarySparsePfaffianAssembly.backendProgram
    {d : ℕ} {P : Presentation d}
    (assembly : SuppliedOrdinarySparsePfaffianAssembly P) :
    Program (PlaneInput P) P.K
      (planeInputBitEncoding P) P.bitEncoding :=
  (sparseGaussianPfaffianProgram P).comp assembly.compiler

/-- The backend program of a supplied sparse Pfaffian assembly computes the Holant value. -/
theorem SuppliedOrdinarySparsePfaffianAssembly.backendProgram_correct
    {d : ℕ} {P : Presentation d}
    (assembly : SuppliedOrdinarySparsePfaffianAssembly P)
    (input : PlaneInput P) :
    assembly.backendProgram.run input =
      holant P.palette input.val := by
  obtain ⟨m, hvertices, _, _⟩ :=
    (assembly.compiler.run input).1.property
  change (sparseGaussianPfaffianProgram P).run
      (assembly.compiler.run input) = _
  rw [sparseGaussianPfaffianProgram_eq_formula
    P (assembly.compiler.run input).1
      (assembly.compiler.run input).2 hvertices]
  exact (assembly.pfaffianIdentity input hvertices).symm

/-- Translate the backend's compact field-coordinate output into the
challenge's exact public output encoding. -/
noncomputable def SuppliedOrdinarySparsePfaffianAssembly.officialProgram
    {d : ℕ} {P : Presentation d}
    (assembly : SuppliedOrdinarySparsePfaffianAssembly P) :
    Program (PlaneInput P) P.K
      (planeInputBitEncoding P) (valueBitEncoding P) :=
  ((presentation_value_encoding_adapters P).toStatementProgram).comp
    assembly.backendProgram

/-- The official program of a supplied sparse Pfaffian assembly computes the Holant value. -/
@[simp] theorem SuppliedOrdinarySparsePfaffianAssembly.officialProgram_run
    {d : ℕ} {P : Presentation d}
    (assembly : SuppliedOrdinarySparsePfaffianAssembly P)
    (input : PlaneInput P) :
    assembly.officialProgram.run input =
      holant P.palette input.val := by
  rw [officialProgram, Program.comp_run]
  exact assembly.backendProgram_correct input

/-- Every supplied ordinary assembly satisfying this exact contract
gives the literal challenge FP branch, with polynomial bit cost. -/
theorem SuppliedOrdinarySparsePfaffianAssembly.hasPolynomialTimeAlgorithm
    {d : ℕ} {P : Presentation d}
    (assembly : SuppliedOrdinarySparsePfaffianAssembly P) :
    HasPolynomialTimeAlgorithm P := by
  apply (hasPolynomialTimeAlgorithm_iff_inFP P).2
  exact (assembly.officialProgram.transport
    (fun input => holant P.palette input.val)
    assembly.officialProgram_run).polytime

end SymPlGH.Bridge.Gaussian
