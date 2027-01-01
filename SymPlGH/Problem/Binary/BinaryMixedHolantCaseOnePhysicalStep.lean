module

public import SymPlGH.Problem.Binary.BinaryMixedHolantCaseOnePaidBinaryTable
public import SymPlGH.Problem.Binary.BinaryMixedHolantIncidenceRawProgram
public import SymPlGH.Complexity.Structured.FinitePiGet
public import SymPlGH.Complexity.Structured.FinitePiSet

/-!
# Paid two-colour matrix at a physical mixed-roster port

At one degree-two interaction, the incoming port contributes its
unary factor, the vertex contributes its ordered binary table, and
the local mate port contributes its unary factor. This module prints
the full four-entry matrix from the public graph and label word.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement

open PlanarCounting.Statement SymPlGH.Statement
open SymPlGH.Problem SymPlGH.Bridge
open SymPlGH.Complexity.Structured

abbrev N_binaryMixedHolantCaseOnePhysicalStep := SymPlGH.natBitEncoding
abbrev NN_binaryMixedHolantCaseOnePhysicalStep := SymPlGH.prodBitEncoding N_binaryMixedHolantCaseOnePhysicalStep N_binaryMixedHolantCaseOnePhysicalStep
abbrev Edges_binaryMixedHolantCaseOnePhysicalStep := SymPlGH.listBitEncoding NN_binaryMixedHolantCaseOnePhysicalStep
abbrev Labels_binaryMixedHolantCaseOnePhysicalStep := SymPlGH.listBitEncoding N_binaryMixedHolantCaseOnePhysicalStep
noncomputable abbrev BinaryMixedHolantCaseOnePhysicalStep.RawPort :=
  SymPlGH.prodBitEncoding binaryMixedHolantRawBits N_binaryMixedHolantCaseOnePhysicalStep
open BinaryMixedHolantCaseOnePhysicalStep
abbrev P_binaryMixedHolantCaseOnePhysicalStep (E : ExactFieldPresentation) :=
  binaryMixedHolantValueCodec E

/-- Source-paid local mate of a public mixed physical port. -/
noncomputable def binaryMixedPhysicalLocalMateProgram :
    Program (BinaryMixedHolantRaw × ℕ) ℕ RawPort N_binaryMixedHolantCaseOnePhysicalStep := by
  let raw : Program _ _ RawPort binaryMixedHolantRawBits :=
    projectFirst binaryMixedHolantRawBits N_binaryMixedHolantCaseOnePhysicalStep
  let port : Program _ _ RawPort N_binaryMixedHolantCaseOnePhysicalStep :=
    projectSecond binaryMixedHolantRawBits N_binaryMixedHolantCaseOnePhysicalStep
  let graph : Program _ _ RawPort ghBits :=
    (projectFirst ghBits Labels_binaryMixedHolantCaseOnePhysicalStep).comp raw
  let edges : Program _ _ RawPort Edges_binaryMixedHolantCaseOnePhysicalStep :=
    SymPlGH.Medial.numericIsingGraphEdgesProgram.comp
      (binaryMixedPublicGraphNumericProgram.comp graph)
  exact binaryLowDegreeNumericPhysicalMateProgram.comp
    (edges.fanout port)

/-- Running `binaryMixedPhysicalLocalMateProgram` on `(raw, port)` returns
    `binaryLowDegreeNumericPhysicalMate raw.1.val.edges port`. -/
@[simp] theorem binaryMixedPhysicalLocalMateProgram_run
    (raw : BinaryMixedHolantRaw) (port : ℕ) :
    binaryMixedPhysicalLocalMateProgram.run (raw, port) =
      binaryLowDegreeNumericPhysicalMate raw.1.val.edges port := by
  have hgraph :
      ((projectFirst ghBits Labels_binaryMixedHolantCaseOnePhysicalStep).comp
        (projectFirst binaryMixedHolantRawBits N_binaryMixedHolantCaseOnePhysicalStep)).run
          (raw, port) = raw.1 := rfl
  simp [binaryMixedPhysicalLocalMateProgram, hgraph]

/-- One fixed matrix coordinate, printed with two paid unary lookups,
one paid ordered-binary lookup, and two exact-field products. -/
noncomputable def binaryMixedCaseOnePhysicalStepCell
    (E : ExactFieldPresentation) (roster : List (Statement.Signature E.K 2))
    (hcase : BinaryMixedHolantCaseOne E roster)
    (i j : Fin 2) :
    Program (BinaryMixedHolantRaw × ℕ) E.K RawPort (P_binaryMixedHolantCaseOnePhysicalStep E).bitEncoding := by
  let fieldBits := (P_binaryMixedHolantCaseOnePhysicalStep E).bitEncoding
  let rowBits := homogeneousFinitePiEncoding fieldBits 2
  let matrixBits := binaryTransferMatrixBits (P_binaryMixedHolantCaseOnePhysicalStep E)
  let source : Program _ _ RawPort RawPort := Program.identity RawPort
  let raw : Program _ _ RawPort binaryMixedHolantRawBits :=
    projectFirst binaryMixedHolantRawBits N_binaryMixedHolantCaseOnePhysicalStep
  let mate := binaryMixedPhysicalLocalMateProgram
  let mateContext := raw.fanout mate
  let first : Program _ _ RawPort fieldBits :=
    (binaryMixedCaseOnePhysicalUnaryProgram E roster hcase).comp
      (source.fanout (constant RawPort (SymPlGH.finBitEncoding 2) i))
  let last : Program _ _ RawPort fieldBits :=
    (binaryMixedCaseOnePhysicalUnaryProgram E roster hcase).comp
      (mateContext.fanout
        (constant RawPort (SymPlGH.finBitEncoding 2) j))
  let matrix : Program _ _ RawPort matrixBits :=
    binaryMixedCaseOnePhysicalBinaryMatrixProgram E roster
  let binary : Program _ _ RawPort fieldBits :=
    (finitePiGet (fun _ : Fin 2 => fieldBits) j).comp
      ((finitePiGet (fun _ : Fin 2 => rowBits) i).comp matrix)
  let firstProduct := (P_binaryMixedHolantCaseOnePhysicalStep E).multiplicationProgram.comp
    (first.fanout binary)
  exact (P_binaryMixedHolantCaseOnePhysicalStep E).multiplicationProgram.comp
    (firstProduct.fanout last)

@[simp] theorem binaryMixedCaseOnePhysicalStepCell_run
    (E : ExactFieldPresentation) (roster : List (Statement.Signature E.K 2))
    (hcase : BinaryMixedHolantCaseOne E roster)
    (raw : BinaryMixedHolantRaw) (port : ℕ)
    (i j : Fin 2) :
    (binaryMixedCaseOnePhysicalStepCell E roster hcase i j).run
      (raw, port) =
      (binaryMixedCaseOnePhysicalUnaryProgram E roster hcase).run
        ((raw, port), i) *
      (binaryMixedCaseOnePhysicalBinaryMatrixProgram E roster).run
        (raw, port) i j *
      (binaryMixedCaseOnePhysicalUnaryProgram E roster hcase).run
        ((raw, binaryLowDegreeNumericPhysicalMate raw.1.val.edges port), j) := by
  simp [binaryMixedCaseOnePhysicalStepCell]
  rw [Presentation.multiplicationProgram_run,
    Presentation.multiplicationProgram_run]
  have hmatrix :
      ((finitePiGet (fun _ : Fin 2 =>
          homogeneousFinitePiEncoding (P_binaryMixedHolantCaseOnePhysicalStep E).bitEncoding 2) i).comp
        (binaryMixedCaseOnePhysicalBinaryMatrixProgram E roster)).run
          (raw, port) j =
      (binaryMixedCaseOnePhysicalBinaryMatrixProgram E roster).run
        (raw, port) i j := rfl
  rw [hmatrix, binaryMixedCaseOnePhysicalBinaryMatrixProgram_run]

/-- The complete paid matrix retains every ordered binary table
coordinate and both source-paid physical unary factors. -/
noncomputable def binaryMixedCaseOnePhysicalStepProgram
    (E : ExactFieldPresentation) (roster : List (Statement.Signature E.K 2))
    (hcase : BinaryMixedHolantCaseOne E roster) :
    Program (BinaryMixedHolantRaw × ℕ)
      (Matrix (Fin 2) (Fin 2) E.K) RawPort
      (binaryTransferMatrixBits (P_binaryMixedHolantCaseOnePhysicalStep E)) := by
  let fieldBits := (P_binaryMixedHolantCaseOnePhysicalStep E).bitEncoding
  let rowBits := homogeneousFinitePiEncoding fieldBits 2
  let matrixBits := binaryTransferMatrixBits (P_binaryMixedHolantCaseOnePhysicalStep E)
  let zeroRow : Program _ _ RawPort rowBits :=
    constant RawPort rowBits (fun _ : Fin 2 => (0 : E.K))
  let row (i : Fin 2) : Program _ _ RawPort rowBits := by
    let first := (finitePiSet (fun _ : Fin 2 => fieldBits) 0).comp
      (zeroRow.fanout
        (binaryMixedCaseOnePhysicalStepCell E roster hcase i 0))
    exact (finitePiSet (fun _ : Fin 2 => fieldBits) 1).comp
      (first.fanout
        (binaryMixedCaseOnePhysicalStepCell E roster hcase i 1))
  let zeroMatrix : Program _ _ RawPort matrixBits :=
    constant RawPort matrixBits (fun _ _ => (0 : E.K))
  let first := (finitePiSet (fun _ : Fin 2 => rowBits) 0).comp
    (zeroMatrix.fanout (row 0))
  exact (finitePiSet (fun _ : Fin 2 => rowBits) 1).comp
    (first.fanout (row 1))

end SymPlGH.GHStatement
