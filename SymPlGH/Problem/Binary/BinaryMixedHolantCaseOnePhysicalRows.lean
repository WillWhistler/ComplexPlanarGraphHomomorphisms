module

public import SymPlGH.Problem.Binary.BinaryMixedHolantCaseOnePhysicalStep
public import SymPlGH.Problem.Binary.BinaryLowDegreeComponentProgram
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Paid endpoint vectors and ordered physical transfer rows

The previous module prints one two-colour matrix. This module prints
an endpoint's two unary weights and maps the matrix printer over a
physical tour, preserving its exact successor order.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement

open PlanarCounting.Statement SymPlGH.Statement
open SymPlGH.Problem SymPlGH.Bridge
open SymPlGH.Complexity.Structured

abbrev N_binaryMixedHolantCaseOnePhysicalRows := SymPlGH.natBitEncoding
abbrev NN_binaryMixedHolantCaseOnePhysicalRows := SymPlGH.prodBitEncoding N_binaryMixedHolantCaseOnePhysicalRows N_binaryMixedHolantCaseOnePhysicalRows
abbrev Edges_binaryMixedHolantCaseOnePhysicalRows := SymPlGH.listBitEncoding NN_binaryMixedHolantCaseOnePhysicalRows
abbrev Labels_binaryMixedHolantCaseOnePhysicalRows := SymPlGH.listBitEncoding N_binaryMixedHolantCaseOnePhysicalRows
noncomputable abbrev BinaryMixedHolantCaseOnePhysicalRows.RawPort :=
  SymPlGH.prodBitEncoding binaryMixedHolantRawBits N_binaryMixedHolantCaseOnePhysicalRows
open BinaryMixedHolantCaseOnePhysicalRows
abbrev P_binaryMixedHolantCaseOnePhysicalRows (E : ExactFieldPresentation) :=
  binaryMixedHolantValueCodec E

/-- Source-paid two-entry unary vector at one physical open port. -/
noncomputable def binaryMixedCaseOnePhysicalUnaryVectorProgram
    (E : ExactFieldPresentation) (roster : List (Statement.Signature E.K 2))
    (hcase : BinaryMixedHolantCaseOne E roster) :
    Program (BinaryMixedHolantRaw × ℕ) (Fin 2 → E.K)
      RawPort (binaryTransferVectorBits (P_binaryMixedHolantCaseOnePhysicalRows E)) := by
  let fieldBits := (P_binaryMixedHolantCaseOnePhysicalRows E).bitEncoding
  let vectorBits := binaryTransferVectorBits (P_binaryMixedHolantCaseOnePhysicalRows E)
  let source : Program _ _ RawPort RawPort := Program.identity RawPort
  let cell (i : Fin 2) : Program _ _ RawPort fieldBits :=
    (binaryMixedCaseOnePhysicalUnaryProgram E roster hcase).comp
      (source.fanout
        (constant RawPort (SymPlGH.finBitEncoding 2) i))
  let zero : Program _ _ RawPort vectorBits :=
    constant RawPort vectorBits (fun _ : Fin 2 => (0 : E.K))
  let first := (finitePiSet (fun _ : Fin 2 => fieldBits) 0).comp
    (zero.fanout (cell 0))
  exact (finitePiSet (fun _ : Fin 2 => fieldBits) 1).comp
    (first.fanout (cell 1))

/-- Batch the fixed two-colour matrix printer over a physical port
row without changing its supplied order. -/
noncomputable def binaryMixedCaseOnePhysicalStepRowProgram
    (E : ExactFieldPresentation) (roster : List (Statement.Signature E.K 2))
    (hcase : BinaryMixedHolantCaseOne E roster) :
    Program (BinaryMixedHolantRaw × List ℕ)
      (List (Matrix (Fin 2) (Fin 2) E.K))
      (SymPlGH.prodBitEncoding binaryMixedHolantRawBits
        (SymPlGH.listBitEncoding N_binaryMixedHolantCaseOnePhysicalRows))
      (SymPlGH.listBitEncoding (binaryTransferMatrixBits (P_binaryMixedHolantCaseOnePhysicalRows E))) :=
  retainedWordRow
    (binaryMixedCaseOnePhysicalStepProgram E roster hcase)

/-- Running `binaryMixedCaseOnePhysicalStepRowProgram` on `(raw, ports)` returns `ports.map (fun
    port => (binaryMixedCaseOnePhysicalStepProgram E roster hcase).run (raw, port))`. -/
@[simp] theorem binaryMixedCaseOnePhysicalStepRowProgram_run
    (E : ExactFieldPresentation) (roster : List (Statement.Signature E.K 2))
    (hcase : BinaryMixedHolantCaseOne E roster)
    (raw : BinaryMixedHolantRaw) (ports : List ℕ) :
    (binaryMixedCaseOnePhysicalStepRowProgram E roster hcase).run
      (raw, ports) =
        ports.map (fun port =>
          (binaryMixedCaseOnePhysicalStepProgram E roster hcase).run
            (raw, port)) := by
  simp [binaryMixedCaseOnePhysicalStepRowProgram]

/-- From one public mixed source and paid selected component seed,
print the exact forward path or full cyclic physical tour. -/
noncomputable def binaryMixedCaseOnePhysicalForwardTourProgram :
    Program (BinaryMixedHolantRaw × ℕ) (List ℕ) RawPort
      (SymPlGH.listBitEncoding N_binaryMixedHolantCaseOnePhysicalRows) := by
  let raw : Program _ _ RawPort binaryMixedHolantRawBits :=
    projectFirst binaryMixedHolantRawBits N_binaryMixedHolantCaseOnePhysicalRows
  let seed : Program _ _ RawPort N_binaryMixedHolantCaseOnePhysicalRows :=
    projectSecond binaryMixedHolantRawBits N_binaryMixedHolantCaseOnePhysicalRows
  let graph : Program _ _ RawPort ghBits :=
    (projectFirst ghBits Labels_binaryMixedHolantCaseOnePhysicalRows).comp raw
  let edges : Program _ _ RawPort Edges_binaryMixedHolantCaseOnePhysicalRows :=
    SymPlGH.Medial.numericIsingGraphEdgesProgram.comp
      (binaryMixedPublicGraphNumericProgram.comp graph)
  exact binaryLowDegreePhysicalForwardTourProgram.comp
    (edges.fanout seed)

/-- Running `binaryMixedCaseOnePhysicalForwardTourProgram` on `(raw, seed)` returns
    `binaryLowDegreePhysicalForwardTourProgram.run (raw.1.val.edges, seed)`. -/
@[simp] theorem binaryMixedCaseOnePhysicalForwardTourProgram_run
    (raw : BinaryMixedHolantRaw) (seed : ℕ) :
    binaryMixedCaseOnePhysicalForwardTourProgram.run (raw, seed) =
      binaryLowDegreePhysicalForwardTourProgram.run
        (raw.1.val.edges, seed) := by
  have hgraph :
      ((projectFirst ghBits Labels_binaryMixedHolantCaseOnePhysicalRows).comp
        (projectFirst binaryMixedHolantRawBits N_binaryMixedHolantCaseOnePhysicalRows)).run
          (raw, seed) = raw.1 := rfl
  simp [binaryMixedCaseOnePhysicalForwardTourProgram, hgraph]

/-- Map the paid fixed matrix step over an actual source-derived
forward tour, keeping the exact physical successor order. -/
noncomputable def binaryMixedCaseOnePhysicalForwardMatricesProgram
    (E : ExactFieldPresentation) (roster : List (Statement.Signature E.K 2))
    (hcase : BinaryMixedHolantCaseOne E roster) :
    Program (BinaryMixedHolantRaw × ℕ)
      (List (Matrix (Fin 2) (Fin 2) E.K)) RawPort
      (SymPlGH.listBitEncoding (binaryTransferMatrixBits (P_binaryMixedHolantCaseOnePhysicalRows E))) := by
  let raw : Program _ _ RawPort binaryMixedHolantRawBits :=
    projectFirst binaryMixedHolantRawBits N_binaryMixedHolantCaseOnePhysicalRows
  exact (binaryMixedCaseOnePhysicalStepRowProgram E roster hcase).comp
    (raw.fanout binaryMixedCaseOnePhysicalForwardTourProgram)

/-- The forward matrices program writes the two-colour step matrix at each port of the forward
    tour. -/
@[simp] theorem binaryMixedCaseOnePhysicalForwardMatricesProgram_run
    (E : ExactFieldPresentation) (roster : List (Statement.Signature E.K 2))
    (hcase : BinaryMixedHolantCaseOne E roster)
    (raw : BinaryMixedHolantRaw) (seed : ℕ) :
    (binaryMixedCaseOnePhysicalForwardMatricesProgram E roster hcase).run
      (raw, seed) =
        (binaryLowDegreePhysicalForwardTourProgram.run
          (raw.1.val.edges, seed)).map
            (fun port =>
              (binaryMixedCaseOnePhysicalStepProgram E roster hcase).run
                (raw, port)) := by
  simp [binaryMixedCaseOnePhysicalForwardMatricesProgram]

end SymPlGH.GHStatement
