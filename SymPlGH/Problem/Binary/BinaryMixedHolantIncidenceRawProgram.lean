module

public import SymPlGH.Problem.Binary.BinaryMixedHolantCanonicalPublicProgram
public import SymPlGH.Problem.Binary.BinaryCSPQueryMap
public import SymPlGH.Problem.Planar.PlanarBinaryCSPIncidenceGraphProgram
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Paid public incidence word for the two-label mixed Holant seed

The first vertex block is the old public graph's vertices; the second
is its ordered edge occurrences. Every old vertex receives label zero
and every edge occurrence receives label one. The graph is the planar
incidence subdivision certified by the binary CSP writer.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement

open PlanarCounting.Statement SymPlGH.Statement
open SymPlGH.Complexity.Structured

abbrev N_binaryMixedHolantIncidenceRawProgram := SymPlGH.natBitEncoding
abbrev BinaryMixedHolantIncidenceRawProgram.NN := SymPlGH.prodBitEncoding N_binaryMixedHolantIncidenceRawProgram N_binaryMixedHolantIncidenceRawProgram
open BinaryMixedHolantIncidenceRawProgram
abbrev BinaryMixedHolantIncidenceRawProgram.Edges := SymPlGH.listBitEncoding NN
abbrev BinaryMixedHolantIncidenceRawProgram.Labels := SymPlGH.listBitEncoding N_binaryMixedHolantIncidenceRawProgram

/-- The exact public incidence graph after one binary constraint is
placed on every original graph edge. -/
noncomputable def binaryMixedIncidencePlaneGraph
    {q : ℕ} (P : Presentation q) (input : PlaneGraphInput) : PlaneGraphInput :=
  (PlaneGraphInput.toBinaryCSPInput P input).incidenceGraphInput

/-- Standard-TM2 conversion of the public plane graph to its planar
incidence subdivision, preserving each old edge occurrence. -/
noncomputable def binaryMixedIncidencePlaneGraphProgram
    {q : ℕ} (P : Presentation q) :
    Program PlaneGraphInput PlaneGraphInput ghBits ghBits :=
  (BinaryPlanarCSP.Statement.publicPlaneInputIncidenceGraphProgram
    (binaryPresentation P)).comp (ghToBinaryCSPProgram P)

/-- Running `binaryMixedIncidencePlaneGraphProgram` on `input` returns
    `binaryMixedIncidencePlaneGraph P input`. -/
@[simp] theorem binaryMixedIncidencePlaneGraphProgram_run
    {q : ℕ} (P : Presentation q) (input : PlaneGraphInput) :
    (binaryMixedIncidencePlaneGraphProgram P).run input =
      binaryMixedIncidencePlaneGraph P input := by
  rfl

/-- Source-paid copies of the constant second roster label. -/
noncomputable def binaryMixedIncidenceEdgeLabelsProgram :
    Program PlaneGraphInput (List ℕ) ghBits Labels := by
  let edges : Program PlaneGraphInput (List (ℕ × ℕ)) ghBits Edges :=
    SymPlGH.Medial.numericIsingGraphEdgesProgram.comp
      binaryMixedPublicGraphNumericProgram
  let one : Program (ℕ × ℕ) ℕ NN N_binaryMixedHolantIncidenceRawProgram := constant NN N_binaryMixedHolantIncidenceRawProgram 1
  exact (mapFramedList one).comp edges

/-- Running `binaryMixedIncidenceEdgeLabelsProgram` on `input` returns `List.replicate
    input.val.edges.length 1`. -/
@[simp] theorem binaryMixedIncidenceEdgeLabelsProgram_run
    (input : PlaneGraphInput) :
    binaryMixedIncidenceEdgeLabelsProgram.run input =
      List.replicate input.val.edges.length 1 := by
  simp only [binaryMixedIncidenceEdgeLabelsProgram, Program.comp_run,
    mapFramedList_run, SymPlGH.Medial.numericIsingGraphEdgesProgram_run,
    binaryMixedPublicGraphNumericProgram_run]
  have hconstant : (constant NN N_binaryMixedHolantIncidenceRawProgram 1).run =
      (fun _ : ℕ × ℕ => (1 : ℕ)) := by
    funext edge
    exact constant_run NN N_binaryMixedHolantIncidenceRawProgram 1 edge
  rw [hconstant]
  simp

/-- The literal ordered label word: all old vertices, then all old
edge occurrences. -/
noncomputable def binaryMixedIncidenceLabelsProgram :
    Program PlaneGraphInput (List ℕ) ghBits Labels :=
  (appendFramedList N_binaryMixedHolantIncidenceRawProgram).comp
    (binaryMixedHolantZeroLabelsProgram.fanout
      binaryMixedIncidenceEdgeLabelsProgram)

/-- Running `binaryMixedIncidenceLabelsProgram` on `input` returns `List.replicate
    input.val.vertices 0 ++ List.replicate input.val.edges.length 1`. -/
@[simp] theorem binaryMixedIncidenceLabelsProgram_run
    (input : PlaneGraphInput) :
    binaryMixedIncidenceLabelsProgram.run input =
      List.replicate input.val.vertices 0 ++
        List.replicate input.val.edges.length 1 := by
  simp [binaryMixedIncidenceLabelsProgram]

/-- A complete paid mixed public graph and vertex-label word. The
fixed roster and its arity certificate are added in the next layer. -/
noncomputable def binaryMixedIncidenceRawProgram
    {q : ℕ} (P : Presentation q) :
    Program PlaneGraphInput BinaryMixedHolantRaw ghBits
      binaryMixedHolantRawBits :=
  (binaryMixedIncidencePlaneGraphProgram P).fanout
    binaryMixedIncidenceLabelsProgram

/-- The incidence program returns the incidence plane graph with label zero on original vertices
    and label one on edge vertices. -/
@[simp] theorem binaryMixedIncidenceRawProgram_run
    {q : ℕ} (P : Presentation q) (input : PlaneGraphInput) :
    (binaryMixedIncidenceRawProgram P).run input =
      (binaryMixedIncidencePlaneGraph P input,
        List.replicate input.val.vertices 0 ++
          List.replicate input.val.edges.length 1) := by
  simp [binaryMixedIncidenceRawProgram]

end SymPlGH.GHStatement
