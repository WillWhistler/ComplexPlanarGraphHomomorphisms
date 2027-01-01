module

public import SymPlGH.Problem.TwoSorted.TwoSortedConnectedReduction
public import SymPlGH.Complexity.Structured.UnaryConversion
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.ProofErasedSubtype

/-!
# Costed root-shore test for connected two-sorted GH

The public graph parser writes the numeric graph record. A product
projection reads its left unary count, a checked converter prints that
count in binary, and binary comparison with zero decides whether vertex
zero lies on the left shore.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH.Complexity.Structured

noncomputable section

abbrev U_twoSortedConnectedBranchMachine := SymPlGH.unaryNatBitEncoding
abbrev TwoSortedConnectedBranchMachine.N := SymPlGH.natBitEncoding
open TwoSortedConnectedBranchMachine
abbrev TwoSortedConnectedBranchMachine.NN := SymPlGH.prodBitEncoding N N
abbrev TwoSortedConnectedBranchMachine.LNN := SymPlGH.listBitEncoding NN
private abbrev SourceBits :=
  SymPlGH.prodBitEncoding U_twoSortedConnectedBranchMachine
    (SymPlGH.prodBitEncoding U_twoSortedConnectedBranchMachine LNN)

/-- Converting a public input to its numeric graph is polynomial-time computable. -/
theorem PlaneInput.public_to_numericBitized_polytime :
    SymPlGH.Complexity.PolytimeComputable
      publicInputBits graphNumericEncoding
      (fun input : PlaneInput => input.val) := by
  have hunbit :=
    SymPlGH.Bridge.AlphabetDecodeMachine.unbitizeInputWitness
      encodePlaneInput encodePlaneInput_injective
  have hgraph :
      Nonempty (Turing.TM2ComputableInPolyTime
        encodePlaneInput graphNumericEncoding.encode
        (fun input : PlaneInput => input.val)) := by
    obtain ⟨machine⟩ := GraphCode.public_to_numeric_polytime
    exact ⟨{
      tm := machine.tm
      inputAlphabet := machine.inputAlphabet
      outputAlphabet := machine.outputAlphabet
      time := machine.time
      outputsFun := by
        intro input
        simpa only [encodePlaneInput, id_eq] using
          machine.outputsFun input.val
    }⟩
  have h := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    ⟨hunbit⟩ hgraph
  change SymPlGH.Complexity.PolytimeComputable
    publicInputBits graphNumericEncoding
    ((fun input : PlaneInput => input.val) ∘ id) at h
  simpa only [Function.comp_id] using h

/-- The program that reads a public plane input as a numeric graph code. -/
def PlaneInput.publicToNumericProgram :
    Program PlaneInput GraphCode publicInputBits graphNumericEncoding :=
  Program.ofPolytime publicInputBits graphNumericEncoding
    (fun input => input.val)
    PlaneInput.public_to_numericBitized_polytime

/-- The left unary shore count is physically projected from the
numeric two-sorted graph record. -/
def GraphCode.leftCountProgram :
    Program GraphCode ℕ graphNumericEncoding U_twoSortedConnectedBranchMachine where
  run := GraphCode.leftVertices
  outputSize := by
    apply SymPlGH.Complexity.PolynomialOutputSize.transport_encoding
      (inputMap := fun graph : GraphCode =>
        (graph.leftVertices, (graph.rightVertices, graph.edges)))
      (function := GraphCode.leftVertices)
      (raw := (projectFirst U_twoSortedConnectedBranchMachine (SymPlGH.prodBitEncoding U_twoSortedConnectedBranchMachine LNN)).outputSize)
    · intro _; rfl
    · intro _; rfl
  polytime := by
    apply SymPlGH.Complexity.PolytimeComputable.transport_encoding
      (inputMap := fun graph : GraphCode =>
        (graph.leftVertices, (graph.rightVertices, graph.edges)))
      (function := GraphCode.leftVertices)
      (raw := (projectFirst U_twoSortedConnectedBranchMachine (SymPlGH.prodBitEncoding U_twoSortedConnectedBranchMachine LNN)).polytime)
    · intro _; rfl
    · intro _; rfl

/-- The left count program reads the number of left vertices. -/
@[simp] theorem GraphCode.leftCountProgram_run (graph : GraphCode) :
    GraphCode.leftCountProgram.run graph = graph.leftVertices := rfl

/-- The numeric graph code decides whether its left shore is inhabited. -/
def GraphCode.leftPositiveProgram :
    Program GraphCode Bool graphNumericEncoding
      SymPlGH.boolBitEncoding := by
  let leftBinary := unaryToBinary.comp GraphCode.leftCountProgram
  let zero := constant graphNumericEncoding N 0
  exact (lessThan.comp (zero.fanout leftBinary)).transport
    (fun graph => decide (0 < graph.leftVertices))
    (by intro graph; simp [zero, leftBinary])

/-- The program decides whether the graph has a left vertex. -/
@[simp] theorem GraphCode.leftPositiveProgram_run (graph : GraphCode) :
    GraphCode.leftPositiveProgram.run graph =
      decide (0 < graph.leftVertices) := rfl

/-- The common connected-host source has a standard TM2 selector for
the rooted colour block corresponding to its declared left shore. -/
def ConnectedHostNonemptyPlaneInput.leftPositiveProgram :
    Program ConnectedHostNonemptyPlaneInput Bool
      connectedHostPublicBits SymPlGH.boolBitEncoding :=
  ((GraphCode.leftPositiveProgram.comp
    PlaneInput.publicToNumericProgram).restrictInput
      (predicate := ConnectedHostNonempty)).transport
    (fun input => decide (0 < input.val.val.leftVertices))
    (by intro input; rfl)

/-- The program decides whether the connected input has a left vertex. -/
@[simp] theorem ConnectedHostNonemptyPlaneInput.leftPositiveProgram_run
    (input : ConnectedHostNonemptyPlaneInput) :
    ConnectedHostNonemptyPlaneInput.leftPositiveProgram.run input =
      decide (0 < input.val.val.leftVertices) := rfl

end
end SymPlGH.TwoSorted
