module

public import SymPlGH.Problem.Public.PublicLaplacianRowsWriter
public import SymPlGH.Algorithm.Pfaffian.BooleanHomogeneousBasisProgram
public import SymPlGH.Algorithm.Pfaffian.BooleanHomogeneousRankCorrect
public import SymPlGH.Problem.Bipartite.BipartiteConnectedRouting
public import SymPlGH.Algorithm.Pfaffian.FiniteGraphComponentParity
public import SymPlGH.Statement.ConnectedBipartiteSides
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.UnaryConversion

/-!
# Costed bicycle dimension on connected public GH graphs

The public unary vertex count and the checked mod-two Laplacian rank are
combined by the standard binary successor-subtraction machine. On a
nonempty connected graph, the result is its bicycle-space dimension.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.Structured
open scoped Classical

noncomputable section

private abbrev U := SymPlGH.unaryNatBitEncoding
abbrev N_connectedBicycleDimensionProgram := SymPlGH.natBitEncoding
private abbrev NN := SymPlGH.prodBitEncoding N_connectedBicycleDimensionProgram N_connectedBicycleDimensionProgram
private abbrev LNN := SymPlGH.listBitEncoding NN
abbrev ConnectedBicycleDimensionProgram.Public := publicInputBits.toFinEncoding
open ConnectedBicycleDimensionProgram

theorem publicVertexCount_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      encodePlaneGraphInput N_connectedBicycleDimensionProgram.encode
      (fun input : PlaneGraphInput => input.val.vertices)) := by
  let count := unaryToBinary.comp (projectFirst U LNN)
  have h := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    publicGraph_to_numericTuple count.polytime
  obtain ⟨machine⟩ := h
  refine ⟨{
    tm := machine.tm
    inputAlphabet := machine.inputAlphabet
    outputAlphabet := machine.outputAlphabet
    time := machine.time
    outputsFun := ?_
  }⟩
  intro input
  have hrun :
      count.run (input.val.vertices, input.val.edges) =
        input.val.vertices := by simp [count]
  simpa only [encodePlaneGraphInput, Function.comp_def,
    hrun] using
    machine.outputsFun input.val

/-- Transfer an exact challenge-word natural-number machine to the
bitized public input encoding used by structured programs. -/
theorem publicPolytime_to_local
    (function : PlaneGraphInput → ℕ)
    (h : Nonempty (Turing.TM2ComputableInPolyTime
      encodePlaneGraphInput N_connectedBicycleDimensionProgram.encode function)) :
    SymPlGH.Complexity.PolytimeComputable
      Public N_connectedBicycleDimensionProgram function := by
  have hunbit : Nonempty (Turing.TM2ComputableInPolyTime
      publicInputBits.encode encodePlaneGraphInput
      (id : PlaneGraphInput → PlaneGraphInput)) :=
    ⟨SymPlGH.Bridge.AlphabetDecodeMachine.unbitizeInputWitness
      encodePlaneGraphInput encodePlaneGraphInput_injective⟩
  have hcomp :=
    SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
      hunbit h
  change SymPlGH.Complexity.PolytimeComputable
    Public N_connectedBicycleDimensionProgram (function ∘ id) at hcomp
  simpa only [Function.comp_id] using hcomp

/-- The checked vertex-count machine on the physical bitized public word. -/
noncomputable def vertexCountProgram :
    Program PlaneGraphInput ℕ Public N_connectedBicycleDimensionProgram :=
  Program.ofPolytime Public N_connectedBicycleDimensionProgram
    (fun input => input.val.vertices)
    (publicPolytime_to_local _ publicVertexCount_polytime)

end
end SymPlGH.GHStatement
