module

public import SymPlGH.Problem.Binary.BinaryMixedTraceSelectedLoopPublicValue
public import SymPlGH.Problem.Public.PublicLaplacianRowsWriter
public import SymPlGH.Problem.TwoSorted.TwoSortedOrdinaryPublicWriter
public import SymPlGH.Problem.Binary.BinaryMixedHolantHardTransport
public import SymPlGH.Problem.Binary.BinaryRegularLoopFiniteQuery
public import SymPlGH.Bridge.Challenge.ChallengeAlphabetDecodeMachine
public import SymPlGH.Bridge.Challenge.ChallengeAlphabetMachine

/-!
# Source-paid two-label trace-loop query

The graph and complete label word are parsed to a numeric tuple. The
selected-loop writer appends the literal loops, then a public
graph recoder emits the certified regular GH word. Both transforms are
standard-TM2 polynomial time on framed source bytes.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement SymPlGH.Statement
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Bridge
open SymPlGH.Reduction.Exact
open PlanarHom.Complexity (numberFieldEncoding)

set_option backward.isDefEq.respectTransparency false

abbrev N_binaryMixedTraceSelectedLoopProgram := SymPlGH.natBitEncoding
abbrev U_binaryMixedTraceSelectedLoopProgram := SymPlGH.unaryNatBitEncoding
abbrev PairEdges := SymPlGH.listBitEncoding
  (SymPlGH.prodBitEncoding N_binaryMixedTraceSelectedLoopProgram N_binaryMixedTraceSelectedLoopProgram)
abbrev BinaryMixedTraceSelectedLoopProgram.GraphRecord := SymPlGH.prodBitEncoding U_binaryMixedTraceSelectedLoopProgram PairEdges
open BinaryMixedTraceSelectedLoopProgram
abbrev Labels_binaryMixedTraceSelectedLoopProgram := SymPlGH.listBitEncoding N_binaryMixedTraceSelectedLoopProgram

theorem publicPlane_to_traceNumeric_polytime :
    PolytimeComputable ghBits GraphRecord
      (fun input : PlaneGraphInput =>
        (input.val.vertices, input.val.edges)) := by
  have hunbit : Nonempty (Turing.TM2ComputableInPolyTime
      ghBits.encode encodePlaneGraphInput
      (id : PlaneGraphInput → PlaneGraphInput)) :=
    ⟨AlphabetDecodeMachine.unbitizeInputWitness
      encodePlaneGraphInput encodePlaneGraphInput_injective⟩
  obtain ⟨machine⟩ := publicGraph_to_numericTuple
  have hplane : Nonempty (Turing.TM2ComputableInPolyTime
      encodePlaneGraphInput GraphRecord.encode
      (fun input : PlaneGraphInput =>
        (input.val.vertices, input.val.edges))) := by
    refine ⟨{machine with outputsFun := ?_}⟩
    intro input
    simpa [encodePlaneGraphInput] using machine.outputsFun input.val
  have h := TM2OutputSize.comp_polytime_witnesses
    hunbit hplane
  change Nonempty (Turing.TM2ComputableInPolyTime
    ghBits.encode GraphRecord.encode
    ((fun graph : GraphCode => (graph.vertices, graph.edges)) ∘
      (fun input : PlaneGraphInput => input.val))) at h
  change Nonempty (Turing.TM2ComputableInPolyTime
    ghBits.encode GraphRecord.encode
    (fun input : PlaneGraphInput => (input.val.vertices, input.val.edges)))
  simpa only [Function.comp_def] using h

/-- Paid parser of the public plane graph into its unary vertex count
and full ordered edge list. -/
def binaryMixedTracePublicGraphNumericProgram :
    Program PlaneGraphInput (ℕ × List (ℕ × ℕ)) ghBits GraphRecord :=
  Program.ofPolytime _ _
    (fun input => (input.val.vertices, input.val.edges))
    publicPlane_to_traceNumeric_polytime

theorem traceNumeric_to_publicGraph_polytime :
    PolytimeComputable GraphRecord publicGraphBits
      (fun pair : ℕ × List (ℕ × ℕ) =>
        (⟨pair.1, pair.2⟩ : GraphCode)) := by
  have hbit : Nonempty (Turing.TM2ComputableInPolyTime
      encodeGraphCode publicGraphBits.encode
      (id : GraphCode → GraphCode)) :=
    ⟨AlphabetMachine.bitizeOutputWitness encodeGraphCode
      encodeGraphCode_injective⟩
  have h := TM2OutputSize.comp_polytime_witnesses
    SymPlGH.TwoSorted.ordinaryNumeric_to_public_polytime hbit
  change PolytimeComputable
    SymPlGH.TwoSorted.ordinaryGraphNumericEncoding publicGraphBits
    (id : GraphCode → GraphCode) at h
  exact PolytimeComputable.transport_encoding
    (inputMap := fun pair : ℕ × List (ℕ × ℕ) =>
      (⟨pair.1, pair.2⟩ : GraphCode))
    (function := fun pair : ℕ × List (ℕ × ℕ) =>
      (⟨pair.1, pair.2⟩ : GraphCode))
    (by intro pair; rfl) (by intro pair; rfl) h

/-- Paid recoder from the numeric tuple to the bracketed public graph
word; its semantic action is only record construction. -/
def binaryMixedTraceNumericPublicGraphProgram :
    Program (ℕ × List (ℕ × ℕ)) GraphCode GraphRecord publicGraphBits :=
  Program.ofPolytime _ _
    (fun pair => ⟨pair.1, pair.2⟩)
    traceNumeric_to_publicGraph_polytime

/-- Paid public graph-code writer on the raw plane graph and complete
numeric label word. -/
def binaryMixedTracePublicGraphCodeProgram :
    Program BinaryMixedHolantRaw GraphCode
      binaryMixedHolantRawBits publicGraphBits := by
  let graph : Program BinaryMixedHolantRaw PlaneGraphInput
      binaryMixedHolantRawBits ghBits := projectFirst ghBits Labels_binaryMixedTraceSelectedLoopProgram
  let labels : Program BinaryMixedHolantRaw (List ℕ)
      binaryMixedHolantRawBits Labels_binaryMixedTraceSelectedLoopProgram := projectSecond ghBits Labels_binaryMixedTraceSelectedLoopProgram
  let numeric := (binaryMixedTracePublicGraphNumericProgram.comp graph).fanout labels
  exact binaryMixedTraceNumericPublicGraphProgram.comp
    (binaryMixedTraceSelectedLoopGraphProgram.comp numeric)

/-- The trace graph program adds a loop at every selected vertex of the input graph. -/
@[simp] theorem binaryMixedTracePublicGraphCodeProgram_run
    (raw : BinaryMixedHolantRaw) :
    binaryMixedTracePublicGraphCodeProgram.run raw =
      ⟨raw.1.val.vertices,
        raw.1.val.edges ++
          (binaryMixedTraceSelectedVertices raw.2).map
            (fun vertex => (vertex, vertex))⟩ := by
  simp [binaryMixedTracePublicGraphCodeProgram,
    binaryMixedTracePublicGraphNumericProgram,
    binaryMixedTraceNumericPublicGraphProgram,
    binaryMixedTraceSelectedLoopGraphProgram_run,
    binaryMixedTraceSelectedLoopGraph]

/-- Certified polynomial-time graph writer from the literal mixed
two-label source to the original regular one-label source. -/
def binaryMixedTraceSelectedRegularProgram
    (E : ExactFieldPresentation) (n : ℕ) (f : Statement.Signature E.K 2)
    (arity : f.arity = n + 2) :
    Program (BinaryMixedHolantInput E [f, binaryRegularLoopTrace n f])
      (RegularPlaneGraphInput f.arity)
      (binaryMixedHolantBits E [f, binaryRegularLoopTrace n f])
      (regularPublicBits f.arity) := by
  let writer := binaryMixedTracePublicGraphCodeProgram.restrictInput
    (predicate := BinaryMixedHolantValid E [f, binaryRegularLoopTrace n f])
  let target := fun input => binaryMixedTraceSelectedPublicInput E n f input arity
  have hencode (input : BinaryMixedHolantInput E [f, binaryRegularLoopTrace n f]) :
      publicGraphBits.encode (writer.run input) =
        (regularPublicBits f.arity).encode (target input) := by
    have exactGraph : writer.run input = (target input).val.val := by
      simp [writer, target, binaryMixedTracePublicGraphCodeProgram_run,
        binaryMixedTraceSelectedPublicInput, appendSelectedMixedTraceLoops]
    rw [exactGraph]
    rfl
  exact {
    run := target
    outputSize := PolynomialOutputSize.transport_encoding
      id target (fun _ => rfl) hencode writer.outputSize
    polytime := PolytimeComputable.transport_encoding
      id target (fun _ => rfl) hencode writer.polytime
  }

/-- Running `binaryMixedTraceSelectedRegularProgram` on `input` returns
    `binaryMixedTraceSelectedPublicInput E n f input arity`. -/
@[simp] theorem binaryMixedTraceSelectedRegularProgram_run
    (E : ExactFieldPresentation) (n : ℕ) (f : Statement.Signature E.K 2)
    (arity : f.arity = n + 2)
    (input : BinaryMixedHolantInput E [f, binaryRegularLoopTrace n f]) :
    (binaryMixedTraceSelectedRegularProgram E n f arity).run input =
      binaryMixedTraceSelectedPublicInput E n f input arity := rfl

/-- One exact source-paid query removes all trace-labelled vertices by
looping only those sites in the regular singleton oracle. -/
def binaryMixedTraceSelectedFiniteQuery
    (E : ExactFieldPresentation) (n : ℕ) (f : Statement.Signature E.K 2)
    (arity : f.arity = n + 2) (symmetric : IsBinarySymmetric f) :
    StructuredFiniteQuery
      (binaryMixedHolantBits E [f, binaryRegularLoopTrace n f])
      (regularPublicBits f.arity)
      (numberFieldEncoding E.planarHomBasis).toFinEncoding
      (numberFieldEncoding E.planarHomBasis).toFinEncoding
      (binaryMixedHolantValue E [f, binaryRegularLoopTrace n f])
      (regularBinarySignatureValue E f) := by
  let B := (numberFieldEncoding E.planarHomBasis).toFinEncoding
  let write := binaryMixedTraceSelectedRegularProgram E n f arity
  let reduction : ProgramRecovery
      (binaryMixedHolantBits E [f, binaryRegularLoopTrace n f])
      (regularPublicBits f.arity) B B
      (binaryMixedHolantValue E [f, binaryRegularLoopTrace n f])
      (regularBinarySignatureValue E f) := {
    transformProgram := write
    recoverProgram := projectSecond
      (binaryMixedHolantBits E [f, binaryRegularLoopTrace n f]) B
    correct := by
      intro input
      rw [projectSecond_run]
      rw [binaryMixedTraceSelectedRegularProgram_run]
      exact (binaryMixedTraceSelected_publicValue E n f input arity symmetric).symm
  }
  exact reduction.toStructuredFiniteQuery 0

/-- The selected trace finite query asks the single trace-loop instance built from the input. -/
@[simp] theorem binaryMixedTraceSelectedFiniteQuery_queries
    (E : ExactFieldPresentation) (n : ℕ) (f : Statement.Signature E.K 2)
    (arity : f.arity = n + 2) (symmetric : IsBinarySymmetric f)
    (input : BinaryMixedHolantInput E [f, binaryRegularLoopTrace n f]) :
    (binaryMixedTraceSelectedFiniteQuery E n f arity symmetric).queries input =
      [binaryMixedTraceSelectedPublicInput E n f input arity] := by
  simp only [binaryMixedTraceSelectedFiniteQuery,
    ProgramRecovery.toStructuredFiniteQuery_queries, List.singleton_inj]
  exact binaryMixedTraceSelectedRegularProgram_run E n f arity input

end SymPlGH.GHStatement
