module

public import SymPlGH.Paper.RealHadamard.CofacialPinsProgramEval
public import SymPlGH.Paper.RealHadamard.CofacialPinsProgramWriters
public import SymPlGH.Complexity.Structured.UnaryFixedPowerOfTwo
public import SymPlGH.Problem.Planar.PlanarBinaryCSPNumericGraph
public import SymPlGH.Problem.GraphMatrix.GraphMatrixPublicGHCodeProgram

/-!
# The evaluator with cofacial pins in polynomial time

The value of the label system, the numeric evaluator and the evaluator on pinned
graph codes as standard polynomial-time programs. The label system is eliminated
from the empty basis of width `2n`; on a consistent system the coset printed from
the basis gives the phase table, whose pair-completion value, signed by the phase
at the offset, is the value. The numeric evaluator multiplies the shore count, the
twin factor, `4` per free vertex and this value. A pinned graph code is read as its
vertex count, its ordered edge occurrences and its pins.
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Algorithm.Pfaffian SymPlGH.Problem.GraphMatrix
open SymPlGH.Bridge.FiniteNetworkCyclicSmith

noncomputable section

abbrev B_cofacialPinsProgramAssembly := boolBitEncoding
abbrev CofacialPinsProgramAssembly.Z := intBitEncoding
open CofacialPinsProgramAssembly
abbrev L_cofacialPinsProgramAssembly {α : Type} (e : BitEncoding α) := listBitEncoding e
abbrev P_cofacialPinsProgramAssembly {α β : Type} (a : BitEncoding α) (b : BitEncoding β) := prodBitEncoding a b
abbrev R_cofacialPinsProgramAssembly := P_cofacialPinsProgramAssembly (L_cofacialPinsProgramAssembly B_cofacialPinsProgramAssembly) B_cofacialPinsProgramAssembly
abbrev CofacialPinsProgramAssembly.OR := optionBitEncoding R_cofacialPinsProgramAssembly
abbrev OB_cofacialPinsProgramAssembly := optionBitEncoding (L_cofacialPinsProgramAssembly OR)
abbrev CofacialPinsProgramAssembly.GE := pinnedNumericGraphEncoding

/-! ### Widths of the label rows -/

/-! ### The value of the label system -/

/-- The empty basis of width twice the vertex count. -/
def initialLabelBasisProgram : Program PinnedNumericGraph (Option BoolParityBasis) GE OB_cofacialPinsProgramAssembly :=
  (optionSome (L_cofacialPinsProgramAssembly OR)).comp
    ((mapFramedList (constant unitBitEncoding OR none)).comp
      (unaryMarkers.comp (doubleUnary.comp numericVertexCountProgram)))

@[simp] theorem initialLabelBasisProgram_run (g : PinnedNumericGraph) :
    initialLabelBasisProgram.run g = some (List.replicate (2 * g.1.1) none) := by
  simp [initialLabelBasisProgram, numericVertexCountProgram, unaryMarkers]

def labelBasisPart : Program PinnedNumericGraph (Option BoolParityBasis) GE OB_cofacialPinsProgramAssembly :=
  boolAddRowsOptionProgram.comp (initialLabelBasisProgram.fanout labelRowsProgram)

theorem labelBasisPart_run (n : ℕ) (edges pins : List (ℕ × ℕ)) :
    labelBasisPart.run ((n, edges), pins) =
      boolBasisAddRows (List.replicate (2 * n) none) (labelRows n edges (pinTable n pins)) := by
  simp only [labelBasisPart, Program.comp_run, Program.fanout_run, labelRowsProgram_run,
    boolAddRowsOptionProgram_run, initialLabelBasisProgram_run]
  exact boolAddRowsOptionFold_eq_basisAddRows _ _ (boolBasisWellShaped_replicate_none _) (by
    intro row hrow
    rw [List.length_replicate]
    exact length_of_mem_labelRows n edges _ row hrow)

def CofacialPinsProgramAssembly.phaseDataPart :
    Program PinnedNumericGraph CofacialGraphData GE cofacialGraphDataEncoding :=
  (unaryToBinary.comp numericVertexCountProgram).fanout
    (numericEdgesProgram.fanout pinFrequencyBitsProgram)

theorem CofacialPinsProgramAssembly.phaseDataPart_run (n : ℕ) (edges pins : List (ℕ × ℕ)) :
    phaseDataPart.run ((n, edges), pins) = (n, (edges, pinFrequencyBits (pinTable n pins))) := by
  simp [phaseDataPart, numericVertexCountProgram, numericEdgesProgram]

/-- The value of the label system on the basis found by elimination (`0` when
inconsistent), given the graph data of the phase. -/
def cofacialBasisValueProgram :
    Program (Option BoolParityBasis × CofacialGraphData) ℤ (P_cofacialPinsProgramAssembly OB_cofacialPinsProgramAssembly cofacialGraphDataEncoding) Z := by
  let I := P_cofacialPinsProgramAssembly OB_cofacialPinsProgramAssembly cofacialGraphDataEncoding
  let found := projectFirst OB_cofacialPinsProgramAssembly cofacialGraphDataEncoding
  let data := projectSecond OB_cofacialPinsProgramAssembly cofacialGraphDataEncoding
  let basis := (optionGetD (L_cofacialPinsProgramAssembly OR) []).comp found
  let coset := booleanCosetOfBasisProgram.comp basis
  let table := cofacialPhaseTableProgram.comp (data.fanout coset)
  let bit := (projectFirst B_cofacialPinsProgramAssembly booleanFullPhaseBranchInputEncoding).comp table
  let pair := booleanFullPhaseGaussianPairProgram.comp
    ((projectSecond B_cofacialPinsProgramAssembly booleanFullPhaseBranchInputEncoding).comp table)
  let first := (projectFirst Z Z).comp pair
  let sign := (selectByBool Z).comp (bit.fanout ((constant I Z (-1)).fanout (constant I Z 1)))
  let value := integerMultiplication.comp (sign.fanout first)
  exact (selectByBool Z).comp
    (((optionIsSome (L_cofacialPinsProgramAssembly OR)).comp found).fanout (value.fanout (constant I Z 0)))

theorem cofacialBasisValueProgram_run (found : Option BoolParityBasis) (n : ℕ)
    (edges : List (ℕ × ℕ)) (bits : List (Bool × Bool)) :
    cofacialBasisValueProgram.run (found, (n, (edges, bits))) =
      match found with
      | none => 0
      | some basis =>
          let coset := booleanCosetOfBasis basis
          let phaseTable := cofacialPhaseTable n edges bits coset.1 coset.2
          (if phaseTable.1 then -1 else 1) * (booleanFullPhaseGaussianPair phaseTable.2).1 := by
  cases found with
  | none => simp [cofacialBasisValueProgram]
  | some basis =>
    have hcoset : booleanCosetOfBasisProgram.run basis =
        ((booleanCosetOfBasis basis).1, (booleanCosetOfBasis basis).2) :=
      booleanCosetOfBasisProgram_run basis
    simp only [cofacialBasisValueProgram, Program.comp_run, Program.fanout_run, projectFirst_run,
      projectSecond_run, optionGetD_run, Option.getD_some, hcoset, cofacialPhaseTableProgram_run,
      optionIsSome_run, Option.isSome_some, selectByBool_run, constant_run,
      integerMultiplication_run, booleanFullPhaseGaussianPairProgram_run]
    split_ifs <;> simp_all

/-- The value of the label system of a numeric pinned graph, as an integer. -/
def labelSystemValueProgram :
    Program PinnedNumericGraph ℤ pinnedNumericGraphEncoding intBitEncoding :=
  (cofacialBasisValueProgram.comp (labelBasisPart.fanout phaseDataPart)).transport
    (fun g => labelSystemValue g.1.1 g.1.2 (pinTable g.1.1 g.2)) (by
      rintro ⟨⟨n, edges⟩, pins⟩
      simp only [Program.comp_run, Program.fanout_run, labelBasisPart_run, phaseDataPart_run,
        cofacialBasisValueProgram_run]
      rfl)

@[simp] theorem labelSystemValueProgram_run (n : ℕ) (edges pins : List (ℕ × ℕ)) :
    labelSystemValueProgram.run ((n, edges), pins) = labelSystemValue n edges (pinTable n pins) :=
  rfl

/-! ### The numeric evaluator -/

/-- The numeric evaluator: the shore count times the twin factor times `4` per free
vertex times the value of the label system. -/
def cofacialEvaluateNumericProgram :
    Program PinnedNumericGraph ℤ pinnedNumericGraphEncoding intBitEncoding := by
  let shore := naturalToInteger.comp shoreSolutionCountProgram
  let four := naturalToInteger.comp
    (multiplication.comp (freeVertexPowerProgram.fanout freeVertexPowerProgram))
  let product := integerMultiplication.comp
    ((integerMultiplication.comp ((integerMultiplication.comp
      (shore.fanout twinFactorValueProgram)).fanout four)).fanout labelSystemValueProgram)
  exact product.transport (fun g => cofacialEvaluateNumeric g.1.1 g.1.2 g.2) (by
    rintro ⟨⟨n, edges⟩, pins⟩
    simp only [product, shore, four, Program.comp_run, Program.fanout_run,
      integerMultiplication_run, naturalToInteger_run, shoreSolutionCountProgram_run,
      twinFactorValueProgram_run, multiplication_run, freeVertexPowerProgram_run,
      labelSystemValueProgram_run, cofacialEvaluateNumeric]
    congr 2
    rw [← mul_pow]
    norm_num)

@[simp] theorem cofacialEvaluateNumericProgram_run (n : ℕ) (edges pins : List (ℕ × ℕ)) :
    cofacialEvaluateNumericProgram.run ((n, edges), pins) = cofacialEvaluateNumeric n edges pins :=
  rfl

/-! ### Reading a pinned graph code -/

/-- The numeric edge row of a checked graph code is its ordered list of edge
occurrences. -/
theorem numericBinaryEdges_eq_codeEdges {d : ℕ} (source : PinnedGraphCode d) :
    source.val.1.val.numericBinaryEdges = codeEdges source := by
  have hedges : codeEdges source = source.val.1.val.constraints.map rawBinaryEndpoints := by
    have h := congrArg PlanarCounting.Statement.GraphCode.edges
      (Code.toPublicGraphCode_eq_edgeRow source.val.1)
    exact h.symm
  rw [hedges, SymPlGH.Problem.CSP.RawInstance.numericBinaryEdges]
  have hlen : ∀ r ∈ source.val.1.val.constraints, r.scope.length = 2 := fun r hr =>
    (source.val.1.property.constraintWellFormed r hr).scopeLength
  rw [List.filter_eq_self.mpr (fun r hr => by simp [hlen r hr])]
  apply List.map_congr_left
  intro r hr
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp (hlen r hr)
  simp [hab, rawBinaryEndpoints]

def rawNumericInputProgram :
    Program (SymPlGH.Problem.CSP.RawInstance × List RawGraphPin) PinnedNumericGraph
      (P_cofacialPinsProgramAssembly SymPlGH.Problem.CSP.RawInstance.complexityBitEncoding (L_cofacialPinsProgramAssembly rawGraphPinBitEncoding))
      pinnedNumericGraphEncoding := by
  let code := projectFirst SymPlGH.Problem.CSP.RawInstance.complexityBitEncoding
    (L_cofacialPinsProgramAssembly rawGraphPinBitEncoding)
  let pins := projectSecond SymPlGH.Problem.CSP.RawInstance.complexityBitEncoding
    (L_cofacialPinsProgramAssembly rawGraphPinBitEncoding)
  exact ((SymPlGH.Problem.CSP.RawInstance.variableCountUnaryProgram.comp code).fanout
    (SymPlGH.Problem.CSP.RawInstance.numericBinaryEdgesProgram.comp code)).fanout pins

theorem rawNumericInputProgram_run {d : ℕ} (source : PinnedGraphCode d) :
    rawNumericInputProgram.run (source.val.1.val, source.val.2) =
      ((source.val.1.val.variableCount, codeEdges source), source.val.2) := by
  have h := SymPlGH.Problem.CSP.RawInstance.numericBinaryEdgesProgram_run source.val.1.val
  rw [← numericBinaryEdges_eq_codeEdges, ← h]
  rfl

/-- A pinned graph code with `d` states read as its vertex count, its ordered edge
occurrences and its pins. -/
def pinnedCodeInputProgram (d : ℕ) :
    Program (PinnedGraphCode d) PinnedNumericGraph (pinnedGraphCodeBitEncoding d)
      pinnedNumericGraphEncoding where
  run source := ((source.val.1.val.variableCount, codeEdges source), source.val.2)
  outputSize :=
    PolynomialOutputSize.transport_encoding (fun source => (source.val.1.val, source.val.2))
      (fun source : PinnedGraphCode d =>
        (((source.val.1.val.variableCount, codeEdges source), source.val.2) : PinnedNumericGraph))
      (fun _ => rfl)
      (fun source => by rw [rawNumericInputProgram_run])
      rawNumericInputProgram.outputSize
  polytime :=
    PolytimeComputable.transport_encoding (fun source => (source.val.1.val, source.val.2))
      (fun source : PinnedGraphCode d =>
        (((source.val.1.val.variableCount, codeEdges source), source.val.2) : PinnedNumericGraph))
      (fun _ => rfl)
      (fun source => by rw [rawNumericInputProgram_run])
      rawNumericInputProgram.polytime

@[simp] theorem pinnedCodeInputProgram_run {d : ℕ} (source : PinnedGraphCode d) :
    (pinnedCodeInputProgram d).run source =
      ((source.val.1.val.variableCount, codeEdges source), source.val.2) := rfl

/-- A pinned graph code with `64` states read as its vertex count, its ordered edge
occurrences and its pins. -/
def numericInputProgram :
    Program (PinnedGraphCode 64) PinnedNumericGraph (pinnedGraphCodeBitEncoding 64)
      pinnedNumericGraphEncoding :=
  pinnedCodeInputProgram 64

@[simp] theorem numericInputProgram_run (source : PinnedGraphCode 64) :
    numericInputProgram.run source =
      ((source.val.1.val.variableCount, codeEdges source), source.val.2) := rfl

/-- The evaluator with cofacial pins as one program on pinned graph codes. -/
def cofacialEvaluateProgram :
    Program (PinnedGraphCode 64) ℤ (pinnedGraphCodeBitEncoding 64) intBitEncoding :=
  (cofacialEvaluateNumericProgram.comp numericInputProgram).transport cofacialEvaluate
    (fun _ => rfl)

@[simp] theorem cofacialEvaluateProgram_run (source : PinnedGraphCode 64) :
    cofacialEvaluateProgram.run source = cofacialEvaluate source := rfl

/-- The evaluator with cofacial pins is computable in polynomial time on pinned
graph codes. -/
theorem cofacialEvaluate_polytime :
    PolytimeComputable (pinnedGraphCodeBitEncoding 64) intBitEncoding cofacialEvaluate :=
  cofacialEvaluateProgram.polytime

/-- The value of the label system is computable in polynomial time. -/
theorem labelSystemValue_polytime :
    PolytimeComputable pinnedNumericGraphEncoding intBitEncoding
      fun g => labelSystemValue g.1.1 g.1.2 (pinTable g.1.1 g.2) :=
  labelSystemValueProgram.polytime

/-- The numeric evaluator is computable in polynomial time. -/
theorem cofacialEvaluateNumeric_polytime :
    PolytimeComputable pinnedNumericGraphEncoding intBitEncoding
      fun g => cofacialEvaluateNumeric g.1.1 g.1.2 g.2 :=
  cofacialEvaluateNumericProgram.polytime

end

end SymPlGH.Paper.RealHadamard
