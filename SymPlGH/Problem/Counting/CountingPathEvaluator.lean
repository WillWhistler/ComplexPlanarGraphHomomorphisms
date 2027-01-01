module

public import SymPlGH.Problem.Counting.CountingPathProblem
public import SymPlGH.Problem.GraphMatrix.GraphMatrixDirectedBipartiteEndpointProgram
public import SymPlGH.Problem.GraphMatrix.GraphMatrixThreeStateMarkerQueryRowProgram
public import SymPlGH.Problem.Public.PublicActiveLocalCodeProgram
public import SymPlGH.Problem.Public.PublicLocalCodeAlignment
public import SymPlGH.Problem.EdgeScaleAlgorithm
public import SymPlGH.Complexity.Structured.EncodeAsBits
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.UnaryArithmetic
public import SymPlGH.Complexity.Structured.UnaryConversion
public import SymPlGH.Complexity.Structured.UnaryBoundedSubtraction
public import PlanarHom.BoundedPolynomialEvaluationMachines

/-!
# The graph evaluator from counting

See Theorem 39.5. The input words of the path-counting problem are written in polynomial time from the
checked local code of a public plane graph (`graphWordProgram`). Under `CountingCollapse` their counts are computed
in polynomial time; the coordinates of the value are the differences of the counts at the two parities divided by
`D₀ D ^ l`, and fixed-field arithmetic assembles the value (`hasPolynomialTimeAlgorithm_of_collapse`). So under a
collapse every planar GH problem is in polynomial time, and it is hard (`hard_of_collapse`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement.CountingEvaluation

open PlanarCounting.Statement SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Problem.GraphMatrix
open scoped BigOperators

section Writer

/-- The padded binary block of a natural `v` of width `b`, from `(v, b)` with `b` in unary. -/
def fixedBitsProgram :
    Program (ℕ × ℕ) (List Bool) (prodBitEncoding natBitEncoding unaryNatBitEncoding)
      (listBitEncoding boolBitEncoding) :=
  let I := prodBitEncoding natBitEncoding unaryNatBitEncoding
  let enc : Program (ℕ × ℕ) (List Bool) I (listBitEncoding boolBitEncoding) :=
    (frameBoolList.comp (encodeAsBits natBitEncoding)).comp (projectFirst natBitEncoding unaryNatBitEncoding)
  let padCount : Program (ℕ × ℕ) ℕ I unaryNatBitEncoding :=
    boundedUnarySubtract.comp (((lengthFramedList boolBitEncoding).comp enc).fanout
      (projectSecond natBitEncoding unaryNatBitEncoding))
  let pad : Program (ℕ × ℕ) (List Bool) I (listBitEncoding boolBitEncoding) :=
    (repeatFramedListByUnary boolBitEncoding).comp
      ((constant I (listBitEncoding boolBitEncoding) [false]).fanout padCount)
  ((appendFramedList boolBitEncoding).comp (enc.fanout pad)).transport (fun p => fixedBits p.2 p.1) (by
    rintro ⟨v, b⟩
    simp only [pad, padCount, enc, Program.comp_run, Program.fanout_run, appendFramedList_run,
      projectFirst_run, projectSecond_run, encodeAsBits_run, frameBoolList_run, lengthFramedList_run,
      boundedUnarySubtract_run, repeatFramedListByUnary_run, constant_run, flatten_replicate_singleton, fixedBits])

variable {q : ℕ} (P : Presentation q)

/-- The values `n, j, s, l`, the sources and the targets of a checked local graph code. -/
def graphValsProgram (j s : ℕ) : Program Code (List ℕ) bitEncoding (listBitEncoding natBitEncoding) :=
  let srcs := endpointRowProgram 0
  let dsts := endpointRowProgram 1
  let nB := unaryToBinary.comp threeStateMarkerVertexCountUnaryProgram
  let lB := (lengthFramedList natBitEncoding).comp srcs
  let cons (head : Program Code ℕ bitEncoding natBitEncoding)
      (tail : Program Code (List ℕ) bitEncoding (listBitEncoding natBitEncoding)) :
      Program Code (List ℕ) bitEncoding (listBitEncoding natBitEncoding) :=
    (consFramedList natBitEncoding).comp (head.fanout tail)
  cons nB (cons (constant bitEncoding natBitEncoding j) (cons (constant bitEncoding natBitEncoding s)
    (cons lB ((appendFramedList natBitEncoding).comp (srcs.fanout dsts)))))

theorem graphValsProgram_run (j s : ℕ) (code : Code) :
    (graphValsProgram j s).run code =
      [code.val.variableCount, j, s, ((endpointRowProgram 0).run code).length] ++
        (endpointRowProgram 0).run code ++ (endpointRowProgram 1).run code := by
  simp [graphValsProgram, Program.comp_run, Program.fanout_run, consFramedList_run, appendFramedList_run,
    constant_run, lengthFramedList_run, unaryToBinary_run, threeStateMarkerVertexCountUnaryProgram_run]

/-- The width `n + l + dim + 2` in unary. -/
def graphWidthProgram : Program Code ℕ bitEncoding unaryNatBitEncoding :=
  addUnary.comp ((addUnary.comp (threeStateMarkerVertexCountUnaryProgram.fanout
    ((framedListLengthUnary natBitEncoding).comp (endpointRowProgram 0)))).fanout
      (constant bitEncoding unaryNatBitEncoding (P.field.dimension + 2)))

theorem graphWidthProgram_run (code : Code) :
    (graphWidthProgram P).run code =
      code.val.variableCount + ((endpointRowProgram 0).run code).length + P.field.dimension + 2 := by
  simp [graphWidthProgram, Program.comp_run, Program.fanout_run, addUnary_run, constant_run,
    framedListLengthUnary_run, threeStateMarkerVertexCountUnaryProgram_run]
  ring

/-- **The input word of the path-counting problem at a checked local graph code.** -/
def graphWordProgram (j s : ℕ) : Program Code (List Bool) bitEncoding bitstringEncoding :=
  let blocks : Program Code (List (List Bool)) bitEncoding (listBitEncoding (listBitEncoding boolBitEncoding)) :=
    (mapFramedList fixedBitsProgram).comp
      ((attachRetainedToFramedList natBitEncoding unaryNatBitEncoding).comp
        ((graphValsProgram j s).fanout (graphWidthProgram P)))
  let flat := (flattenFramedList boolBitEncoding).comp blocks
  let head : Program Code (List Bool) bitEncoding (listBitEncoding boolBitEncoding) :=
    (repeatFramedListByUnary boolBitEncoding).comp
      ((constant bitEncoding (listBitEncoding boolBitEncoding) [true]).fanout (graphWidthProgram P))
  let rest : Program Code (List Bool) bitEncoding (listBitEncoding boolBitEncoding) :=
    (consFramedList boolBitEncoding).comp ((constant bitEncoding boolBitEncoding false).fanout flat)
  unframeBoolList.comp ((appendFramedList boolBitEncoding).comp (head.fanout rest))

theorem graphWordProgram_run (j s : ℕ) (code : Code) :
    (graphWordProgram P j s).run code =
      inputWord (code.val.variableCount + ((endpointRowProgram 0).run code).length + P.field.dimension + 2)
        ([code.val.variableCount, j, s, ((endpointRowProgram 0).run code).length] ++
          (endpointRowProgram 0).run code ++ (endpointRowProgram 1).run code) := by
  simp only [graphWordProgram, Program.comp_run, Program.fanout_run, unframeBoolList_run, appendFramedList_run,
    repeatFramedListByUnary_run, constant_run, consFramedList_run, flattenFramedList_run, mapFramedList_run,
    attachRetainedToFramedList_run, graphValsProgram_run, graphWidthProgram_run, flatten_replicate_singleton,
    List.map_map, inputWord]
  rfl

end Writer

section Public

variable {q : ℕ} (P : Presentation q)

/-- The source of an edge occurrence of a public plane graph. -/
def inputSrc (input : PlaneGraphInput) : Fin input.val.edges.length → Fin input.val.vertices :=
  (input.val.toGraph (Classical.choose input.property)).src

/-- The target of an edge occurrence of a public plane graph. -/
def inputDst (input : PlaneGraphInput) : Fin input.val.edges.length → Fin input.val.vertices :=
  (input.val.toGraph (Classical.choose input.property)).dst

theorem value_eq_graphValue (input : PlaneGraphInput) :
    value P input = graphValue P input.val.vertices input.val.edges.length (inputSrc input) (inputDst input) :=
  rfl

theorem endpointRow_zero_local (input : PlaneGraphInput) :
    (endpointRowProgram 0).run (PlaneGraphInput.toLocalGraphCode input) =
      List.ofFn fun t => (inputSrc input t : ℕ) := by
  rw [endpointRowProgram_source, PlaneGraphInput.edgesOfCode_toLocalGraphCode, publicEndpointRow]
  erw [List.map_ofFn]
  rfl

theorem endpointRow_one_local (input : PlaneGraphInput) :
    (endpointRowProgram 1).run (PlaneGraphInput.toLocalGraphCode input) =
      List.ofFn fun t => (inputDst input t : ℕ) := by
  rw [endpointRowProgram_target, PlaneGraphInput.edgesOfCode_toLocalGraphCode, publicEndpointRow]
  erw [List.map_ofFn]
  rfl

theorem graphWordProgram_local (j s : ℕ) (input : PlaneGraphInput) :
    (graphWordProgram P j s).run (PlaneGraphInput.toLocalGraphCode input) =
      graphWord P input.val.vertices input.val.edges.length (inputSrc input) (inputDst input) j s := by
  rw [graphWordProgram_run, endpointRow_zero_local, endpointRow_one_local,
    PlaneGraphInput.toLocalGraphCode_vertexCount, graphWord, List.length_ofFn]

/-- The count of the path-counting problem at the input word of a public plane graph, as a structured program
under `CountingCollapse`. -/
def publicCountProgram (collapse : CountingCollapse) (j s : ℕ) :
    Program PlaneGraphInput ℕ publicInputBits.toFinEncoding natBitEncoding :=
  ((countProgramOfCollapse collapse (pathCountingProblem P)).comp (graphWordProgram P j s)).comp
    publicLocalGraphCodeProgram

theorem publicCountProgram_run (collapse : CountingCollapse) (j s : ℕ) (input : PlaneGraphInput) :
    (publicCountProgram P collapse j s).run input =
      (pathCountingProblem P).count
        (graphWord P input.val.vertices input.val.edges.length (inputSrc input) (inputDst input) j s) := by
  rw [publicCountProgram, Program.comp_run, Program.comp_run, publicLocalGraphCodeProgram_run,
    graphWordProgram_local, countProgram_of_collapse_run]

/-- The numerator of the coordinate `j` of the value: the difference of the two counts. -/
def coordNumerator (j : Fin P.field.dimension) (input : PlaneGraphInput) : ℚ :=
  ((pathCountingProblem P).count
      (graphWord P input.val.vertices input.val.edges.length (inputSrc input) (inputDst input) j 0) : ℚ) -
    ((pathCountingProblem P).count
      (graphWord P input.val.vertices input.val.edges.length (inputSrc input) (inputDst input) j 1) : ℚ)

theorem coordinates_value (input : PlaneGraphInput) :
    (algebraMap ℚ P.field.K ((unitScale P : ℚ) * (tableScale P : ℚ) ^ input.val.edges.length)) * value P input =
      P.field.coordinates.symm fun j => coordNumerator P j input := by
  apply P.field.coordinates.injective
  rw [LinearEquiv.apply_symm_apply, ← Algebra.smul_def, map_smul]
  funext j
  have h := scaled_coordinate_eq_count_sub P input.val.vertices input.val.edges.length (inputSrc input)
    (inputDst input) j
  rw [Pi.smul_apply, smul_eq_mul, value_eq_graphValue, h, coordNumerator]
  push_cast
  ring

end Public

section FP

open PlanarHom.Complexity

variable {q : ℕ} (P : Presentation q)

theorem fp_count (collapse : CountingCollapse) (j s : ℕ) :
    FP publicInputBits PlanarHom.Complexity.BitEncoding.nat (fun input : PlaneGraphInput =>
      (pathCountingProblem P).count
        (graphWord P input.val.vertices input.val.edges.length (inputSrc input) (inputDst input) j s)) := by
  have h := (publicCountProgram P collapse j s).polytime
  have e : (publicCountProgram P collapse j s).run = fun input : PlaneGraphInput =>
      (pathCountingProblem P).count
        (graphWord P input.val.vertices input.val.edges.length (inputSrc input) (inputDst input) j s) :=
    funext (publicCountProgram_run P collapse j s)
  rw [e] at h
  exact h

theorem fp_coordNumerator (collapse : CountingCollapse) (j : Fin P.field.dimension) :
    FP publicInputBits PlanarHom.Complexity.BitEncoding.rat (coordNumerator P j) := by
  have h0 := (fp_count P collapse j 0).comp PlanarHom.BoundedPolynomialEvaluationMachines.fp_natCast
  have h1 := (fp_count P collapse j 1).comp PlanarHom.BoundedPolynomialEvaluationMachines.fp_natCast
  exact ((h0.pair h1).comp PlanarHom.RationalCircuits.fp_rational_subtraction).congr fun input => rfl

/-- **Under `CountingCollapse` every planar GH problem has a polynomial-time algorithm** (for Theorem 39.5):
the coordinates of the value are differences of two counts of the path-counting problem, divided by `D₀ D ^ l`. -/
theorem hasPolynomialTimeAlgorithm_of_collapse (collapse : CountingCollapse) {q : ℕ} (P : Presentation q) :
    HasPolynomialTimeAlgorithm P := by
  let F := numberFieldEncoding P.field.planarHomBasis
  have hY : FP publicInputBits F (fun input : PlaneGraphInput =>
      P.field.coordinates.symm fun j => coordNumerator P j input) := by
    refine PlanarHom.FixedFieldArithmetic.fp_of_coordinates P.field.planarHomBasis _ _ fun j => ?_
    refine (fp_coordNumerator P collapse j).congr fun input => ?_
    rw [P.field.planarHomBasis_coordinates, LinearEquiv.apply_symm_apply]
  have hpow : FP publicInputBits F (fun input : PlaneGraphInput =>
      (algebraMap ℚ P.field.K (tableScale P : ℚ)) ^ input.val.edges.length) :=
    fp_publicEdgeCount.comp
      (PlanarHom.FixedPowerMachines.fp_power P.field.planarHomBasis (algebraMap ℚ P.field.K (tableScale P : ℚ)))
  have hden : FP publicInputBits F (fun input : PlaneGraphInput =>
      algebraMap ℚ P.field.K ((unitScale P : ℚ) * (tableScale P : ℚ) ^ input.val.edges.length)) :=
    (((fp_const publicInputBits F (algebraMap ℚ P.field.K (unitScale P : ℚ))).pair hpow).comp
      (PlanarHom.FixedFieldArithmetic.fp_multiplication P.field.planarHomBasis)).congr fun input => by
        simp [map_mul, map_pow]
  have hval : FP publicInputBits F (value P) := by
    refine ((hY.pair hden).comp (PlanarHom.FixedFieldArithmetic.fp_division P.field.planarHomBasis)).congr
      fun input => ?_
    simp only [Function.comp_apply]
    rw [← coordinates_value]
    have hne : algebraMap ℚ P.field.K ((unitScale P : ℚ) * (tableScale P : ℚ) ^ input.val.edges.length) ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (algebraMap ℚ P.field.K).injective]
      have := unitScale_pos P
      have := tableScale_pos P
      positivity
    field_simp
  exact hasPolynomialTimeAlgorithm_of_fp_publicValue P hval

end FP

end SymPlGH.GHStatement.CountingEvaluation
