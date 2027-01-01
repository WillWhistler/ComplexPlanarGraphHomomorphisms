module

public import SymPlGH.Problem.GraphMatrixBG.GraphMatrixBGNormalizedGram
public import SymPlGH.Problem.GraphMatrix.GraphMatrixGramSubdivisionExactReduction
public import SymPlGH.Problem.GraphMatrix.GraphMatrixProductFiberMomentCorrect
public import SymPlGH.Problem.GraphMatrix.GraphMatrixOutputSize
public import SymPlGH.Reduction.StructuredFiniteQuery
public import SymPlGH.Problem.GraphMatrix.GraphMatrixParallelEdgeQueryProgram
public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoEquivThickenedPairProgram
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Statement.FieldInverseProgram
public import SymPlGH.Statement.FieldListSumProgram

@[expose] public section

attribute [local simp] Function.swap

/-!
# Exact reduction for diagonal normalization of a graph matrix

Every original edge contributes two copies of itself. Its two endpoints
also contribute the same number of loops, including twice that number
when the edge is a loop. The known nonzero diagonal marker products
index a polynomial-size moment system. Dividing each recovered fibre
by its marker gives the normalized graph value.
-/

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Statement SymPlGH.Core
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open SymPlGH.Problem.CSP
open scoped Classical BigOperators Matrix

noncomputable section

def diagonalEndpointMarker {K : Type*} {d : ℕ} [Mul K]
    (M : Matrix (Fin d) (Fin d) K) : Matrix (Fin d) (Fin d) K :=
  fun i j => M i i * M j j

def diagonalMomentEdgeBlock {n : ℕ}
    (copies : ℕ) (edge : Fin n × Fin n) : List (Fin n × Fin n) :=
  [edge, edge] ++ List.replicate copies (edge.1, edge.1) ++
    List.replicate copies (edge.2, edge.2)

/-- The physical query retains every original vertex. An original loop
is doubled and contributes both endpoint marker lists. -/
def diagonalNormalizationMomentQuery (source : Code) (copies : ℕ) : Code :=
  ofEdges source.val.variableCount
    ((edgesOfCode source).flatMap (diagonalMomentEdgeBlock copies))

private theorem diagonalMomentEdgeBlock_weight
    {K : Type*} [CommSemiring K] {d n : ℕ}
    (M : Matrix (Fin d) (Fin d) K)
    (copies : ℕ) (edge : Fin n × Fin n) (assignment : Fin n → Fin d) :
    edgeWeight M (diagonalMomentEdgeBlock copies edge) assignment =
      M (assignment edge.1) (assignment edge.2) ^ 2 *
        (diagonalEndpointMarker M (assignment edge.1) (assignment edge.2)) ^ copies := by
  simp [edgeWeight, diagonalMomentEdgeBlock, diagonalEndpointMarker, mul_pow, pow_two, mul_assoc]

private theorem diagonalMomentWeight_eq
    {K : Type*} [CommSemiring K] {d n : ℕ}
    (M : Matrix (Fin d) (Fin d) K) (copies : ℕ)
    (edges : List (Fin n × Fin n)) (assignment : Fin n → Fin d) :
    edgeWeight M (edges.flatMap (diagonalMomentEdgeBlock copies)) assignment =
      edgeWeight (fun i j => M i j ^ 2) edges assignment *
        (edgeWeight (diagonalEndpointMarker M) edges assignment) ^ copies := by
  induction edges with
  | nil => simp [edgeWeight]
  | cons edge edges ih =>
    have happ (xs ys : List (Fin n × Fin n)) :
        edgeWeight M (xs ++ ys) assignment =
          edgeWeight M xs assignment * edgeWeight M ys assignment := by
      simp [edgeWeight, List.prod_append]
    rw [List.flatMap_cons, happ, diagonalMomentEdgeBlock_weight, ih]
    simp only [edgeWeight, List.map_cons, List.prod_cons, mul_pow]
    ring

/-- Literal query answers give the moments of the endpoint-diagonal
product with one squared original edge factor per occurrence. -/
theorem diagonalNormalizationMomentQuery_value
    {K : Type*} [CommSemiring K] {d : ℕ}
    (M : Matrix (Fin d) (Fin d) K) (source : Code) (copies : ℕ) :
    value M (diagonalNormalizationMomentQuery source copies) =
      ∑ assignment : Fin source.val.variableCount → Fin d,
        edgeWeight (fun i j => M i j ^ 2) (edgesOfCode source) assignment *
          (graphProductNode (diagonalEndpointMarker M) source assignment) ^ copies := by
  calc
    _ = ∑ assignment : Fin source.val.variableCount → Fin d,
        edgeWeight M ((edgesOfCode source).flatMap (diagonalMomentEdgeBlock copies)) assignment :=
          value_ofEdges_eq_list M _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro assignment _
      exact diagonalMomentWeight_eq M copies (edgesOfCode source) assignment

abbrev U_graphMatrixBGDiagonalNormalizeFiniteQuery := unaryNatBitEncoding
private abbrev N := natBitEncoding
abbrev GraphMatrixBGDiagonalNormalizeFiniteQuery.C := RawConstraint.bitEncoding
open GraphMatrixBGDiagonalNormalizeFiniteQuery
abbrev GraphMatrixBGDiagonalNormalizeFiniteQuery.CList := listBitEncoding C
abbrev LoopInput := prodBitEncoding U_graphMatrixBGDiagonalNormalizeFiniteQuery C
abbrev RawFields_graphMatrixBGDiagonalNormalizeFiniteQuery := prodBitEncoding U_graphMatrixBGDiagonalNormalizeFiniteQuery CList
abbrev GraphMatrixBGDiagonalNormalizeFiniteQuery.SourcePair := prodBitEncoding RawInstance.complexityBitEncoding U_graphMatrixBGDiagonalNormalizeFiniteQuery

private def rawDiagonalMomentBlock (copies : ℕ) (edge : RawConstraint) :
    List RawConstraint :=
  [edge, edge] ++
    List.replicate copies ⟨0, [edge.scope[0]?.getD 0, edge.scope[0]?.getD 0]⟩ ++
    List.replicate copies ⟨0, [edge.scope[1]?.getD 0, edge.scope[1]?.getD 0]⟩

def rawDiagonalMomentBlockProgram :
    Program (ℕ × RawConstraint) (List RawConstraint) LoopInput CList := by
  let edge := projectSecond U_graphMatrixBGDiagonalNormalizeFiniteQuery C
  let copies := projectFirst U_graphMatrixBGDiagonalNormalizeFiniteQuery C
  let original :=
    listFixedPrograms LoopInput C [edge, edge]
  let vertex (position : ℕ) := (rawEndpointProgram position).comp edge
  let loops (position : ℕ) :=
    rawParallelEdgeCopiesProgram.comp
      (((singletonFramedList C).comp
          (rawEqualityEdgeProgram.comp ((vertex position).fanout (vertex position)))).fanout copies)
  let append := appendFramedList C
  exact append.comp ((append.comp (original.fanout (loops 0))).fanout (loops 1))

private theorem rawDiagonalMomentBlockProgram_run (copies : ℕ) (edge : RawConstraint) :
    rawDiagonalMomentBlockProgram.run (copies, edge) = rawDiagonalMomentBlock copies edge := by
  simp [rawDiagonalMomentBlockProgram, rawDiagonalMomentBlock, rawParallelEdgeCopies]

def rawDiagonalMomentFieldsProgram :
    Program (RawInstance × ℕ) (ℕ × List RawConstraint) SourcePair RawFields_graphMatrixBGDiagonalNormalizeFiniteQuery := by
  let source := projectFirst RawInstance.complexityBitEncoding U_graphMatrixBGDiagonalNormalizeFiniteQuery
  let copies := projectSecond RawInstance.complexityBitEncoding U_graphMatrixBGDiagonalNormalizeFiniteQuery
  let fields := rawIndependentSetSourceFieldsProgram.comp source
  let vertices := (projectFirst U_graphMatrixBGDiagonalNormalizeFiniteQuery CList).comp fields
  let edges := (projectSecond U_graphMatrixBGDiagonalNormalizeFiniteQuery CList).comp fields
  let rows := (retainedWordRow rawDiagonalMomentBlockProgram).comp (copies.fanout edges)
  exact vertices.fanout ((flattenFramedList C).comp rows)

private theorem rawDiagonalMomentFieldsProgram_run (source : RawInstance) (copies : ℕ) :
    rawDiagonalMomentFieldsProgram.run (source, copies) =
      (source.variableCount, source.constraints.flatMap (rawDiagonalMomentBlock copies)) := by
  simp [rawDiagonalMomentFieldsProgram, List.flatMap_def, rawDiagonalMomentBlockProgram_run]

private def diagonalMomentRawEdge {n : ℕ} (edge : Fin n × Fin n) : RawConstraint :=
  ⟨0, [edge.1.val, edge.2.val]⟩

theorem rawDiagonalMomentFields_eq_checked (source : Code) (copies : ℕ) :
    rawDiagonalMomentFieldsProgram.run (source.val, copies) =
      (diagonalNormalizationMomentQuery source copies).val.serialise := by
  rw [rawDiagonalMomentFieldsProgram_run]
  have hsrc : source.val.constraints = (edgesOfCode source).map diagonalMomentRawEdge := by
    exact congrArg (fun input : Code => input.val.constraints) (ofEdges_edgesOfCode source).symm
  have hblock (edge : Fin source.val.variableCount × Fin source.val.variableCount) :
      rawDiagonalMomentBlock copies (diagonalMomentRawEdge edge) =
        (diagonalMomentEdgeBlock copies edge).map diagonalMomentRawEdge := by
    rcases edge with ⟨a, b⟩
    simp [rawDiagonalMomentBlock, diagonalMomentEdgeBlock, diagonalMomentRawEdge]
  change (source.val.variableCount, source.val.constraints.flatMap (rawDiagonalMomentBlock copies)) =
    (source.val.variableCount,
      ((edgesOfCode source).flatMap (diagonalMomentEdgeBlock copies)).map diagonalMomentRawEdge)
  rw [hsrc, List.flatMap_map, List.map_flatMap]
  exact congrArg (fun f => (source.val.variableCount, (edgesOfCode source).flatMap f)) (funext hblock)

/-- Paid graph writer for every unary marker exponent. -/
def diagonalNormalizationMomentQueryProgram :
    Program (Code × ℕ) Code (prodBitEncoding bitEncoding U_graphMatrixBGDiagonalNormalizeFiniteQuery) bitEncoding := by
  refine Program.ofPolytime _ _ (fun input => diagonalNormalizationMomentQuery input.1 input.2) ?_
  apply PolytimeComputable.transport_encoding
    (inputMap := fun input : Code × ℕ => (input.1.val, input.2))
    (function := fun input : Code × ℕ => diagonalNormalizationMomentQuery input.1 input.2)
    (raw := rawDiagonalMomentFieldsProgram.polytime)
  · intro _
    rfl
  · rintro ⟨source, copies⟩
    exact congrArg RawFields_graphMatrixBGDiagonalNormalizeFiniteQuery.encode (rawDiagonalMomentFields_eq_checked source copies)

/-- `diagonalNormalizationMomentQueryProgram` computes `diagonalNormalizationMomentQuery`. -/
@[simp] theorem diagonalNormalizationMomentQueryProgram_run (source : Code) (copies : ℕ) :
    diagonalNormalizationMomentQueryProgram.run (source, copies) =
      diagonalNormalizationMomentQuery source copies := rfl

def diagonalNormalizationRows
    {d : ℕ} (P : Presentation d) (M : Matrix (Fin d) (Fin d) P.K) :
    Program Code (List Code) bitEncoding (listBitEncoding bitEncoding) := by
  let nodes := graphCandidateProductsProgram P (diagonalEndpointMarker M)
  let indices := (framedUnaryIndices P.bitEncoding).comp nodes
  let copies := (mapFramedList successorUnary).comp indices
  exact (retainedWordRow diagonalNormalizationMomentQueryProgram).comp
    ((Program.identity bitEncoding).fanout copies)

private theorem diagonalNormalizationRows_run
    {d : ℕ} (P : Presentation d) (M : Matrix (Fin d) (Fin d) P.K)
    (source : Code) :
    (diagonalNormalizationRows P M).run source =
      (List.range ((graphCandidateProductsProgram P (diagonalEndpointMarker M)).run source).length).map
        (fun index => diagonalNormalizationMomentQuery source (index + 1)) := by
  simp [diagonalNormalizationRows, List.map_map, Function.comp_def]

def diagonalNormalizationRecovery
    {d : ℕ} (P : Presentation d) (M : Matrix (Fin d) (Fin d) P.K) :
    Program (Code × List P.K) P.K
      (prodBitEncoding bitEncoding (listBitEncoding P.bitEncoding)) P.bitEncoding := by
  let coeffs := graphProductFiberMomentRecoveryProgram P (diagonalEndpointMarker M)
  let nodes := (graphCandidateProductsProgram P (diagonalEndpointMarker M)).comp
    (projectFirst bitEncoding (listBitEncoding P.bitEncoding))
  let pairs := (zipFramedListsWithDefault P.bitEncoding P.bitEncoding 0).comp
    (coeffs.fanout nodes)
  exact P.fieldListSum.comp ((mapFramedList P.divisionProgram).comp pairs)

private theorem diagonalMarkerNode_ne_zero
    {K : Type*} [Field K] {d n : ℕ} (M : Matrix (Fin d) (Fin d) K)
    (hdiag : ∀ i, M i i ≠ 0)
    (edges : List (Fin n × Fin n)) (assignment : Fin n → Fin d) :
    edgeWeight (diagonalEndpointMarker M) edges assignment ≠ 0 := by
  induction edges with
  | nil => simp [edgeWeight]
  | cons edge edges ih =>
    change M (assignment edge.1) (assignment edge.1) *
      M (assignment edge.2) (assignment edge.2) *
        edgeWeight (diagonalEndpointMarker M) edges assignment ≠ 0
    exact mul_ne_zero (mul_ne_zero (hdiag _) (hdiag _)) ih

private theorem diagonalNormalizedSquare_edgeWeight
    {K : Type*} [Field K] {d n : ℕ} (M : Matrix (Fin d) (Fin d) K)
    (edges : List (Fin n × Fin n)) (assignment : Fin n → Fin d) :
    edgeWeight (diagonalNormalizedSquare M) edges assignment =
      edgeWeight (fun i j => M i j ^ 2) edges assignment /
        edgeWeight (diagonalEndpointMarker M) edges assignment := by
  induction edges with
  | nil => simp [edgeWeight]
  | cons edge edges ih =>
    simp only [edgeWeight, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih]
    simp only [diagonalNormalizedSquare, diagonalEndpointMarker, div_mul_div_comm]

set_option maxHeartbeats 2000000 in
theorem diagonalNormalizationRecovery_correct
    {d : ℕ} (P : Presentation d) (M : Matrix (Fin d) (Fin d) P.K)
    (hdiag : ∀ i, M i i ≠ 0) (source : Code) :
    (diagonalNormalizationRecovery P M).run
        (source, ((diagonalNormalizationRows P M).run source).map (value M)) =
      value (diagonalNormalizedSquare M) source := by
  let A := Fin source.val.variableCount → Fin d
  let marker := diagonalEndpointMarker M
  let nodes := (graphCandidateProductsProgram P marker).run source
  let node : A → P.K := graphProductNode marker source
  let weight : A → P.K := edgeWeight (fun i j => M i j ^ 2) (edgesOfCode source)
  have hnodup : nodes.Nodup := graphCandidateProductsProgram_nodup P marker source
  have hnodeNonzero (assignment : A) : node assignment ≠ 0 :=
    diagonalMarkerNode_ne_zero M hdiag (edgesOfCode source) assignment
  have hmem (assignment : A) : node assignment ∈ nodes := by
    change graphProductNode marker source assignment ∈ (graphCandidateProductsProgram P marker).run source
    rw [graphCandidateProductsProgram_run]
    exact graphProductNode_mem_candidateProducts P marker source assignment (hnodeNonzero assignment)
  have hnonzero (v : P.K) (hv : v ∈ nodes) : v ≠ 0 := by
    change v ∈ (graphCandidateProductsProgram P marker).run source at hv
    rw [graphCandidateProductsProgram_run] at hv
    exact (P.mem_distinctNonzeroCandidateProducts_iff (matrixEntryRow marker) _ v).mp hv |>.1
  let moments := ((diagonalNormalizationRows P M).run source).map (value M)
  have hmoments : moments =
      List.ofFn fun j : Fin nodes.length => ∑ assignment : A,
        weight assignment * node assignment ^ (j.val + 1) := by
    change ((diagonalNormalizationRows P M).run source).map (value M) = _
    rw [diagonalNormalizationRows_run]
    apply List.ext_getElem
    · rw [List.length_map, List.length_map, List.length_range, List.length_ofFn]
    · intro index hi hj
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      exact diagonalNormalizationMomentQuery_value M source (index + 1)
  have hcoeffs : (graphProductFiberMomentRecoveryProgram P marker).run (source, moments) =
      List.ofFn fun j : Fin nodes.length => momentFiberWeight node weight (nodes.get j) := by
    rw [graphProductFiberMomentRecoveryProgram_run, hmoments]
    exact P.positiveMomentCountRecoveryProgram_correct node weight nodes hnodup
      (fun assignment _ => hmem assignment) hnonzero
  let coeffs := List.ofFn fun j : Fin nodes.length => momentFiberWeight node weight (nodes.get j)
  have hquotients :
      (((zipFramedListsWithDefault P.bitEncoding P.bitEncoding (0 : P.K)).run (coeffs, nodes)).map
        P.divisionProgram.run) =
      List.ofFn fun j : Fin nodes.length => momentFiberWeight node weight (nodes.get j) / nodes.get j := by
    rw [zipFramedListsWithDefault_eq_zip_of_length_eq P.bitEncoding P.bitEncoding _ _ _
      (by simp [coeffs])]
    apply List.ext_getElem
    · simp [coeffs]
    · intro index hi hj
      have hindex : index < nodes.length := by simpa [coeffs] using hi
      simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, coeffs,
        Presentation.divisionProgram_run]
      rfl
  change P.fieldListSum.run
      (((zipFramedListsWithDefault P.bitEncoding P.bitEncoding (0 : P.K)).run
        ((graphProductFiberMomentRecoveryProgram P marker).run (source, moments), nodes)).map
        P.divisionProgram.run) = _
  rw [hcoeffs]
  rw [hquotients]
  change (List.ofFn fun j : Fin nodes.length =>
    momentFiberWeight node weight (nodes.get j) / nodes.get j).sum = _
  rw [List.sum_ofFn, ← nodupList_sum_toFinset_eq_sum_get nodes hnodup
    (fun v => momentFiberWeight node weight v / v)]
  have hsubset : momentNodeSet node ⊆ nodes.toFinset := by
    intro v hv
    obtain ⟨assignment, _, rfl⟩ := Finset.mem_image.mp hv
    exact List.mem_toFinset.mpr (hmem assignment)
  calc
    _ = ∑ v ∈ momentNodeSet node, momentFiberWeight node weight v / v := by
      symm
      apply Finset.sum_subset hsubset
      intro v _ hnot
      have hzero : momentFiberWeight node weight v = 0 := by
        unfold momentFiberWeight
        apply Finset.sum_eq_zero
        intro assignment ha
        exact (hnot (Finset.mem_image.mpr
          ⟨assignment, Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩)).elim
      simp [hzero]
    _ = ∑ assignment : A, weight assignment / node assignment := by
      simpa only [div_eq_mul_inv] using sum_momentFiberWeight_mul node weight (fun v => v⁻¹)
    _ = value (diagonalNormalizedSquare M) source := by
      conv_rhs => rw [← ofEdges_edgesOfCode source]
      rw [value_ofEdges_eq_list (fun i j => diagonalNormalizedSquare M i j)]
      apply Finset.sum_congr rfl
      intro assignment _
      exact (diagonalNormalizedSquare_edgeWeight M (edgesOfCode source) assignment).symm

/-- A diagonal-normalized graph value is determined by a paid finite
row of original-matrix loop queries. The two exact value encodings
are the same fixed rational-coordinate field. -/
def diagonalNormalizationExactFiniteQuery
    {d : ℕ} (P : Presentation d) (M : Matrix (Fin d) (Fin d) P.K)
    (hdiag : ∀ i, M i i ≠ 0) :
    StructuredFiniteQuery bitEncoding bitEncoding P.bitEncoding P.bitEncoding
      (value (diagonalNormalizedSquare M)) (value M) where
  queries := (diagonalNormalizationRows P M).run
  recover source answers := (diagonalNormalizationRecovery P M).run (source, answers)
  correct := diagonalNormalizationRecovery_correct P M hdiag
  queryProgram := diagonalNormalizationRows P M
  recoveryProgram := diagonalNormalizationRecovery P M
  queryProgram_run _ := rfl
  recoveryProgram_run _ := rfl

/-- The normalized positive Gram can be evaluated by an oracle for
the original matrix via two costed reductions in its original field. -/
def normalizedGramExactFiniteQuery
    {d : ℕ} (P : Presentation d) (M : Matrix (Fin d) (Fin d) P.K)
    (hdiag : ∀ i, (M * Mᵀ) i i ≠ 0) :
    StructuredFiniteQuery bitEncoding bitEncoding P.bitEncoding P.bitEncoding
      (value (diagonalNormalizedSquare (M * Mᵀ))) (value M) :=
  (gramSubdivisionExactFiniteQuery P M).comp (diagonalNormalizationExactFiniteQuery P _ hdiag)

/-- The standard adaptive oracle model transfers hardness from the
diagonal-normalized row Gram to the original unrestricted matrix. -/
theorem graphMatrixStructuredTuringHard_of_normalizedGram
    {d : ℕ} (P : Presentation d) (M : Matrix (Fin d) (Fin d) P.K)
    (hdiag : ∀ i, (M * Mᵀ) i i ≠ 0)
    (hard : GraphMatrixStructuredTuringHard P (diagonalNormalizedSquare (M * Mᵀ))) :
    GraphMatrixStructuredTuringHard P M := by
  intro problem
  obtain ⟨outer⟩ := hard problem
  exact ⟨outer.compOfOracleOutputSize
    (normalizedGramExactFiniteQuery P M hdiag) []
    (graphMatrixValue_polynomialOutputSize P M)⟩

end
end SymPlGH.Problem.GraphMatrix
