module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWMarkedDiagonalSource
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWDiagonalFiniteQuery
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWStarterColumnProgram

/-!
# Interpolation on the official marked diagonal source

The compiler parses the actual number of marked occurrences, prints
the three finisher columns, and selects and recovers a batch. A caller
supplies a physical query writer realizing each exact starter-finished
diagonal table.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact
open scoped Matrix

noncomputable section

/-- The number of starter copies requested by a selected index is
paid for by the number of actual marked rows in the source. -/
def guoWilliamsMarkedDiagonalStarterMarkersProgram (P : Presentation 2)
    (valueZero valueOne : P.K) :
    let Q := guoWilliamsMarkedDiagonalPresentation P valueZero valueOne
    Program (PlaneInput Q × ℕ) (List Unit)
      (prodBitEncoding (planeInputBitEncoding Q) natBitEncoding)
      (listBitEncoding unitBitEncoding) := by
  let Q := guoWilliamsMarkedDiagonalPresentation P valueZero valueOne
  let source := projectFirst (planeInputBitEncoding Q) natBitEncoding
  let index := projectSecond (planeInputBitEncoding Q) natBitEncoding
  let cap := guoWilliamsStarterBatchWidthProgram.comp
    ((guoWilliamsMarkedDiagonalDegreeProgram P valueZero valueOne).comp source)
  exact unaryMarkers.comp (boundedBinaryToUnary.comp (index.fanout cap))

/-- For batch index `i`, the marked diagonal starter marker program returns `i` markers. -/
theorem guoWilliamsMarkedDiagonalStarterMarkersProgram_exact (P : Presentation 2)
    (valueZero valueOne : P.K)
    (source : PlaneInput (guoWilliamsMarkedDiagonalPresentation P valueZero valueOne))
    (i : Fin (guoWilliamsStarterBatchWidth (guoWilliamsMarkedDiagonalDegree P.palette source.val))) :
    (guoWilliamsMarkedDiagonalStarterMarkersProgram P valueZero valueOne).run (source, i.val) =
      List.replicate i.val () := by
  unfold guoWilliamsMarkedDiagonalStarterMarkersProgram
  simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    guoWilliamsStarterBatchWidthProgram_run, guoWilliamsMarkedDiagonalDegreeProgram_exact,
    boundedBinaryToUnary_run_of_le _ _ i.isLt.le]
  rfl

def withSourceValue
    {S T V W : Type} {sBits : BitEncoding S} {tBits : BitEncoding T}
    {vBits : BitEncoding V} {wBits : BitEncoding W}
    {before after : S → V} {target : T → W}
    (q : StructuredFiniteQuery sBits tBits vBits wBits before target) (same : before = after) :
    StructuredFiniteQuery sBits tBits vBits wBits after target where
  queries := q.queries
  recover := q.recover
  correct input := (q.correct input).trans (congrFun same input)
  queryProgram := q.queryProgram
  recoveryProgram := q.recoveryProgram
  queryProgram_run := q.queryProgram_run
  recoveryProgram_run := q.recoveryProgram_run

/-- Compile marked diagonal interpolation from exact precomputed
three-coordinate columns and their physical query entry. -/
def guoWilliamsMarkedDiagonalFiniteQueryFromColumns (P : Presentation 2) (valueZero valueOne : P.K)
    (coordinate : ℕ → Fin 3 → P.K) (finisher : Fin 3 → Matrix (Fin 2) (Fin 3) P.K)
    (columnBatch : Program ℕ (GuoWilliamsFinisherSlopeBatch P)
      unaryNatBitEncoding (guoWilliamsFinisherSlopeBatchEncoding P))
    (columnExact : ∀ n,
      let row (label : Fin 3) := guoWilliamsFinisherColumnRows P (finisher label)
        (fun i : Fin (guoWilliamsStarterBatchWidth n) => coordinate i.val)
      columnBatch.run n = (n + 1, row 0, row 1, row 2))
    (normals : (guoWilliamsFinisherNormalMatrix finisher).det ≠ 0)
    (separated : ∀ i j : ℕ, i ≠ j → coordinate i ⨯₃ coordinate j ≠ 0)
    (queryEntry : let Q := guoWilliamsMarkedDiagonalPresentation P valueZero valueOne
      Program ((PlaneInput Q × ℕ) × ℕ) (PlaneInput P)
        (prodBitEncoding (prodBitEncoding (planeInputBitEncoding Q) natBitEncoding) natBitEncoding)
        (planeInputBitEncoding P))
    (queryValue : ∀ (source : PlaneInput (guoWilliamsMarkedDiagonalPresentation P valueZero valueOne))
      (label : Fin 3) (i : Fin (guoWilliamsStarterBatchWidth
        (guoWilliamsMarkedDiagonalDegree P.palette source.val))),
      let column := finisher label *ᵥ coordinate i.val
      planarHolantTarget P (queryEntry.run ((source, label.val), i.val)) =
        planarHolantTarget (guoWilliamsMarkedDiagonalPresentation P (column 0) (column 1))
          (guoWilliamsMarkedDiagonalReweight P valueZero valueOne (column 0) (column 1) source)) :
    let Q := guoWilliamsMarkedDiagonalPresentation P valueZero valueOne
    StructuredFiniteQuery (planeInputBitEncoding Q) (planeInputBitEncoding P)
      (valueBitEncoding P) (valueBitEncoding P) (planarHolantTarget Q) (planarHolantTarget P) := by
  let Q := guoWilliamsMarkedDiagonalPresentation P valueZero valueOne
  let degree (source : PlaneInput Q) := guoWilliamsMarkedDiagonalDegree P.palette source.val
  let starter (source : PlaneInput Q) (i : Fin (guoWilliamsStarterBatchWidth (degree source))) :=
    coordinate i.val
  let row (source : PlaneInput Q) (label : Fin 3) :=
    guoWilliamsFinisherColumnRows P (finisher label) (starter source)
  let batch := columnBatch.comp
    (guoWilliamsMarkedDiagonalDegreeProgram P valueZero valueOne)
  have batchExact (source : PlaneInput Q) :
      batch.run source = (degree source + 1, row source 0, row source 1, row source 2) := by
    change columnBatch.run
      ((guoWilliamsMarkedDiagonalDegreeProgram P valueZero valueOne).run source) = _
    rw [guoWilliamsMarkedDiagonalDegreeProgram_exact]
    exact columnExact (degree source)
  let family : GuoWilliamsDiagonalQueryFamily P (planeInputBitEncoding Q) (planeInputBitEncoding P)
      (planarHolantTarget P) :=
    { degree := degree
      coefficient := fun source => guoWilliamsMarkedDiagonalCoefficient P.palette source.val
      columnProgram := batch
      count := fun source => congrArg Prod.fst (batchExact source)
      enough := by
        intro source
        dsimp only
        rw [batchExact]
        apply guoWilliamsFinisherColumnRows_enough P (degree source) finisher _ normals
        intro i j distinct
        exact separated _ _ (fun same => distinct (Fin.ext same))
      queryEntry := queryEntry
      value := by
        intro source label coords hlabel member
        dsimp only at member
        rw [batchExact] at member
        let position : Fin 3 := ⟨label, hlabel⟩
        have onColumn : coords ∈ row source position := by
          interval_cases label <;> simpa [position] using member
        obtain ⟨i, columns⟩ := List.mem_ofFn.mp onColumn
        rw [← columns]
        rw [queryValue source position i]
        exact guoWilliamsMarkedDiagonalPlaneValue_eq_homogeneous P _ _ _ }
  have sourceLaw : family.targetPartition P (valueZero, valueOne) = planarHolantTarget Q := by
    funext source
    exact (guoWilliamsMarkedDiagonalPlaneValue_eq_homogeneous P valueZero valueOne source).symm
  let q := family.finiteQuery P (valueZero, valueOne)
  exact withSourceValue q sourceLaw

/-- Every oracle word is printed by the physical entry program at
its original finisher label and an eligible starter index. -/
theorem guoWilliamsMarkedDiagonalFiniteQueryFromColumns_mem_origin (P : Presentation 2) (valueZero valueOne : P.K)
    (coordinate : ℕ → Fin 3 → P.K) (finisher : Fin 3 → Matrix (Fin 2) (Fin 3) P.K)
    (columnBatch : Program ℕ (GuoWilliamsFinisherSlopeBatch P)
      unaryNatBitEncoding (guoWilliamsFinisherSlopeBatchEncoding P))
    (columnExact : ∀ n,
      let row (label : Fin 3) := guoWilliamsFinisherColumnRows P (finisher label)
        (fun i : Fin (guoWilliamsStarterBatchWidth n) => coordinate i.val)
      columnBatch.run n = (n + 1, row 0, row 1, row 2))
    (normals : (guoWilliamsFinisherNormalMatrix finisher).det ≠ 0)
    (separated : ∀ i j : ℕ, i ≠ j → coordinate i ⨯₃ coordinate j ≠ 0)
    (queryEntry : let Q := guoWilliamsMarkedDiagonalPresentation P valueZero valueOne
      Program ((PlaneInput Q × ℕ) × ℕ) (PlaneInput P)
        (prodBitEncoding (prodBitEncoding (planeInputBitEncoding Q) natBitEncoding) natBitEncoding)
        (planeInputBitEncoding P))
    (queryValue : ∀ (source : PlaneInput (guoWilliamsMarkedDiagonalPresentation P valueZero valueOne))
      (label : Fin 3) (i : Fin (guoWilliamsStarterBatchWidth
        (guoWilliamsMarkedDiagonalDegree P.palette source.val))),
      let column := finisher label *ᵥ coordinate i.val
      planarHolantTarget P (queryEntry.run ((source, label.val), i.val)) =
        planarHolantTarget (guoWilliamsMarkedDiagonalPresentation P (column 0) (column 1))
          (guoWilliamsMarkedDiagonalReweight P valueZero valueOne (column 0) (column 1) source))
    (source : PlaneInput (guoWilliamsMarkedDiagonalPresentation P valueZero valueOne))
    (output : PlaneInput P)
    (member : output ∈ (guoWilliamsMarkedDiagonalFiniteQueryFromColumns P valueZero valueOne coordinate finisher
      columnBatch columnExact normals separated queryEntry queryValue).queries source) :
    ∃ (label : Fin 3) (i : Fin (guoWilliamsStarterBatchWidth
      (guoWilliamsMarkedDiagonalDegree P.palette source.val))),
      output = queryEntry.run ((source, label.val), i.val) := by
  unfold guoWilliamsMarkedDiagonalFiniteQueryFromColumns at member
  dsimp only [withSourceValue] at member
  obtain ⟨label, coords, bound, onColumn, printed⟩ :=
    GuoWilliamsDiagonalQueryFamily.finiteQuery_mem_origin P _ _ source output member
  let degree := guoWilliamsMarkedDiagonalDegree P.palette source.val
  let rows (tag : Fin 3) := guoWilliamsFinisherColumnRows P (finisher tag)
    (fun i : Fin (guoWilliamsStarterBatchWidth degree) =>
      coordinate i.val)
  let tag : Fin 3 := ⟨label, bound⟩
  have column : coords ∈ rows tag := by
    let batch := columnBatch.run
      ((guoWilliamsMarkedDiagonalDegreeProgram P valueZero valueOne).run source)
    change coords ∈ (if label = 0 then batch.2.1 else if label = 1 then batch.2.2.1 else batch.2.2.2)
      at onColumn
    dsimp only [batch] at onColumn
    rw [guoWilliamsMarkedDiagonalDegreeProgram_exact,
      columnExact] at onColumn
    interval_cases label <;> simpa [rows, tag, degree] using onColumn
  obtain ⟨i, iCoords⟩ := List.mem_ofFn.mp column
  refine ⟨tag, i, ?_⟩
  change output = queryEntry.run ((source, label), i.val)
  have index : i.val = coords.1 := congrArg Prod.fst iCoords
  simpa only [index] using printed

/-- The official diagonal interpolation reduction with all its numerical
work paid. The query-entry law compares the literal printed graph with
the same old graph uniformly reweighted at its marked label. -/
def guoWilliamsMarkedDiagonalFiniteQuery (P : Presentation 2) (valueZero valueOne : P.K)
    (A B : Matrix (Fin 2) (Fin 2) P.K) (finisher : Fin 3 → Matrix (Fin 2) (Fin 3) P.K)
    (symmetricA : A.IsSymm) (symmetricB : B.IsSymm) (starterUnit : IsUnit A)
    (transitionUnit : IsUnit (A * B))
    (nonScalar : ∀ k : ℕ, 0 < k → ∀ c : P.K, (A * B) ^ k ≠ c • (1 : Matrix (Fin 2) (Fin 2) P.K))
    (normals : (guoWilliamsFinisherNormalMatrix finisher).det ≠ 0)
    (queryEntry : let Q := guoWilliamsMarkedDiagonalPresentation P valueZero valueOne
      Program ((PlaneInput Q × ℕ) × ℕ) (PlaneInput P)
        (prodBitEncoding (prodBitEncoding (planeInputBitEncoding Q) natBitEncoding) natBitEncoding)
        (planeInputBitEncoding P))
    (queryValue : ∀ (source : PlaneInput (guoWilliamsMarkedDiagonalPresentation P valueZero valueOne))
      (label : Fin 3) (i : Fin (guoWilliamsStarterBatchWidth
        (guoWilliamsMarkedDiagonalDegree P.palette source.val))),
      let column := finisher label *ᵥ guoWilliamsRecursiveStarterCoordinates A B i.val
      planarHolantTarget P (queryEntry.run ((source, label.val), i.val)) =
        planarHolantTarget (guoWilliamsMarkedDiagonalPresentation P (column 0) (column 1))
          (guoWilliamsMarkedDiagonalReweight P valueZero valueOne (column 0) (column 1) source)) :
    let Q := guoWilliamsMarkedDiagonalPresentation P valueZero valueOne
    StructuredFiniteQuery (planeInputBitEncoding Q) (planeInputBitEncoding P)
      (valueBitEncoding P) (valueBitEncoding P) (planarHolantTarget Q) (planarHolantTarget P) := by
  exact guoWilliamsMarkedDiagonalFiniteQueryFromColumns P valueZero valueOne
    (guoWilliamsRecursiveStarterCoordinates A B) finisher (guoWilliamsStarterBatchProgram P A B finisher)
    (guoWilliamsStarterBatchProgram_exact P A B finisher) normals
    (fun _ _ distinct => guoWilliams_recursiveStarter_cross_ne A B symmetricA symmetricB
      starterUnit transitionUnit nonScalar distinct) queryEntry queryValue

/-- Every oracle word is printed by the physical entry program at
its original finisher label and an eligible starter index. -/
theorem guoWilliamsMarkedDiagonalFiniteQuery_mem_origin (P : Presentation 2) (valueZero valueOne : P.K)
    (A B : Matrix (Fin 2) (Fin 2) P.K) (finisher : Fin 3 → Matrix (Fin 2) (Fin 3) P.K)
    (symmetricA : A.IsSymm) (symmetricB : B.IsSymm) (starterUnit : IsUnit A)
    (transitionUnit : IsUnit (A * B))
    (nonScalar : ∀ k : ℕ, 0 < k → ∀ c : P.K, (A * B) ^ k ≠ c • (1 : Matrix (Fin 2) (Fin 2) P.K))
    (normals : (guoWilliamsFinisherNormalMatrix finisher).det ≠ 0)
    (queryEntry : let Q := guoWilliamsMarkedDiagonalPresentation P valueZero valueOne
      Program ((PlaneInput Q × ℕ) × ℕ) (PlaneInput P)
        (prodBitEncoding (prodBitEncoding (planeInputBitEncoding Q) natBitEncoding) natBitEncoding)
        (planeInputBitEncoding P))
    (queryValue : ∀ (source : PlaneInput (guoWilliamsMarkedDiagonalPresentation P valueZero valueOne))
      (label : Fin 3) (i : Fin (guoWilliamsStarterBatchWidth
        (guoWilliamsMarkedDiagonalDegree P.palette source.val))),
      let column := finisher label *ᵥ guoWilliamsRecursiveStarterCoordinates A B i.val
      planarHolantTarget P (queryEntry.run ((source, label.val), i.val)) =
        planarHolantTarget (guoWilliamsMarkedDiagonalPresentation P (column 0) (column 1))
          (guoWilliamsMarkedDiagonalReweight P valueZero valueOne (column 0) (column 1) source))
    (source : PlaneInput (guoWilliamsMarkedDiagonalPresentation P valueZero valueOne))
    (output : PlaneInput P)
    (member : output ∈ (guoWilliamsMarkedDiagonalFiniteQuery P valueZero valueOne A B finisher
      symmetricA symmetricB starterUnit transitionUnit nonScalar normals queryEntry queryValue).queries source) :
    ∃ (label : Fin 3) (i : Fin (guoWilliamsStarterBatchWidth
      (guoWilliamsMarkedDiagonalDegree P.palette source.val))),
      output = queryEntry.run ((source, label.val), i.val) := by
  exact guoWilliamsMarkedDiagonalFiniteQueryFromColumns_mem_origin P valueZero valueOne
    (guoWilliamsRecursiveStarterCoordinates A B) finisher (guoWilliamsStarterBatchProgram P A B finisher)
    (guoWilliamsStarterBatchProgram_exact P A B finisher) normals
    (fun _ _ distinct => guoWilliams_recursiveStarter_cross_ne A B symmetricA symmetricB
      starterUnit transitionUnit nonScalar distinct) queryEntry queryValue source output member

end

end SymPlGH.Bridge
