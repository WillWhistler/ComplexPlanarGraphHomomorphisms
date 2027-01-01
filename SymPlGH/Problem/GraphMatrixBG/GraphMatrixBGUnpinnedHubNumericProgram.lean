module

public import SymPlGH.Problem.GraphMatrixBG.GraphMatrixBGUnpinnedHubMoments
public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveTwoStateHubQueryProgram
public import SymPlGH.Complexity.Structured.FramedListRepeat
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Paid numeric rows for two unpinned hubs

The source graph's unary vertex count enumerates every old vertex;
the three copy counts are separate unary input fields. The output
keeps source edge occurrences first, then hub-edge copies, then
per-vertex spoke blocks. This module prints numeric endpoint pairs;
the checked graph-code wrap is separate.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

abbrev N_graphMatrixBGUnpinnedHubNumericProgram := natBitEncoding
abbrev GraphMatrixBGUnpinnedHubNumericProgram.U := unaryNatBitEncoding
open GraphMatrixBGUnpinnedHubNumericProgram
abbrev GraphMatrixBGUnpinnedHubNumericProgram.Pair := prodBitEncoding N_graphMatrixBGUnpinnedHubNumericProgram N_graphMatrixBGUnpinnedHubNumericProgram
abbrev GraphMatrixBGUnpinnedHubNumericProgram.PairList := listBitEncoding Pair
abbrev GraphMatrixBGUnpinnedHubNumericProgram.TU := prodBitEncoding U U
abbrev GraphMatrixBGUnpinnedHubNumericProgram.Meta := prodBitEncoding U TU
abbrev SpokeMeta := prodBitEncoding U TU
abbrev SpokeInput := prodBitEncoding SpokeMeta N_graphMatrixBGUnpinnedHubNumericProgram
abbrev GraphMatrixBGUnpinnedHubNumericProgram.RawInput :=
  prodBitEncoding RawInstance.complexityBitEncoding Meta
abbrev GraphMatrixBGUnpinnedHubNumericProgram.C := RawConstraint.bitEncoding
abbrev GraphMatrixBGUnpinnedHubNumericProgram.CList := listBitEncoding C
abbrev GraphMatrixBGUnpinnedHubNumericProgram.Fields := prodBitEncoding U CList

/-- Total numeric spoke block for one old vertex. -/
def rawBGHubMomentSpokeBlock
    (n t u v : ℕ) : List (ℕ × ℕ) :=
  List.replicate t (v, n) ++
    List.replicate t (v, n + 1) ++
    List.replicate u (v, n)

/-- Standard-TM2 spoke block, with its three repetitions charged to
input-paid unary `t` and `u`. -/
noncomputable def rawBGHubMomentSpokeBlockProgram :
    Program ((ℕ × (ℕ × ℕ)) × ℕ)
      (List (ℕ × ℕ)) SpokeInput PairList := by
  let pMeta := projectFirst SpokeMeta N_graphMatrixBGUnpinnedHubNumericProgram
  let vProgram := projectSecond SpokeMeta N_graphMatrixBGUnpinnedHubNumericProgram
  let nProgram := unaryToBinary.comp
    ((projectFirst U TU).comp pMeta)
  let widths := (projectSecond U TU).comp pMeta
  let tProgram := (projectFirst U U).comp widths
  let uProgram := (projectSecond U U).comp widths
  let first := vProgram.fanout nProgram
  let second := vProgram.fanout (successor.comp nProgram)
  let firstCopies := (repeatFramedListByUnary Pair).comp
    (((singletonFramedList Pair).comp first).fanout tProgram)
  let secondCopies := (repeatFramedListByUnary Pair).comp
    (((singletonFramedList Pair).comp second).fanout tProgram)
  let extraCopies := (repeatFramedListByUnary Pair).comp
    (((singletonFramedList Pair).comp first).fanout uProgram)
  let fields := (appendFramedList Pair).comp
    (((appendFramedList Pair).comp
      (firstCopies.fanout secondCopies)).fanout extraCopies)
  exact fields.transport
    (fun input => rawBGHubMomentSpokeBlock
      input.1.1 input.1.2.1 input.1.2.2 input.2)
    (by
      rintro ⟨⟨n, t, u⟩, v⟩
      simp [fields, firstCopies, secondCopies, extraCopies,
        first, second, nProgram, tProgram, uProgram,
        vProgram, widths, pMeta,
        rawBGHubMomentSpokeBlock])

/-- `rawBGHubMomentSpokeBlockProgram` computes `rawBGHubMomentSpokeBlock`. -/
@[simp] theorem rawBGHubMomentSpokeBlockProgram_run
    (n t u v : ℕ) :
    rawBGHubMomentSpokeBlockProgram.run ((n, (t, u)), v) =
      rawBGHubMomentSpokeBlock n t u v := rfl

/-- The complete hub-edge block of `h` parallel occurrences. -/
noncomputable def rawBGHubMomentMutualProgram :
    Program (ℕ × ℕ) (List (ℕ × ℕ))
      (prodBitEncoding U U) PairList := by
  let n := unaryToBinary.comp (projectFirst U U)
  let h := projectSecond U U
  let pair := n.fanout (successor.comp n)
  exact (repeatFramedListByUnary Pair).comp
    (((singletonFramedList Pair).comp pair).fanout h)

/-- The mutual program returns `h` copies of the edge between the two hubs. -/
@[simp] theorem rawBGHubMomentMutualProgram_run
    (n h : ℕ) :
    rawBGHubMomentMutualProgram.run (n, h) =
      List.replicate h (n, n + 1) := by
  simp [rawBGHubMomentMutualProgram]

/-- Numeric endpoint row on arbitrary raw graph words. Its original
edge order is unchanged, and the declared vertex count pays for every
new spoke block even when the source has isolated vertices. -/
def rawBGHubMomentPairs
    (raw : RawInstance) (h t u : ℕ) :
    List (ℕ × ℕ) :=
  raw.constraints.map rawTwoStateHubSourcePair ++
    List.replicate h (raw.variableCount, raw.variableCount + 1) ++
    (List.range raw.variableCount).flatMap
      (rawBGHubMomentSpokeBlock raw.variableCount t u)

/-- Complete costed numeric endpoint row for three unary parameters. -/
noncomputable def rawBGHubMomentPairsProgram :
    Program (RawInstance × (ℕ × (ℕ × ℕ)))
      (List (ℕ × ℕ)) RawInput PairList := by
  let raw := projectFirst RawInstance.complexityBitEncoding Meta
  let pMeta := projectSecond RawInstance.complexityBitEncoding Meta
  let n := (projectFirst U
    (listBitEncoding RawConstraint.bitEncoding)).comp
      (rawIndependentSetSourceFieldsProgram.comp raw)
  let h := (projectFirst U TU).comp pMeta
  let widths := (projectSecond U TU).comp pMeta
  let originals := rawTwoStateHubSourcePairsProgram.comp raw
  let hubEdges := rawBGHubMomentMutualProgram.comp
    (n.fanout h)
  let spokeMeta := n.fanout widths
  let vertices := unaryRange.comp n
  let blocks := (retainedWordRow
    rawBGHubMomentSpokeBlockProgram).comp
      (spokeMeta.fanout vertices)
  let spokes := (flattenFramedList Pair).comp blocks
  exact (appendFramedList Pair).comp
    (((appendFramedList Pair).comp
      (originals.fanout hubEdges)).fanout spokes)

/-- `rawBGHubMomentPairsProgram` computes `rawBGHubMomentPairs`. -/
@[simp] theorem rawBGHubMomentPairsProgram_run
    (raw : RawInstance) (h t u : ℕ) :
    rawBGHubMomentPairsProgram.run (raw, (h, (t, u))) =
      rawBGHubMomentPairs raw h t u := by
  simp [rawBGHubMomentPairsProgram,
    rawBGHubMomentPairs, List.flatMap_def]

private theorem bgMomentSource_constraints_eq_edge_rows
    (source : Code) :
    source.val.constraints =
      (edgesOfCode source).map fun edge =>
        ({ label := 0, scope := [edge.1.val, edge.2.val] } :
          RawConstraint) := by
  have h := congrArg (fun code : Code => code.val.constraints)
    (ofEdges_edgesOfCode source)
  simpa [ofEdges] using h.symm

private theorem rawBGHubMomentSourcePairs_eq_semantic
    (source : Code) :
    source.val.constraints.map rawTwoStateHubSourcePair =
      (edgesOfCode source).map fun edge =>
        (edge.1.val, edge.2.val) := by
  rw [bgMomentSource_constraints_eq_edge_rows]
  simp [rawTwoStateHubSourcePair, List.map_map]

/-- Numeric raw rows agree with the typed two-hub edge list in the
literal source-first, hub-second, spoke-last order. -/
theorem rawBGHubMomentPairs_eq_semantic
    (source : Code) (h t u : ℕ) :
    rawBGHubMomentPairs source.val h t u =
      (bgUnpinnedHubMomentEdges
        (edgesOfCode source) h t u).map fun edge =>
          (edge.1.val, edge.2.val) := by
  rw [rawBGHubMomentPairs]
  rw [rawBGHubMomentSourcePairs_eq_semantic]
  simp [bgUnpinnedHubMomentEdges, rawBGHubMomentSpokeBlock,
    bgMomentOld, bgMomentFirstHub, bgMomentSecondHub,
    List.map_append, List.map_flatMap, List.flatMap_map,
    List.map_replicate, List.map_map,
    ← List.map_coe_finRange_eq_range]

/-- Standard-TM2 wrapper printing label-zero graph constraints. -/
noncomputable def rawBGHubMomentConstraintsProgram :
    Program (RawInstance × (ℕ × (ℕ × ℕ)))
      (List RawConstraint) RawInput CList :=
  (mapFramedList rawEqualityEdgeProgram).comp
    rawBGHubMomentPairsProgram

/-- The constraints program turns the raw hub moment pairs into constraints. -/
@[simp] theorem rawBGHubMomentConstraintsProgram_run
    (raw : RawInstance) (h t u : ℕ) :
    rawBGHubMomentConstraintsProgram.run (raw, (h, (t, u))) =
      (rawBGHubMomentPairs raw h t u).map fun edge =>
        ({ label := 0, scope := [edge.1, edge.2] } :
          RawConstraint) := by
  simp [rawBGHubMomentConstraintsProgram]

/-- Output header has the two additional declared hub vertices. -/
noncomputable def rawBGHubMomentFieldsProgram :
    Program (RawInstance × (ℕ × (ℕ × ℕ)))
      (ℕ × List RawConstraint) RawInput Fields := by
  let raw := projectFirst RawInstance.complexityBitEncoding Meta
  let fields := rawIndependentSetSourceFieldsProgram.comp raw
  let n := (projectFirst U CList).comp fields
  let two := constant RawInput U 2
  exact (addUnary.comp (n.fanout two)).fanout
    rawBGHubMomentConstraintsProgram

/-- The fields program adds two hub variables and the hub moment constraints. -/
@[simp] theorem rawBGHubMomentFieldsProgram_run
    (raw : RawInstance) (h t u : ℕ) :
    rawBGHubMomentFieldsProgram.run (raw, (h, (t, u))) =
      (raw.variableCount + 2,
        (rawBGHubMomentPairs raw h t u).map fun edge =>
          ({ label := 0, scope := [edge.1, edge.2] } :
            RawConstraint)) := by
  simp [rawBGHubMomentFieldsProgram]

/-- The raw writer prints the serialised typed query exactly. -/
theorem rawBGHubMomentFieldsProgram_eq_semantic
    (source : Code) (h t u : ℕ) :
    rawBGHubMomentFieldsProgram.run
      (source.val, (h, (t, u))) =
      (bgUnpinnedHubMomentCode source h t u).val.serialise := by
  rw [rawBGHubMomentFieldsProgram_run]
  change
    (source.val.variableCount + 2,
      (rawBGHubMomentPairs source.val h t u).map fun edge =>
        ({ label := 0, scope := [edge.1, edge.2] } :
          RawConstraint)) =
    (source.val.variableCount + 2,
      (bgUnpinnedHubMomentEdges (edgesOfCode source) h t u).map
        fun edge =>
          ({ label := 0, scope := [edge.1.val, edge.2.val] } :
            RawConstraint))
  rw [rawBGHubMomentPairs_eq_semantic]
  simp [List.map_map]

/-- Source-paid graph query with three unary moment exponents. -/
noncomputable def bgUnpinnedHubMomentCodeProgram :
    Program (Code × (ℕ × (ℕ × ℕ))) Code
      (prodBitEncoding bitEncoding Meta) bitEncoding := by
  have hpoly : PolytimeComputable
      (prodBitEncoding bitEncoding Meta) bitEncoding
      (fun input : Code × (ℕ × (ℕ × ℕ)) =>
        bgUnpinnedHubMomentCode
          input.1 input.2.1 input.2.2.1 input.2.2.2) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun input : Code × (ℕ × (ℕ × ℕ)) =>
        (input.1.val, input.2))
      (function := fun input : Code × (ℕ × (ℕ × ℕ)) =>
        bgUnpinnedHubMomentCode
          input.1 input.2.1 input.2.2.1 input.2.2.2)
      (raw := rawBGHubMomentFieldsProgram.polytime)
    · intro _; rfl
    · rintro ⟨source, ⟨h, ⟨t, u⟩⟩⟩
      change Fields.encode
        (rawBGHubMomentFieldsProgram.run
          (source.val, (h, (t, u)))) =
        Fields.encode
          (bgUnpinnedHubMomentCode source h t u).val.serialise
      rw [rawBGHubMomentFieldsProgram_eq_semantic]
  exact Program.ofPolytime _ _ _ hpoly

/-- `bgUnpinnedHubMomentCodeProgram` computes `bgUnpinnedHubMomentCode`. -/
@[simp] theorem bgUnpinnedHubMomentCodeProgram_run
    (source : Code) (h t u : ℕ) :
    bgUnpinnedHubMomentCodeProgram.run
      (source, (h, (t, u))) =
        bgUnpinnedHubMomentCode source h t u := rfl

end SymPlGH.Problem.GraphMatrix
