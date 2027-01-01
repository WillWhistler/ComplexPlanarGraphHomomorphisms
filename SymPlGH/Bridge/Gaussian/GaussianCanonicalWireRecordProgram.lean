module

public import SymPlGH.Bridge.Gaussian.GaussianWireModeTokenProgram
public import SymPlGH.Bridge.Challenge.ChallengeClosedOfficialEncoding
public import SymPlGH.Algorithm.Pfaffian.GaussianPhysicalWireMatrix
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.OfPolytime
public import SymPlGH.Complexity.TM2.NatShift
public import SymPlGH.Bridge.Gaussian.GaussianBlockPfaffianEvaluator
public import SymPlGH.Algorithm.Pfaffian.GaussianCanonicalFockMaskExpansion

/-!
# Canonical unit-weight cup records from physical wire-mode frames

The input is one unit frame per physical wire-mode pair. A standard
finite TM2 enumerates those frames and prints the oriented record
`(2k, 2k+1, 1)` at each position. The unit weight is an explicit
specialization of the packet's weight parameter; identifying a wire
weight convention with the graded cup is a separate Berezin-sign
obligation. No binary count is expanded without an input frame.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Core.Gaussian
open SymPlGH.Algorithm.Pfaffian.Gaussian
open SymPlGH.Problem.Matching
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev GaussianCanonicalWireRecordProgram.pairEncoding :=
  prodBitEncoding natBitEncoding natBitEncoding
open GaussianCanonicalWireRecordProgram

/-- Enumerate the physical unit frames to canonical zero-based pair
indices. -/
noncomputable def wirePairIndicesProgram :
    Program (List Unit) (List ℕ)
      (listBitEncoding unitBitEncoding)
      (listBitEncoding natBitEncoding) :=
  (mapFramedList
    (projectFirst natBitEncoding unitBitEncoding)).comp
      (enumerateFramedList unitBitEncoding)

/-- The wire pair indices program lists the indices of the tokens. -/
@[simp] theorem wirePairIndicesProgram_run
    (tokens : List Unit) :
    wirePairIndicesProgram.run tokens =
      List.range tokens.length := by
  simp [wirePairIndicesProgram,
    List.mapIdx_eq_ofFn, List.ofFn_eq_map,
    projectFirst_run, Function.comp_def]

noncomputable def unitWireEntryEncoding
    {d : ℕ} (P : Presentation d) :=
  prodBitEncoding pairEncoding P.bitEncoding

/-- One canonical oriented cup record with exact coefficient one. -/
noncomputable def canonicalUnitWireEntryProgram
    {d : ℕ} (P : Presentation d) :
    Program ℕ (NumericWeightedEdge P.K)
      natBitEncoding (unitWireEntryEncoding P) := by
  let endpoints :=
    TM2NatShift.doubleProgram.fanout
      TM2NatShift.doubleAddOneProgram
  let weight := constant natBitEncoding P.bitEncoding (1 : P.K)
  exact endpoints.fanout weight

/-- The unit wire entry of pair `i` joins modes `2 i` and `2 i + 1` with weight one. -/
@[simp] theorem canonicalUnitWireEntryProgram_run
    {d : ℕ} (P : Presentation d) (pair : ℕ) :
    (canonicalUnitWireEntryProgram P).run pair =
      ((2 * pair, 2 * pair + 1), 1) := rfl


/-- Physically print every canonical unit-weight wire edge. -/
noncomputable def canonicalUnitWireRecordsProgram
    {d : ℕ} (P : Presentation d) :
    Program (List Unit) (List (NumericWeightedEdge P.K))
      (listBitEncoding unitBitEncoding)
      (listBitEncoding (unitWireEntryEncoding P)) :=
  (mapFramedList (canonicalUnitWireEntryProgram P)).comp
    wirePairIndicesProgram

/-- The wire records program writes the canonical unit wire records. -/
theorem canonicalUnitWireRecordsProgram_run
    {d : ℕ} (P : Presentation d)
    (tokens : List Unit) :
    (canonicalUnitWireRecordsProgram P).run tokens =
      canonicalWireEdges tokens.length (fun _ => (1 : P.K)) := by
  rw [canonicalUnitWireRecordsProgram,
    Program.comp_run, mapFramedList_run,
    wirePairIndicesProgram_run]
  change (List.range tokens.length).map
      (fun pair => ((2 * pair, 2 * pair + 1), (1 : P.K))) =
    canonicalWireEdges tokens.length (fun _ => (1 : P.K))
  unfold canonicalWireEdges
  rw [List.ofFn_eq_map]
  rw [← List.map_coe_finRange_eq_range, List.map_map]
  rfl

/-- The two physical endpoint numbers for one supplied wire-mode
frame, produced by fixed finite binary shift machines. -/
noncomputable def canonicalWireEndpointsProgram :
    Program ℕ (List ℕ) natBitEncoding
      (listBitEncoding natBitEncoding) := by
  let first := (singletonFramedList natBitEncoding).comp
    TM2NatShift.doubleProgram
  let second := (singletonFramedList natBitEncoding).comp
    TM2NatShift.doubleAddOneProgram
  exact (appendFramedList natBitEncoding).comp
    (first.fanout second)

/-- The endpoints of wire pair `i` are modes `2 i` and `2 i + 1`. -/
@[simp] theorem canonicalWireEndpointsProgram_run
    (pair : ℕ) :
    canonicalWireEndpointsProgram.run pair =
      [2 * pair, 2 * pair + 1] := rfl

private theorem flatMap_pairEndpoints_range (n : ℕ) :
    (List.range n).flatMap
        (fun pair => [2 * pair, 2 * pair + 1]) =
      List.range (2 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        (List.range (n + 1)).flatMap
            (fun pair => [2 * pair, 2 * pair + 1]) =
          (List.range n).flatMap
              (fun pair => [2 * pair, 2 * pair + 1]) ++
            [2 * n, 2 * n + 1] := by
              simp [List.range_succ]
        _ = List.range (2 * n) ++
              [2 * n, 2 * n + 1] := by rw [ih]
        _ = List.range (2 * (n + 1)) := by
          rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
            List.range_succ,
            show 2 * n + 1 = (2 * n) + 1 by omega,
            List.range_succ]
          simp [List.append_assoc]

/-- A physical list of wire-mode frames pays for the exact even
global mode row required by the certified matrix evaluator. -/
noncomputable def canonicalPhysicalModeRangeProgram :
    Program (List Unit) (List ℕ)
      (listBitEncoding unitBitEncoding)
      (listBitEncoding natBitEncoding) :=
  (flattenFramedList natBitEncoding).comp
    ((mapFramedList canonicalWireEndpointsProgram).comp
      wirePairIndicesProgram)

/-- The mode range program lists the physical modes. -/
@[simp] theorem canonicalPhysicalModeRangeProgram_run
    (tokens : List Unit) :
    canonicalPhysicalModeRangeProgram.run tokens =
      List.range (2 * tokens.length) := by
  rw [canonicalPhysicalModeRangeProgram,
    Program.comp_run, flattenFramedList_run,
    Program.comp_run, mapFramedList_run,
    wirePairIndicesProgram_run]
  have hmap :
      (List.range tokens.length).map
          canonicalWireEndpointsProgram.run =
        (List.range tokens.length).map
          (fun pair => [2 * pair, 2 * pair + 1]) := by
    apply List.map_congr_left
    intro pair _
    exact canonicalWireEndpointsProgram_run pair
  rw [hmap]
  rw [← List.flatMap_def]
  exact flatMap_pairEndpoints_range tokens.length

end SymPlGH.Bridge.Gaussian
