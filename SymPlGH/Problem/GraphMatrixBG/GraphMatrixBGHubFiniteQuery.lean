module

public import SymPlGH.Problem.GraphMatrixBG.GraphMatrixBGHubTwoSpinFiberSum
public import SymPlGH.Reduction.StructuredFiniteQuery
public import Mathlib.Tactic

/-!
# Nonadaptive BG two-hub reduction to a positive Gram matrix

The query is the literal unpinned two-hub graph grid. Candidate rows,
grid construction, flat-response reshaping, three-axis inversion, and
multiplicity division are all standard-TM2 programs. The result is the
two-state source value over the original exact presentation field.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators
open SymPlGH.Statement
open SymPlGH.Core
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

noncomputable section

abbrev GraphMatrixBGHubFiniteQuery.C := bitEncoding
open GraphMatrixBGHubFiniteQuery
abbrev R_graphMatrixBGHubFiniteQuery {e : ℕ} (P : Presentation e) :=
  listBitEncoding P.bitEncoding
abbrev GraphMatrixBGHubFiniteQuery.Input {e : ℕ} (P : Presentation e) :=
  prodBitEncoding C (R_graphMatrixBGHubFiniteQuery P)

/-- The exact third-axis coefficient function after fixing the two
maximal hub markers. -/
def BGHubClassChart.fieldCoefficient
    {d e n : ℕ} (chart : BGHubClassChart d)
    (P : Presentation e) (edges : List (Fin n × Fin n))
    (v : P.K) : P.K :=
  momentFiberWeight
    (fun config => (chart.hubMomentThird config : P.K))
    (fun config =>
      if (chart.hubMomentFirst config : P.K) = chart.s ∧
          (chart.hubMomentSecond config : P.K) = chart.s ^ n then
        ((edgeWeight chart.B edges config.1 : ℚ) : P.K)
      else 0) v

/-- The field coefficient of the `k`-th power of `chart.s` is the selected moment weight of order
    `k`. -/
theorem BGHubClassChart.fieldCoefficient_selected
    {d e n : ℕ} (chart : BGHubClassChart d)
    (P : Presentation e) (edges : List (Fin n × Fin n))
    (k : ℕ) :
    chart.fieldCoefficient P edges ((chart.s : P.K) ^ k) =
      (chart.selectedMomentWeight edges k : P.K) := by
  letI : Inhabited P.K := ⟨0⟩
  have h := chart.fieldSelectedWeights_get_eq P edges
    [((chart.s : P.K) ^ k)] (0 : Fin 1) k (by simp)
  simpa [BGHubClassChart.fieldCoefficient,
    threeMomentSelectedWeights] using h

/-- One paid recovery program from the flattened oracle response to
the cast two-state source value. -/
def BGHubClassChart.twoSpinReadoutProgram
    {d e : ℕ} (chart : BGHubClassChart d)
    (P : Presentation e)
    [BEq P.K] [LawfulBEq P.K] :
    Program (Code × List P.K) P.K
      (Input P) P.bitEncoding := by
  let source := projectFirst C (R_graphMatrixBGHubFiniteQuery P)
  let count := bgHubSourceVertexCountProgram.comp source
  let vertices := unaryMarkers.comp count
  let third :=
    (P.fixedPaletteProductNodesProgram (chart.thirdEntries P)).comp count
  let recovered := chart.recoveryProgram P
  exact (P.hubCoefficientReadoutProgram
    (chart.s : P.K) (chart.hubClassSizes P.K)).comp
      (vertices.fanout (third.fanout recovered))

/-- The two-spin readout program applies the hub coefficient readout at `chart.s` to the answers. -/
@[simp] theorem BGHubClassChart.twoSpinReadoutProgram_run
    {d e : ℕ} (chart : BGHubClassChart d)
    (P : Presentation e)
    [BEq P.K] [LawfulBEq P.K]
    (source : Code) (answers : List P.K) :
    (chart.twoSpinReadoutProgram P).run (source, answers) =
      (P.hubCoefficientReadoutProgram
        (chart.s : P.K) (chart.hubClassSizes P.K)).run
        (List.replicate source.val.variableCount (),
          (chart.thirdNodes P source.val.variableCount,
            (chart.recoveryProgram P).run (source, answers))) := by
  simp [BGHubClassChart.twoSpinReadoutProgram, unaryMarkers,
    BGHubClassChart.thirdNodes]

/-- The paid readout of the hub grid recovers the source two-spin value. -/
theorem BGHubClassChart.twoSpinReadoutProgram_correct
    {d e : ℕ} (chart : BGHubClassChart d)
    (P : Presentation e)
    [BEq P.K] [LawfulBEq P.K]
    (p q : Fin d) (hpq : chart.B p q = chart.s)
    (source : Code) :
    (chart.twoSpinReadoutProgram P).run
      (source, ((chart.flatGridProgram P).run source).map
        (value (fun i j => (chart.B i j : P.K)))) =
      (algebraMap ℚ P.K)
        (value (fun a b : Fin 2 =>
          if a = b then (1 : ℚ) else chart.s) source) := by
  classical
  letI : CharZero P.K := Algebra.charZero_of_charZero ℚ P.K
  let n := source.val.variableCount
  let edges := edgesOfCode source
  let nodes := chart.thirdNodes P n
  let coefficient := chart.fieldCoefficient P edges
  let expected (k : ℕ) : P.K := (chart.twoSpinFiber edges k : P.K)
  have hrecover := chart.recoveryProgram_correct P p q hpq source
  have hcoeff :
      threeMomentSelectedWeights
        (fun config => (chart.hubMomentFirst config : P.K))
        (fun config => (chart.hubMomentSecond config : P.K))
        (fun config => (chart.hubMomentThird config : P.K))
        (fun config =>
          ((edgeWeight chart.B edges config.1 : ℚ) : P.K))
        (chart.s : P.K) ((chart.s : P.K) ^ n) nodes =
      List.ofFn fun i : Fin nodes.length => coefficient (nodes.get i) := rfl
  have hcover (k : ℕ) (hk : k ≤ n) :
      (chart.s : P.K) ^ k ∈ nodes := by
    simpa [nodes, map_pow] using
      chart.thirdNodes_selected P n k hk p q hpq
  have hnonzero (k : ℕ) (_hk : k ≤ n) :
      hubClassMultiplicity (chart.hubClassSizes P.K) n k ≠ 0 := by
    rw [chart.hubClassMultiplicity_eq]
    simpa only [map_zero] using (algebraMap ℚ P.K).injective.ne
      (ne_of_gt (chart.hubMultiplicity_pos n k p q hpq))
  have hselected (k : ℕ) (_hk : k ≤ n) :
      coefficient ((chart.s : P.K) ^ k) =
        hubClassMultiplicity (chart.hubClassSizes P.K) n k * expected k := by
    rw [show coefficient ((chart.s : P.K) ^ k) =
      chart.fieldCoefficient P edges ((chart.s : P.K) ^ k) from rfl]
    rw [chart.fieldCoefficient_selected P edges k,
      chart.hubClassMultiplicity_eq]
    have hr := congrArg (algebraMap ℚ P.K)
      (chart.selectedMomentWeight_eq_multiplicity_mul_fiber edges k)
    simpa only [n, edges, expected, map_mul, eq_ratCast] using hr
  have hread := P.hubCoefficientReadoutProgram_correct
    (chart.s : P.K) (chart.hubClassSizes P.K)
    (List.replicate n ()) nodes coefficient expected
    (by simpa using hcover)
    (by simpa using hnonzero)
    (by simpa using hselected)
  rw [chart.twoSpinReadoutProgram_run, hrecover, hcoeff]
  have hsum :
      (∑ k ∈ Finset.range (n + 1), expected k) =
      (algebraMap ℚ P.K)
        (value (fun a b : Fin 2 =>
          if a = b then (1 : ℚ) else chart.s) source) := by
    have hr := congrArg (algebraMap ℚ P.K)
      (chart.twoSpinFiber_sum source)
    simpa only [n, edges, expected, map_sum, eq_ratCast] using hr
  have hread' :
      (P.hubCoefficientReadoutProgram
        (chart.s : P.K) (chart.hubClassSizes P.K)).run
        (List.replicate n (),
          (nodes, List.ofFn fun i : Fin nodes.length =>
            coefficient (nodes.get i))) =
        ∑ k ∈ Finset.range (n + 1), expected k := by
    simpa only [List.length_replicate] using hread
  exact hread'.trans hsum

def BGHubClassChart.structuredFromPrograms
    {d e : ℕ} (chart : BGHubClassChart d)
    (P : Presentation e)
    (query : Program Code (List Code) C (listBitEncoding C))
    (recovery : Program (Code × List P.K) P.K (Input P) P.bitEncoding)
    (correct : ∀ source : Code,
      recovery.run
        (source, (query.run source).map
          (value (fun i j => (chart.B i j : P.K)))) =
      (algebraMap ℚ P.K)
        (value (fun a b : Fin 2 =>
          if a = b then (1 : ℚ) else chart.s) source)) :
    StructuredFiniteQuery C C P.bitEncoding P.bitEncoding
      (fun source : Code =>
        (algebraMap ℚ P.K)
          (value (fun a b : Fin 2 =>
            if a = b then (1 : ℚ) else chart.s) source))
      (value (fun i j => (chart.B i j : P.K))) where
  toFiniteQuery := {
    queries := query.run
    recover := fun source answers => recovery.run (source, answers)
    correct := correct }
  queryProgram := query
  recoveryProgram := recovery
  queryProgram_run _ := rfl
  recoveryProgram_run _ := rfl

/-- The nonadaptive three-moment unpinned-hub reduction. All graph
queries and exact-field recovery are standard two-tape programs. -/
def BGHubClassChart.twoSpinFiniteQuery
    {d e : ℕ} (chart : BGHubClassChart d)
    (P : Presentation e)
    [BEq P.K] [LawfulBEq P.K]
    (p q : Fin d) (hpq : chart.B p q = chart.s) :
    StructuredFiniteQuery C C P.bitEncoding P.bitEncoding
      (fun source : Code =>
        (algebraMap ℚ P.K)
          (value (fun a b : Fin 2 =>
            if a = b then (1 : ℚ) else chart.s) source))
      (value (fun i j => (chart.B i j : P.K))) :=
  chart.structuredFromPrograms P
    (chart.flatGridProgram P)
    (chart.twoSpinReadoutProgram P)
    (chart.twoSpinReadoutProgram_correct P p q hpq)

end
end SymPlGH.Problem.GraphMatrix
