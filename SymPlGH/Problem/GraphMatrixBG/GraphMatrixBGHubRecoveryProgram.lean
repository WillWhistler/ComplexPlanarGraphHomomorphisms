module

public import SymPlGH.Problem.GraphMatrixBG.GraphMatrixBGHubFlatReshape
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.UnaryRange
public import SymPlGH.Statement.FieldPowerProgram
public import Mathlib.Tactic

/-!
# Paid three-axis recovery for the BG two-hub graph grid

The source program prints the three candidate rows, locates the two
selected nodes by exact encoded equality, reshapes the flat oracle
answers, and runs the general three-axis moment inverse. Every
selected node is witnessed by an actual maximizing hub pair.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

noncomputable section

abbrev GraphMatrixBGHubRecoveryProgram.C := bitEncoding
open GraphMatrixBGHubRecoveryProgram
abbrev GraphMatrixBGHubRecoveryProgram.R {e : ℕ} (P : Presentation e) :=
  listBitEncoding P.bitEncoding
abbrev GraphMatrixBGHubRecoveryProgram.Input {e : ℕ} (P : Presentation e) :=
  prodBitEncoding C (R P)
private abbrev Rows {e : ℕ} (P : Presentation e) :=
  prodBitEncoding (R P) (prodBitEncoding (R P) (R P))

/-- Assemble the two selected candidate positions and the reshaped
sample grid in the exact input encoding of the three-axis inverse. -/
def BGHubClassChart.recoveryInputProgram
    {d e : ℕ} (chart : BGHubClassChart d)
    (P : Presentation e)
    [BEq P.K] [LawfulBEq P.K] :
    Program (Code × List P.K) (ThreeMomentRecoveryInput P.K)
      (Input P) P.threeMomentRecoveryInputEncoding := by
  let source := projectFirst C (R P)
  let answers := projectSecond C (R P)
  let candidates := (chart.candidateRowsProgram P).comp source
  let first := (projectFirst (R P)
    (prodBitEncoding (R P) (R P))).comp candidates
  let tail := (projectSecond (R P)
    (prodBitEncoding (R P) (R P))).comp candidates
  let second := (projectFirst (R P) (R P)).comp tail
  let third := (projectSecond (R P) (R P)).comp tail
  let n := bgHubSourceVertexCountProgram.comp source
  let s := constant (Input P) P.bitEncoding (chart.s : P.K)
  let sPower := P.fieldPowerMarkersProgram.comp
    (s.fanout (unaryMarkers.comp n))
  let firstIndex := (firstIndexFramedList P.bitEncoding).comp
    (s.fanout first)
  let secondIndex := (firstIndexFramedList P.bitEncoding).comp
    (sPower.fanout second)
  let samples := (bgHubFlatReshapeProgram P).comp
    (candidates.fanout answers)
  exact (((first.fanout firstIndex).fanout
      (second.fanout secondIndex)).fanout
        (third.fanout samples))

/-- A single standard-TM2 readout for all third-axis coefficients
selected at the first two class-filter nodes. -/
def BGHubClassChart.recoveryProgram
    {d e : ℕ} (chart : BGHubClassChart d)
    (P : Presentation e)
    [BEq P.K] [LawfulBEq P.K] :
    Program (Code × List P.K) (List P.K)
      (Input P) (R P) :=
  P.threeMomentRecoveryProgram.comp (chart.recoveryInputProgram P)

/-- The recovery input program pairs the candidate node lists and their indices with the answers. -/
@[simp] theorem BGHubClassChart.recoveryInputProgram_run
    {d e : ℕ} (chart : BGHubClassChart d)
    (P : Presentation e)
    [BEq P.K] [LawfulBEq P.K]
    (source : Code) (answers : List P.K) :
    (chart.recoveryInputProgram P).run (source, answers) =
        (((chart.firstNodes P,
            (chart.firstNodes P).idxOf (chart.s : P.K)),
          (chart.secondNodes P source.val.variableCount,
            (chart.secondNodes P source.val.variableCount).idxOf
              ((chart.s : P.K) ^ source.val.variableCount))),
          (chart.thirdNodes P source.val.variableCount,
            (bgHubFlatReshapeProgram P).run
              ((chart.firstNodes P,
                (chart.secondNodes P source.val.variableCount,
                  chart.thirdNodes P source.val.variableCount)),
                answers))) := by
  simp [BGHubClassChart.recoveryInputProgram, unaryMarkers]

/-- The recovery program reads the three-axis answers of the two-hub grid. -/
@[simp] theorem BGHubClassChart.recoveryProgram_run
    {d e : ℕ} (chart : BGHubClassChart d)
    (P : Presentation e)
    [BEq P.K] [LawfulBEq P.K]
    (source : Code) (answers : List P.K) :
    (chart.recoveryProgram P).run (source, answers) =
      P.threeMomentRecoveryProgram.run
        ((chart.recoveryInputProgram P).run (source, answers)) := by
  exact Program.comp_run _ _ _

/-- On the genuine flattened oracle answers, the paid recovery
returns all third-axis selected coefficients in candidate order. -/
theorem BGHubClassChart.recoveryProgram_correct
    {d e : ℕ} (chart : BGHubClassChart d)
    (P : Presentation e)
    [BEq P.K] [LawfulBEq P.K]
    (p q : Fin d) (hpq : chart.B p q = chart.s)
    (source : Code) :
    (chart.recoveryProgram P).run
      (source, ((chart.flatGridProgram P).run source).map
        (value (fun i j => (chart.B i j : P.K)))) =
      threeMomentSelectedWeights
        (fun config => (chart.hubMomentFirst config : P.K))
        (fun config => (chart.hubMomentSecond config : P.K))
        (fun config => (chart.hubMomentThird config : P.K))
        (fun config =>
          ((edgeWeight chart.B (edgesOfCode source) config.1 : ℚ) : P.K))
        (chart.s : P.K)
        ((chart.s : P.K) ^ source.val.variableCount)
        (chart.thirdNodes P source.val.variableCount) := by
  classical
  letI : Inhabited P.K := ⟨0⟩
  let first := chart.firstNodes P
  let second := chart.secondNodes P source.val.variableCount
  let third := chart.thirdNodes P source.val.variableCount
  have hfirst : (chart.s : P.K) ∈ first := by
    simpa [first] using chart.firstNodes_selected P p q hpq
  have hsecond : ((chart.s : P.K) ^ source.val.variableCount) ∈ second := by
    simpa [second, map_pow] using
      chart.secondNodes_selected P source.val.variableCount p q hpq
  let i : Fin first.length :=
    ⟨first.idxOf (chart.s : P.K),
      List.idxOf_lt_length_iff.mpr hfirst⟩
  let j : Fin second.length :=
    ⟨second.idxOf ((chart.s : P.K) ^ source.val.variableCount),
      List.idxOf_lt_length_iff.mpr hsecond⟩
  have hi : first.get i = (chart.s : P.K) :=
    List.idxOf_get (List.idxOf_lt_length_iff.mpr hfirst)
  have hj : second.get j =
      ((chart.s : P.K) ^ source.val.variableCount) :=
    List.idxOf_get (List.idxOf_lt_length_iff.mpr hsecond)
  rw [chart.recoveryProgram_run,
    chart.recoveryInputProgram_run,
    chart.reshape_flatGrid_fieldValues P source]
  change P.threeMomentRecoveryProgram.run
    (((first, i.val), (second, j.val)),
      (third, threeMomentSamples
        (fun config => (chart.hubMomentFirst config : P.K))
        (fun config => (chart.hubMomentSecond config : P.K))
        (fun config => (chart.hubMomentThird config : P.K))
        (fun config =>
          ((edgeWeight chart.B (edgesOfCode source) config.1 : ℚ) : P.K))
        first.length second.length third.length)) = _
  rw [P.threeMomentRecoveryProgram_correct
    (fun config => (chart.hubMomentFirst config : P.K))
    (fun config => (chart.hubMomentSecond config : P.K))
    (fun config => (chart.hubMomentThird config : P.K))
    (fun config =>
      ((edgeWeight chart.B (edgesOfCode source) config.1 : ℚ) : P.K))
    first second third i j
    (chart.firstNodes_nodup P)
    (chart.secondNodes_nodup P source.val.variableCount)
    (chart.thirdNodes_nodup P source.val.variableCount)
    (fun config => by
      simpa [first] using chart.firstNodes_cover P config)
    (fun config => by
      simpa [second] using chart.secondNodes_cover P config)
    (fun config => by
      simpa [third] using chart.thirdNodes_cover P config)
    (fun value hv => chart.firstNodes_nonzero P value hv)
    (fun value hv => chart.secondNodes_nonzero P
      source.val.variableCount value hv)
    (fun value hv => chart.thirdNodes_nonzero P
      source.val.variableCount value hv)]
  rw [hi, hj]

end
end SymPlGH.Problem.GraphMatrix
