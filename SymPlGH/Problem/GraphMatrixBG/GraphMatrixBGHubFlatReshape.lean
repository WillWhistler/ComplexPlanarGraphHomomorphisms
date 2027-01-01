module

public import SymPlGH.Problem.GraphMatrixBG.GraphMatrixBGHubFieldSamples
public import SymPlGH.Complexity.Structured.FramedFixedWidthGridReshape
public import SymPlGH.Complexity.Structured.FramedListCartesian
public import Mathlib.Tactic

/-!
# Reassemble the paid hub answer word

The query writer flattens a third/second/first-axis grid twice. The
three physical candidate frames pay for two rectangular splits of
the oracle response word. This module does not assume well-formed
responses: the program has a total meaning on every framed word.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Statement
open SymPlGH.Complexity.Structured

noncomputable section

abbrev GraphMatrixBGHubFlatReshape.F {e : ℕ} (P : Presentation e) := P.bitEncoding
open GraphMatrixBGHubFlatReshape
abbrev GraphMatrixBGHubFlatReshape.R {e : ℕ} (P : Presentation e) := listBitEncoding (F P)
abbrev RR {e : ℕ} (P : Presentation e) := listBitEncoding (R P)
abbrev RRR {e : ℕ} (P : Presentation e) := listBitEncoding (RR P)
abbrev GraphMatrixBGHubFlatReshape.Rows {e : ℕ} (P : Presentation e) :=
  prodBitEncoding (R P) (prodBitEncoding (R P) (R P))
abbrev GraphMatrixBGHubFlatReshape.Input {e : ℕ} (P : Presentation e) :=
  prodBitEncoding (Rows P) (R P)

/-- Reconstruct the three-level answer array from one flat oracle
response word, using the physical candidate frames as dimensions. -/
def bgHubFlatReshapeProgram
    {e : ℕ} (P : Presentation e) :
    Program ((List P.K × (List P.K × List P.K)) × List P.K)
      (List (List (List P.K))) (Input P) (RRR P) := by
  let nodes := projectFirst (Rows P) (R P)
  let flat := projectSecond (Rows P) (R P)
  let first := (projectFirst (R P)
    (prodBitEncoding (R P) (R P))).comp nodes
  let tail := (projectSecond (R P)
    (prodBitEncoding (R P) (R P))).comp nodes
  let second := (projectFirst (R P) (R P)).comp tail
  let third := (projectSecond (R P) (R P)).comp tail
  let pairs := (cartesianFramedList (F P) (F P)).comp
    (third.fanout second)
  let rows := (framedFixedWidthGridReshape
    (prodBitEncoding (F P) (F P)) (F P) (F P)).comp
      ((pairs.fanout first).fanout flat)
  exact (framedFixedWidthGridReshape (F P) (F P) (R P)).comp
    ((third.fanout second).fanout rows)

/-- The flat reshape program cuts the flat answer list into the three-level grid shape given by the
    node lists. -/
@[simp] theorem bgHubFlatReshapeProgram_run
    {e : ℕ} (P : Presentation e)
    (first second third flat : List P.K) :
    (bgHubFlatReshapeProgram P).run
      ((first, (second, third)), flat) =
    (List.replicate third.length second.length).splitLengths
      ((List.replicate
        (third.flatMap fun _ => second.map fun _ => ()).length
        first.length).splitLengths flat) := by
  simp [bgHubFlatReshapeProgram,
    cartesianFramedList_run]

/-- On a complete rectangular packet the paid two-stage splitter
inverts the printer's two flattenings exactly. -/
theorem bgHubFlatReshapeProgram_complete
    {e : ℕ} (P : Presentation e)
    (first second third : List P.K)
    (grid : List (List (List P.K)))
    (hthird : grid.length = third.length)
    (hsecond : ∀ slab ∈ grid, slab.length = second.length)
    (hfirst : ∀ slab ∈ grid, ∀ row ∈ slab,
      row.length = first.length) :
    (bgHubFlatReshapeProgram P).run
      ((first, (second, third)), grid.flatten.flatten) = grid := by
  rw [bgHubFlatReshapeProgram_run]
  have hflattenLength : grid.flatten.length =
      third.length * second.length := by
    rw [List.length_flatten]
    have hmap : grid.map List.length =
        grid.map (fun _ => second.length) := by
      apply List.map_congr_left
      intro slab hslab
      exact hsecond slab hslab
    rw [hmap]
    simp [hthird]
  have hflattenWidth : ∀ row ∈ grid.flatten,
      row.length = first.length := by
    intro row hrow
    obtain ⟨slab, hslab, hrowIn⟩ := List.mem_flatten.mp hrow
    exact hfirst slab hslab row hrowIn
  have hinner :
      (List.replicate (third.length * second.length)
        first.length).splitLengths grid.flatten.flatten =
      grid.flatten := by
    rw [← hflattenLength]
    exact fixedWidth_splitLengths_flatten grid.flatten
      first.length hflattenWidth
  have hpairLength :
      (third.flatMap fun _ => second.map fun _ => ()).length =
        third.length * second.length := by simp
  rw [hpairLength]
  rw [hinner]
  rw [← hthird]
  exact fixedWidth_splitLengths_flatten grid
    second.length hsecond

/-- On the genuine oracle responses of the printed graph grid, the
paid splitter produces precisely the exact-field three-axis samples. -/
theorem BGHubClassChart.reshape_flatGrid_fieldValues
    {d e : ℕ} (chart : BGHubClassChart d)
    (P : Presentation e) (source : Code) :
    (bgHubFlatReshapeProgram P).run
      ((chart.firstNodes P,
          (chart.secondNodes P source.val.variableCount,
            chart.thirdNodes P source.val.variableCount)),
        ((chart.flatGridProgram P).run source).map
          (value (fun i j => (chart.B i j : P.K)))) =
      threeMomentSamples
        (fun config => (chart.hubMomentFirst config : P.K))
        (fun config => (chart.hubMomentSecond config : P.K))
        (fun config => (chart.hubMomentThird config : P.K))
        (fun config =>
          ((edgeWeight chart.B (edgesOfCode source) config.1 : ℚ) : P.K))
        (chart.firstNodes P).length
        (chart.secondNodes P source.val.variableCount).length
        (chart.thirdNodes P source.val.variableCount).length := by
  let samples := threeMomentSamples
    (fun config => (chart.hubMomentFirst config : P.K))
    (fun config => (chart.hubMomentSecond config : P.K))
    (fun config => (chart.hubMomentThird config : P.K))
    (fun config =>
      ((edgeWeight chart.B (edgesOfCode source) config.1 : ℚ) : P.K))
    (chart.firstNodes P).length
    (chart.secondNodes P source.val.variableCount).length
    (chart.thirdNodes P source.val.variableCount).length
  have hflat :
      ((chart.flatGridProgram P).run source).map
          (value (fun i j => (chart.B i j : P.K))) =
        samples.flatten.flatten := by
    rw [chart.flatGridProgram_run]
    simp only [List.map_flatten]
    exact congrArg (fun grid : List (List (List P.K)) =>
      grid.flatten.flatten)
      (chart.grid_fieldValues_eq_threeMomentSamples P source)
  rw [hflat]
  apply bgHubFlatReshapeProgram_complete
  · simp [samples, threeMomentSamples]
  · intro slab hslab
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hslab
    simp
  · intro slab hslab row hrow
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hslab
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrow
    simp

end
end SymPlGH.Problem.GraphMatrix
