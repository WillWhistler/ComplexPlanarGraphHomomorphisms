module

public import SymPlGH.Problem.GraphMatrixBG.GraphMatrixBGHubMomentGridProgram
public import SymPlGH.Problem.GraphMatrix.GraphMatrixRationalCastHardness
public import Mathlib.Tactic

/-!
# Field-valued sample semantics for the paid BG graph grid

The rational normalized Gram chart is interpreted in the exact field
of the presentation. The same physical source graph word is queried;
all field values are the algebra-map images of rational moments.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators
open SymPlGH.Statement

/-- Every physical hub query gives the corresponding three-axis
moment over the exact field containing the rational chart. -/
theorem BGHubClassChart.unpinnedHub_fieldValue_eq_moment
    {d e : ℕ} (chart : BGHubClassChart d)
    (P : Presentation e) (source : Code) (h t u : ℕ) :
    value (fun i j => (chart.B i j : P.K))
      (bgUnpinnedHubMomentCode source h t u) =
      ∑ config :
          (Fin source.val.variableCount → Fin d) × (Fin d × Fin d),
        ((edgeWeight chart.B (edgesOfCode source) config.1 : ℚ) : P.K) *
          (chart.hubMomentFirst config : P.K) ^ h *
          (chart.hubMomentSecond config : P.K) ^ t *
          (chart.hubMomentThird config : P.K) ^ u := by
  rw [value_rational_cast P chart.B,
    chart.unpinnedHub_value_eq_moment]
  simp only [map_sum, map_mul, map_pow]
  simp

/-- The nested oracle answer grid printed by `gridProgram` is exactly
the sample array consumed by the checked three-axis inverse. -/
theorem BGHubClassChart.grid_fieldValues_eq_threeMomentSamples
    {d e : ℕ} (chart : BGHubClassChart d)
    (P : Presentation e) (source : Code) :
    ((chart.gridProgram P).run source).map
      (fun slab => slab.map
        (fun row => row.map
          (value (fun i j => (chart.B i j : P.K))))) =
      threeMomentSamples
        (fun config => (chart.hubMomentFirst config : P.K))
        (fun config => (chart.hubMomentSecond config : P.K))
        (fun config => (chart.hubMomentThird config : P.K))
        (fun config =>
          ((edgeWeight chart.B (edgesOfCode source) config.1 : ℚ) : P.K))
        (chart.firstNodes P).length
        (chart.secondNodes P source.val.variableCount).length
        (chart.thirdNodes P source.val.variableCount).length := by
  simp [threeMomentSamples,
    List.ofFn_eq_map, List.map_map,
    ← List.map_coe_finRange_eq_range,
    chart.unpinnedHub_fieldValue_eq_moment]

/-- The coefficient at a selected third-axis value is the original
rational class coefficient, embedded into the presentation field. -/
theorem BGHubClassChart.fieldSelectedWeights_get_eq
    {d e n : ℕ} (chart : BGHubClassChart d)
    (P : Presentation e) [Inhabited P.K]
    (edges : List (Fin n × Fin n))
    (nodes₃ : List P.K) (i : Fin nodes₃.length) (k : ℕ)
    (hi : nodes₃[i.val]! = (chart.s ^ k : P.K)) :
    (threeMomentSelectedWeights
      (fun config => (chart.hubMomentFirst config : P.K))
      (fun config => (chart.hubMomentSecond config : P.K))
      (fun config => (chart.hubMomentThird config : P.K))
      (fun config =>
        ((edgeWeight chart.B edges config.1 : ℚ) : P.K))
      (chart.s : P.K) (chart.s ^ n : P.K) nodes₃)[i.val]! =
      (chart.selectedMomentWeight edges k : P.K) := by
  classical
  simp only [threeMomentSelectedWeights]
  have hidx :
      (List.ofFn fun j : Fin nodes₃.length =>
        Core.momentFiberWeight
          (fun config => (chart.hubMomentThird config : P.K))
          (fun config =>
            if (chart.hubMomentFirst config : P.K) = chart.s ∧
                (chart.hubMomentSecond config : P.K) = chart.s ^ n then
              ((edgeWeight chart.B edges config.1 : ℚ) : P.K)
            else 0)
          (nodes₃.get j))[i.val]! =
        Core.momentFiberWeight
          (fun config => (chart.hubMomentThird config : P.K))
          (fun config =>
            if (chart.hubMomentFirst config : P.K) = chart.s ∧
                (chart.hubMomentSecond config : P.K) = chart.s ^ n then
              ((edgeWeight chart.B edges config.1 : ℚ) : P.K)
            else 0)
          (nodes₃.get i) := by simp
  rw [hidx, show nodes₃.get i = nodes₃[i.val]! by simp, hi]
  unfold Core.momentFiberWeight BGHubClassChart.selectedMomentWeight
  rw [Finset.sum_filter]
  haveI : CharZero P.K :=
    charZero_of_injective_algebraMap (algebraMap ℚ P.K).injective
  rw [Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro config _
  have h₁ :
      ((chart.hubMomentFirst config : P.K) = (chart.s : P.K)) ↔
        chart.hubMomentFirst config = chart.s := Rat.cast_inj
  have h₂ :
      ((chart.hubMomentSecond config : P.K) = (chart.s ^ n : P.K)) ↔
        chart.hubMomentSecond config = chart.s ^ n := by
    simpa only [Rat.cast_pow] using
      (Rat.cast_inj :
        (chart.hubMomentSecond config : P.K) =
          ((chart.s ^ n : ℚ) : P.K) ↔ _)
  have h₃ :
      ((chart.hubMomentThird config : P.K) = (chart.s ^ k : P.K)) ↔
        chart.hubMomentThird config = chart.s ^ k := by
    simpa only [Rat.cast_pow] using
      (Rat.cast_inj :
        (chart.hubMomentThird config : P.K) =
          ((chart.s ^ k : ℚ) : P.K) ↔ _)
  by_cases hfirst : chart.hubMomentFirst config = chart.s <;>
    by_cases hsecond : chart.hubMomentSecond config = chart.s ^ n <;>
    by_cases hthird : chart.hubMomentThird config = chart.s ^ k <;>
    simp [h₁, h₂, h₃, hfirst, hsecond, hthird]

end SymPlGH.Problem.GraphMatrix
