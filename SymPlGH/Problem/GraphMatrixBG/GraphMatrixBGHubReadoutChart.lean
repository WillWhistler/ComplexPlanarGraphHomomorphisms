module

public import SymPlGH.Problem.GraphMatrixBG.GraphMatrixBGHubClassFilter
public import SymPlGH.Problem.GraphMatrixBG.GraphMatrixBGHubCoefficientReadout

/-!
# Class data for exact BG coefficient readout

The paid readout uses one pair of class sizes for each ordered
choice of the two hub colours.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Statement
open scoped BigOperators Classical

/-- Retain the multiplicity of the ordered pairs when two different
hub pairs have the same ordered sizes. -/
noncomputable def BGHubClassChart.hubClassSizes {d : ℕ}
    (chart : BGHubClassChart d) (K : Type*) [Semiring K] : List (K × K) :=
  ((Finset.univ.filter fun pair : Fin d × Fin d => chart.B pair.1 pair.2 = chart.s).toList).map
    fun pair => ((chart.classCard pair.1 : K), (chart.classCard pair.2 : K))

/-- The hub class multiplicity computed from the class sizes is the image of the chart's hub
    multiplicity. -/
theorem BGHubClassChart.hubClassMultiplicity_eq {d : ℕ}
    (chart : BGHubClassChart d) (K : Type*) [Field K] [Algebra ℚ K] (n k : ℕ) :
    hubClassMultiplicity (chart.hubClassSizes K) n k = algebraMap ℚ K (chart.hubMultiplicity n k) := by
  simp only [hubClassMultiplicity, BGHubClassChart.hubClassSizes, List.map_map, Function.comp_def,
    BGHubClassChart.hubMultiplicity, map_sum, map_mul, map_pow, map_natCast]
  rw [← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset]

end SymPlGH.Problem.GraphMatrix
