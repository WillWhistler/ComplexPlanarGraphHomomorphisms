module

public import SymPlGH.Problem.GridMomentPositiveTieWeights
public import SymPlGH.Problem.Paid.PaidPositiveGridFamily

/-!
# Exact field targets for the rational tied probes

One label is the constant baseline. The other labels change one tie
at a time. Their entries have positive rational values, represented
directly as units of the algebraic closure.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (Qbar)
open PlanarHom.Boolean (Cube W tensor)
open SymPlGH.Bridge (qbarComplexEmbedding)
open scoped Classical BigOperators

variable {d e a : ℕ}

/-- The last label is the baseline. Earlier labels select one tie. -/
def gridProbeParameters (group : Fin e → Fin a) (label : Fin (a + 1)) : Fin e → ℝ :=
  (Fin.lastCases (fun _ => 1 / 2) (fun g h => if h = g then 1 / 3 else 1 / 2) label) ∘ group

/-- The last grid probe parameter is constantly one half. -/
@[simp] theorem gridProbeParameters_last (group : Fin e → Fin a) :
    gridProbeParameters group (Fin.last a) = fun _ => 1 / 2 := by
  simp [gridProbeParameters,Function.comp_def]

/-- The grid probe parameter of group `g` is the positive tie probe of `g`. -/
@[simp] theorem gridProbeParameters_castSucc (group : Fin e → Fin a) (g : Fin a) :
    gridProbeParameters group g.castSucc = positiveTieProbe group g := by
  funext j
  by_cases same : group j = g <;> simp [gridProbeParameters,positiveTieProbe,same]

def gridProbeRationals (group : Fin e → Fin a) (label : Fin (a+1)) : Fin e → ℚ :=
  Fin.lastCases (fun _ => 1 / 2)
    (fun g j => if group j = g then 1 / 3 else 1 / 2) label

private theorem gridProbeRationals_positive (group : Fin e → Fin a) (label : Fin (a+1)) (j : Fin e) :
    0 < gridProbeRationals group label j := by
  refine Fin.lastCases ?_ (fun i => ?_) label
  · norm_num [gridProbeRationals]
  · by_cases eq : group j = i <;> norm_num [gridProbeRationals,eq]

private theorem gridProbeRationals_cast (group : Fin e → Fin a) (label : Fin (a+1)) (j : Fin e) :
    (gridProbeRationals group label j : ℝ) = gridProbeParameters group label j := by
  refine Fin.lastCases ?_ (fun i => ?_) label
  · norm_num [gridProbeRationals]
  · by_cases eq : group j = i <;> norm_num [gridProbeRationals,positiveTieProbe,eq]

def gridProbeRationalTable (group : Fin e → Fin a) (σ : Cube d → Cube e)
    (label : Fin (a+1)) (p : Cube d × Cube d) : ℚ :=
  ∏ j, if σ p.1 j = σ p.2 j then 1 else gridProbeRationals group label j

theorem gridProbeRationalTable_positive (group : Fin e → Fin a) (σ : Cube d → Cube e)
    (label : Fin (a+1)) (p : Cube d × Cube d) :
    0 < gridProbeRationalTable group σ label p := by
  apply Finset.prod_pos
  intro j _
  split_ifs
  · exact zero_lt_one
  · exact gridProbeRationals_positive group label j

/-- The exact field target of a rational tied grid probe: the nonzero rational table entry as a
    unit of `Qbar`. -/
def rationalGridProbeTarget (group : Fin e → Fin a) (σ : Cube d → Cube e)
    (label : Fin (a+1)) (p : Cube d × Cube d) : Qbarˣ :=
  Units.mk0 (gridProbeRationalTable group σ label p : Qbar)
    (Rat.cast_ne_zero.mpr (gridProbeRationalTable_positive group σ label p).ne')

/-- The rational grid probe target embeds as the cube tensor of the probe parameters at the mapped
    points. -/
theorem rationalGridProbeTarget_read (group : Fin e → Fin a) (σ : Cube d → Cube e)
    (label : Fin (a+1)) (p : Cube d × Cube d) :
    qbarComplexEmbedding (rationalGridProbeTarget group σ label p : Qbar) =
      (tensor (gridProbeParameters group label) (σ p.1) (σ p.2) : ℂ) := by
  change qbarComplexEmbedding (gridProbeRationalTable group σ label p : Qbar) = _
  rw [map_ratCast]
  simp only [gridProbeRationalTable,tensor,Complex.ofReal_prod,W,Rat.cast_prod]
  apply Finset.prod_congr rfl
  intro j _
  by_cases equal : σ p.1 j = σ p.2 j
  · simp [equal]
  · simp only [ite_eq_right equal,← gridProbeRationals_cast,Complex.ofReal_ratCast]

/-- The rational grid probe target has positive real part. -/
theorem rationalGridProbeTarget_re_positive (group : Fin e → Fin a) (σ : Cube d → Cube e)
    (label : Fin (a+1)) (p : Cube d × Cube d) :
    0 < (qbarComplexEmbedding (rationalGridProbeTarget group σ label p : Qbar)).re := by
  change 0 < (qbarComplexEmbedding (gridProbeRationalTable group σ label p : Qbar)).re
  rw [map_ratCast,Complex.ratCast_re]
  exact_mod_cast gridProbeRationalTable_positive group σ label p

end SymPlGH.TwoSorted
