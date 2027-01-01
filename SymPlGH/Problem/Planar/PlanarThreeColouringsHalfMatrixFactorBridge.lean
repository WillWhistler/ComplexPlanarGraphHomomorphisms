module

public import SymPlGH.Problem.Numbered.NumberedThreeColouringHalfMatrixCellPowerProgram
public import SymPlGH.Problem.Planar.PlanarThreeColouringFusedAnchorGraphReduction
public import SymPlGH.Problem.Planar.PlanarThreeColouringsVariableFactorBridge
public import SymPlGH.Complexity.Structured.NaturalMultiplication
public import Mathlib.Tactic

/-!
# Conditional recovery with a factor for every physical crossing cell

The fused-anchor formula writer has six graph colour frames. The
half-matrix schedule has one crossing box per printed cell. If a
planarizer proves a factor of two per box on that source graph family,
the product of six and the source-paid cell power is already an exact
standard-TM2 recovery divisor. The graph-to-plane compiler and its count
equation remain explicit inputs.
-/

@[expose] public section

namespace SymPlGH.Problem.PlanarThreeColouringsHalfMatrixFactorBridge

open SymPlGH.Problem
open SymPlGH.Bridge
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact
open NumberedThreeColouringHalfMatrixCellPowerProgram

abbrev N_planarThreeColouringsHalfMatrixFactorBridge := natBitEncoding
noncomputable abbrev S_planarThreeColouringsHalfMatrixFactorBridge :=
  PositiveOneInThreeHardness.targetEncoding
noncomputable abbrev PlanarPlanarThreeColouringsHalfMatrixFactorBridge.G := numberedThreeColouringBitEncoding
open PlanarPlanarThreeColouringsHalfMatrixFactorBridge
noncomputable abbrev P_planarThreeColouringsHalfMatrixFactorBridge := pottsInputBitEncoding

/-- Print the half-matrix factor from the formula's actual typed graph
word, rather than from an unframed binary exponent. -/
noncomputable def sourceCellPower :
    Program PositiveOneInThreeCNF ℕ S_planarThreeColouringsHalfMatrixFactorBridge N_planarThreeColouringsHalfMatrixFactorBridge :=
  graphCellPower.comp positiveOneInThreeToFusedAnchorGraph

/-- The source cell power is the cell power of the fused-anchor graph. -/
@[simp] theorem sourceCellPower_run
    (formula : PositiveOneInThreeCNF) :
    sourceCellPower.run formula =
      graphCellPower.run (fusedAnchorNumberedGraph formula) := by
  simp [sourceCellPower]

/-- The sixfold source colour frame and the factor-two-per-cell power
are multiplied by a checked binary arithmetic program. -/
noncomputable def sourceTotalFactor :
    Program PositiveOneInThreeCNF ℕ S_planarThreeColouringsHalfMatrixFactorBridge N_planarThreeColouringsHalfMatrixFactorBridge :=
  multiplication.comp
    ((constant S_planarThreeColouringsHalfMatrixFactorBridge N_planarThreeColouringsHalfMatrixFactorBridge 6).fanout sourceCellPower)

/-- The total factor is six times the cell power. -/
@[simp] theorem sourceTotalFactor_run
    (formula : PositiveOneInThreeCNF) :
    sourceTotalFactor.run formula =
      6 * graphCellPower.run (fusedAnchorNumberedGraph formula) := by
  simp [sourceTotalFactor]

/-- The total factor is positive. -/
theorem sourceTotalFactor_positive
    (formula : PositiveOneInThreeCNF) :
    0 < sourceTotalFactor.run formula := by
  rw [sourceTotalFactor_run]
  have hcell := graphCellPower_positive (fusedAnchorNumberedGraph formula)
  omega

/-- Conditional single-query recovery. The premise is the precise
factor-two count law for the *actual* schedule on fused-anchor graphs. -/
noncomputable def sourceCellFactorRecovery
    (planarizer : Program NumberedThreeColouringGraph
      PlanarPottsInput G P_planarThreeColouringsHalfMatrixFactorBridge)
    (hcount : ∀ formula : PositiveOneInThreeCNF,
      planarThreeColouringCount
        (planarizer.run (fusedAnchorNumberedGraph formula)) =
          graphCellPower.run (fusedAnchorNumberedGraph formula) *
            (fusedAnchorNumberedGraph formula).count) :
    ProgramRecovery S_planarThreeColouringsHalfMatrixFactorBridge P_planarThreeColouringsHalfMatrixFactorBridge N_planarThreeColouringsHalfMatrixFactorBridge N_planarThreeColouringsHalfMatrixFactorBridge
      PositiveOneInThreeCNF.count planarThreeColouringCount :=
  positiveOneInThreeVariableFactorRecovery
    (planarizer.comp positiveOneInThreeToFusedAnchorGraph)
    sourceTotalFactor sourceTotalFactor_positive (by
      intro formula
      rw [Program.comp_run, positiveOneInThreeToFusedAnchorGraph_run,
        hcount formula, sourceTotalFactor_run,
        fusedAnchorNumberedGraph_count]
      ac_rfl)

end SymPlGH.Problem.PlanarThreeColouringsHalfMatrixFactorBridge
