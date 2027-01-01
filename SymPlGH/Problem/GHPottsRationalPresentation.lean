module

public import SymPlGH.Problem.Planar.PlanarHomComparison
public import SymPlGH.Problem.Planar.PlanarHomMixedComparison
public import PlanarHom.ProperColoringPottsReduction

/-!
# Rational coloring and positive Potts GH presentations

These are the public plane-multigraph problems corresponding to the
one-matrix PlanarHom hard-source chain. Their exact field has its
single rational coordinate and the canonical embedding in Qbar.
-/

@[expose] public section

namespace PlanarCounting.Statement

/-- Rational coordinates in the exact field format used by the public
GH challenge. -/
noncomputable def rationalExactField : ExactFieldPresentation where
  K := ℚ
  field := inferInstance
  algebra := inferInstance
  dimension := 1
  coordinates := PlanarHom.ProperColoringPottsReduction.rationalBasis.equivFun
  intoQbar := algebraMap ℚ Qbar

end PlanarCounting.Statement

namespace SymPlGH.GHStatement

open PlanarCounting.Statement

/-- The positive Potts interaction `I + J` on a fixed number of
colors, with diagonal weight two. -/
noncomputable def rationalPositivePottsPresentation (q : ℕ) :
    Presentation q where
  field := rationalExactField
  interaction := {
    table i j := if i = j then 2 else 1
    symmetric i j := by
      by_cases h : i = j
      · simp [h]
      · simp [h, Ne.symm h]
  }

end SymPlGH.GHStatement
