module

public import SymPlGH.Core.Boolean.BooleanModFourQuadraticPivot
public import Mathlib.Tactic.Ring

/-!
# Exact mod-four phase at one Boolean pair split

The polar form of a mod-four Boolean phase may have nonzero diagonal.
The pair split therefore retains its two pivot-to-remainder couplings.
This is the algebraic identity required before a pivot can be used by
a recursive Gauss-sum evaluator.
-/

@[expose] public section

namespace SymPlGH.Core

open LinearMap (BilinForm)

namespace BooleanModFourQuadratic

variable {V : Type*} [AddCommGroup V]
variable [Module (ZMod 2) V]
variable {C : BilinForm (ZMod 2) V}

/-- Complete mod-four phase on a pair plus an arbitrary remainder.
The three even terms include both pivot-to-remainder couplings. -/
theorem pair_formula
    (phase : BooleanModFourQuadratic C)
    (u v w : V) (a b : ZMod 2) :
    phase (a • u + b • v + w) =
      z4OfF2 a * phase u +
        z4OfF2 b * phase v + phase w +
          evenLift
            (a * b * C u v +
              a * C u w + b * C v w) := by
  rw [phase.polar, phase.polar,
    phase.map_smul, phase.map_smul]
  simp only [BilinForm.add_left,
    BilinForm.smul_left,
    BilinForm.smul_right]
  rw [show b * (a * C u v) = a * b * C u v by ring]
  simp only [evenLift_add]
  ring

end BooleanModFourQuadratic

end SymPlGH.Core
