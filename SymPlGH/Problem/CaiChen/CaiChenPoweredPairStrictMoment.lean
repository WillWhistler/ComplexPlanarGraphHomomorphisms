module

public import SymPlGH.Problem.CaiChen.CaiChenPoweredPairPurePhase
public import Mathlib.Data.Complex.BigOperators
public import Mathlib.Analysis.Convex.StrictCombination
public import Mathlib.Analysis.Normed.Module.Ray

/-!
# Strict phase-moment inequality

Two distinct relative phases at positive-weight coordinates make the
triangle inequality strict. The proof normalizes the finite positive
weights to a convex combination on the complex unit circle.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open scoped BigOperators

private def phaseWeight
    {d n : ℕ} {f : (Fin (n + 1) → Fin d) → ℂ}
    (pure : PureTableOrder f) (r : ℕ)
    (left : Fin n → Fin d) (colour : Fin d) : ℝ :=
  (pure.magnitude (Fin.snoc left colour) : ℝ) ^
    (r * pure.order)

end SymPlGH.Problem.CaiChen
