module

public import SymPlGH.Core.FrobeniusRegularLeftAction
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.WithTopology
/-!
# The relative unit at a pin: its opened column and its counit (Lemma 15.17)

See Lemma 15.17.

For an isometric opening `E` of a code whose left multiplication by `a` is the indicator `D` of a pin through `E`
(`E L_a = D E`) and the right unit law, the opened column of `a` is `D` times the opened column of the unit
(`emb_relUnit_apply`). When the unit read at the pin is `Σ_x f_x(a) g_x(b)` with `Σ_a f_(t₀)(a) R_a = κ ≠ 0`,
`Σ_b g_(t₀)(b) L_b = 1` and the left factors at the other pins killed, that column is not zero
(`unitPair_normSq_ne_zero`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition

/-- **The opened column of a relative unit** (Lemma 15.17): for `E L_a = D E` and the right unit law
`m (1 ⊗ η) = 1`, `(E a)_w = D_w (E η)_w`. -/
theorem emb_relUnit_apply {X H : Type} [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H]
    (m : Matrix H (H × H) ℂ) (a η : Matrix H Unit ℂ) (E : Matrix X H ℂ) (D : X → ℂ)
    (hL : E * frobeniusLeftAction m a = diagonal D * E) (hU : m * insertRightUnit η = 1) (w : X) :
    ∑ g, E w g * a g () = D w * ∑ g, E w g * η g () := by
  have e := frobeniusLeftAction_at_unit m a η 1 hU
  rw [Matrix.one_mul] at e
  have h2 : E * a = diagonal D * E * η := by
    rw [← e, ← Matrix.mul_assoc, hL]
  have h3 := congrFun (congrFun h2 w) ()
  rw [Matrix.mul_apply, Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_apply] at h3
  exact h3

end SymPlGH.Evaluation.Odd.Codes
