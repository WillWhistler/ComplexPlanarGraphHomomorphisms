module

public import SymPlGH.Core.PositiveHadamardPowerClosureCompatibility
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Analysis.Normed.MulAction
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.WithTopology

/-!
# Top indicator in a positive power closure

A positive tuple with entries at most one tends under powers
to the indicator of its unit entries. The indicator has exact
field values, and continuity of polynomial evaluation puts it
in the affine closure of the positive powers.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open Filter MvPolynomial
open scoped Classical Topology

variable {I K : Type} [Field K]

/-- The indicator of the unit-modulus entries lies in the positive Hadamard power closure. -/
theorem unitIndicator_mem_positiveHadamardPowerClosure
    (a : I → K) (ρ : I → ℝ) (embed : K →+* ℂ)
    (read : ∀ i, embed (a i) = (ρ i : ℂ))
    (positive : ∀ i, 0 < ρ i) (bounded : ∀ i, ρ i ≤ 1) :
    (fun i => if a i = 1 then (1 : K) else 0) ∈ polynomialClosure (positiveHadamardPowers a) := by
  let indicator (i : I) : K := if a i = 1 then 1 else 0
  intro P vanishes
  have advance : Tendsto (fun n : ℕ => n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  have powers : Tendsto (fun (n : ℕ) i => embed (a i ^ (n+1)))
      atTop (𝓝 (embed ∘ indicator)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    by_cases one : a i = 1
    · simpa only [one, one_pow, map_one, Function.comp_apply, indicator, ite_true]
        using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1))
    · have strict : ρ i < 1 := lt_of_le_of_ne (bounded i) (fun eq => one (embed.injective
        (by rw [read, eq, Complex.ofReal_one, map_one])))
      have norm : ‖embed (a i)‖ < 1 := by
        rw [read, Complex.norm_of_nonneg (positive i).le]
        exact strict
      simpa only [Function.comp_def, indicator, one, ite_false, map_zero, map_pow]
        using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one norm).comp advance
  have evaluated := ((MvPolynomial.continuous_eval (p := map embed P)).tendsto
    (embed ∘ indicator)).comp powers
  have sameZero :
      (fun n : ℕ => eval (fun i => embed (a i ^ (n+1))) (map embed P)) = fun _ => 0 := by
    funext n
    have zero := vanishes (fun i => a i ^ (n+1)) ⟨n,rfl⟩
    change eval (embed ∘ (fun i => a i ^ (n+1))) (map embed P) = 0
    rw [← MvPolynomial.map_eval, zero, map_zero]
  have zeroLimit :
      Tendsto (fun n : ℕ => eval (fun i => embed (a i ^ (n+1))) (map embed P)) atTop (𝓝 0) :=
    sameZero.symm ▸ tendsto_const_nhds
  have zero := tendsto_nhds_unique evaluated zeroLimit
  apply embed.injective
  rw [MvPolynomial.map_eval, map_zero]
  exact zero

end SymPlGH
