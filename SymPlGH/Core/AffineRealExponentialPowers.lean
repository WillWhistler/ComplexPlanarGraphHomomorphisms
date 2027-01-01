module

public import SymPlGH.Core.AffinePolynomialClosure
public import SymPlGH.Core.MonoidCharacterClassTransfer
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompleteLatticeIntervals
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.WithTopology

/-!
# Real powers in a positive Hadamard closure

An exponential ray is in the polynomial closure of its integer
samples. Equal monomial values at exponent one stay equal at
every real exponent because the underlying exponents are real.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open Problem.CaiChen
open scoped Classical BigOperators

variable {I : Type*} [Fintype I]

/-- Integer samples suffice for all real powers, in the ambient
polynomial closure over the complex field. -/
theorem exp_real_mul_mem_polynomialClosure_of_nat
    (S : Set (I → ℂ)) (v : I → ℝ)
    (samples : ∀ n : ℕ, (fun i => (Real.exp ((n : ℝ) * v i) : ℂ)) ∈ polynomialClosure S)
    (t : ℝ) :
    (fun i => (Real.exp (t * v i) : ℂ)) ∈ polynomialClosure S := by
  intro p vanishes
  let exponent (e : p.support) : ℝ := ∑ i, v i * (e.val i : ℝ)
  let character (e : p.support) := powersHom ℂ (Real.exp (exponent e) : ℂ)
  let coefficient (e : p.support) := p.coeff e.val
  let value (s : ℝ) (e : p.support) := (Real.exp (s * exponent e) : ℂ)
  have evaluate (s : ℝ) :
      MvPolynomial.eval (fun i => (Real.exp (s * v i) : ℂ)) p =
        ∑ e : p.support, coefficient e * value s e := by
    rw [MvPolynomial.eval_eq', ← p.support.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro e _
    congr 1
    simp only [value,← Complex.ofReal_pow,← Complex.ofReal_prod]
    apply congrArg Complex.ofReal
    change (∏ i, Real.exp (s * v i) ^ e.val i) = Real.exp (s * ∑ i, v i * (e.val i : ℝ))
    rw [Finset.mul_sum,Real.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  have same (e f : p.support) (equal : character e = character f) : value t e = value t f := by
    have base := (powersHom ℂ).injective equal
    have exponents : exponent e = exponent f := Real.exp_injective (Complex.ofReal_injective base)
    simp only [value,exponents]
  have zero (n : Multiplicative ℕ) : ∑ e : p.support, coefficient e * character e n = 0 := by
    have actual := samples n.toAdd p vanishes
    rw [evaluate] at actual
    simpa only [character,value,powersHom_apply,Real.exp_natCast_mul,Complex.ofReal_pow] using actual
  rw [evaluate]
  exact characterSum_zero_of_class_constant_values character coefficient (value t) same zero

end SymPlGH
