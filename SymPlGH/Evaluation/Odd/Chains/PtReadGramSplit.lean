module

public import SymPlGH.Evaluation.Odd.Chains.PtReadLegFaithful
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.WithTopology
/-!
# The Gram of a chart at a point from a split of its initial projection (Lemma 15.17)

Lemma 15.17 (the legs act on `S` and `Sᵛ` at the matching cut; `C = S Sᵛ`) and Section 15 (the realization of
each probe in its wire twin).

When the initial projection of a chart splits as `χ ψ = p E` with `p` read as the identity at the point `t₀` and `E`
idempotent, the Gram `χ̂ᴴ χ̂` of the chart at `t₀` is the reading of `E` at `t₀` (`gram_eq_of_split`). A matrix whose
rows at `t₀` are fixed by the readings `f_(t₀) ⊗ E_(t₀)` of a product (as the rows of a code under a product of
range projections) then has its second-leg rows at `t₀` fixed by the Gram (`gram_rows_right_of_split`), and likewise
on the first leg (`gram_rows_left_of_split`): the row premises of the faithfulness of the left and the right legs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (K : PtRead C)

namespace PtRead

/-- **The Gram of a chart at `t₀` is the reading at `t₀` of the idempotent of a split `χ ψ = p E` of its initial
projection** with `p` read as the identity at `t₀`. -/
theorem gram_eq_of_split {X Wd : C} {χ : X ⟶ Wd} {ψ : Wd ⟶ X} {p E : X ⟶ X} (hχ : K.act χ) (hψ : K.act ψ)
    (hp : K.act p) (hE : K.act E) (hψr : K.rd ψ = (K.rd χ)ᴴ) (hsplit : χ ≫ ψ = p ≫ E) (t₀ : K.Pt)
    (hpr : ∀ y y', K.rd p (t₀, y) (t₀, y') = if y = y' then 1 else 0) (b b' : K.ι X) :
    ∑ v, star (K.rd χ (t₀, v) (t₀, b)) * K.rd χ (t₀, v) (t₀, b') = K.rd E (t₀, b) (t₀, b') := by
  have e1 : K.rd (χ ≫ ψ) (t₀, b) (t₀, b') = ∑ v, star (K.rd χ (t₀, v) (t₀, b)) * K.rd χ (t₀, v) (t₀, b') := by
    rw [K.rd_comp hχ hψ, hψr, Matrix.mul_apply, K.sum_pair,
      Finset.sum_eq_single t₀ (fun t _ ht => Finset.sum_eq_zero fun v _ => by
        rw [Matrix.conjTranspose_apply, K.rd_diag hχ (t, v) (t₀, b) ht, star_zero, zero_mul]) (by simp)]
    rfl
  have e2 : K.rd (p ≫ E) (t₀, b) (t₀, b') = K.rd E (t₀, b) (t₀, b') := by
    rw [K.rd_comp hp hE, Matrix.mul_apply, K.sum_pair,
      Finset.sum_eq_single t₀ (fun t _ ht => Finset.sum_eq_zero fun y _ => by
        rw [K.rd_diag hE (t₀, b) (t, y) (Ne.symm ht), zero_mul]) (by simp)]
    simp only [hpr, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← e1, hsplit, e2]

end PtRead

end SymPlGH.Evaluation.Odd.Chains
