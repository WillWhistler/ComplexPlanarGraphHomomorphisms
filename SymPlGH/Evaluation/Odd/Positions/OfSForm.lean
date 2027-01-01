module

public import SymPlGH.Evaluation.Odd.Positions.Charts
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Star.Unitary
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Polynomial.Monomial
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence

/-!
# The flat form of an S-form

Corollary 15.10 with Lemma 15.8 (flat factors), read in the
normalization `U = q^{-1/2} H` of Section 15.

`FlatForm.ofSForm` turns the `SForm` of the core (Corollary 15.10: `MaskedDoubleHadamardForm.sForm`
with `sForm_K_unit`, `sForm_A_unit`) into the normalized `FlatForm` on which the chart
calculations of `Positions/Charts.lean` are stated. The column orthogonality of the square
factors `A_J` follows from their row orthogonality (`colA_of_rowA`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Positions

open Matrix SymPlGH.Evaluation.Odd.Structure
open scoped BigOperators ComplexConjugate

/-- A square matrix with `A A^* = k 1`, `k ≠ 0`, also has `A^* A = k 1`. -/
theorem colA_of_rowA {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (k : ℂ)
    (hk : k ≠ 0) (row : A * Aᴴ = k • 1) : Aᴴ * A = k • 1 := by
  have one : (k⁻¹ • A) * Aᴴ = 1 := by
    rw [Matrix.smul_mul,row,smul_smul,inv_mul_cancel₀ hk,one_smul]
  have := mul_eq_one_comm.mp one
  rw [Matrix.mul_smul] at this
  calc Aᴴ * A = k • (k⁻¹ • (Aᴴ * A)) := by rw [smul_smul,mul_inv_cancel₀ hk,one_smul]
    _ = k • 1 := by rw [this]

theorem row_sum_ofSForm {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] (M : Matrix m n ℂ)
    (k : ℂ) (h : M * Mᴴ = k • 1) (i i' : m) :
    ∑ j, M i j * conj (M i' j) = if i = i' then k else 0 := by
  have e := congrFun (congrFun h i) i'
  simp only [Matrix.mul_apply,conjTranspose_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,mul_ite,
    mul_one,mul_zero] at e
  simpa [Complex.star_def] using e

theorem col_sum_ofSForm {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (M : Matrix m n ℂ)
    (k : ℂ) (h : Mᴴ * M = k • 1) (j j' : n) :
    ∑ i, conj (M i j) * M i j' = if j = j' then k else 0 := by
  have e := congrFun (congrFun h j) j'
  simp only [Matrix.mul_apply,conjTranspose_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,mul_ite,
    mul_one,mul_zero] at e
  simpa [Complex.star_def] using e

variable {Λ ρ 𝒥 σ : Type} [Fintype Λ] [Fintype ρ] [Fintype 𝒥] [Fintype σ]
  [DecidableEq Λ] [DecidableEq ρ] [DecidableEq 𝒥] [DecidableEq σ]

/-- **Corollary 15.10 with Lemma 15.8, normalized.** An S-form of `H` with unimodular factors and square
classes gives the flat normalized form of `c • H` whenever `c² h_R a = 1` (`c = q^{-1/2}`). -/
def FlatForm.ofSForm {H : Matrix (Λ × ρ) (𝒥 × σ) ℂ} (F : SForm H) (c : ℝ)
    (unitK : ∀ l r J, F.K l r J ∈ unitary ℂ) (unitA : ∀ J l s, F.A J l s ∈ unitary ℂ)
    (colA : ∀ J, (F.A J)ᴴ * F.A J = (Fintype.card Λ : ℂ) • 1)
    (card_ρ : Fintype.card ρ = Fintype.card 𝒥) (card_Λ : Fintype.card Λ = Fintype.card σ)
    (scale : (c : ℂ) ^ 2 * (Fintype.card ρ * Fintype.card σ) = 1) :
    FlatForm ((c : ℂ) • H) where
  K := F.K
  A := F.A
  c := c
  factor t r J s := by simp [F.factor]
  flatK t r J := by simpa [Complex.star_def] using Unitary.mul_star_self_of_mem (unitK t r J)
  flatA J t s := by simpa [Complex.star_def] using Unitary.mul_star_self_of_mem (unitA J t s)
  rowK t := row_sum_ofSForm _ _ (F.rowK t)
  colK t := col_sum_ofSForm _ _ (F.colK t)
  rowA J := row_sum_ofSForm _ _ (F.rowA J)
  colA J := col_sum_ofSForm _ _ (colA J)
  card_ρ := card_ρ
  card_Λ := card_Λ
  scale := scale

/-- In the square case (`A_J` indexed by one type on both sides, as in the
S-form of Corollary 15.10) the column hypothesis of `ofSForm` holds. -/
theorem SForm.colA_square {ι ρ 𝒥 : Type} [Fintype ι] [Fintype ρ] [Fintype 𝒥] [DecidableEq ι]
    [DecidableEq ρ] [DecidableEq 𝒥] [Nonempty ι] {H : Matrix (ι × ρ) (𝒥 × ι) ℂ} (F : SForm H)
    (J : 𝒥) : (F.A J)ᴴ * F.A J = (Fintype.card ι : ℂ) • 1 :=
  colA_of_rowA _ _ (by exact_mod_cast Fintype.card_ne_zero) (F.rowA J)

end SymPlGH.Evaluation.Odd.Positions
