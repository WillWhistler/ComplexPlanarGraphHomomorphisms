module

public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.BigOperators.Group.Finset.Indicator
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Polynomial.Monomial
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

/-!
# Tensor factors of a symmetric complex Hadamard matrix

Lemma 33.6 (`U' ⊗ V'` is Hadamard, so
`U' U'* = s I` and `V' V'* = m I` by the diagonal entries; at diagonal one,
`U` and `V` have diagonal one). If a symmetric complex Hadamard matrix `H`
with unit diagonal reads `H(y,y') = g(y) g(y') U(p,p') V(x,x')` in coordinates
`φ : ι ≃ α × β` with signs `g² = 1`, then, after dividing `U` by its constant
diagonal and multiplying `V` by it (`normalizeFactor`), both factors are
symmetric complex Hadamard matrices with unit diagonal (`tensorFactor_left`,
`tensorFactor_right`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Channel

open Matrix
open scoped BigOperators Matrix ComplexConjugate

variable {ι α β : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β]

/-- The data of a tensor factorization `H = D_g (U ⊗ V) D_g` in coordinates `φ`. -/
structure TensorForm (H : Matrix ι ι ℂ) (α β : Type*) where
  φ : ι ≃ α × β
  g : ι → ℂ
  U : Matrix α α ℂ
  V : Matrix β β ℂ
  g_sq : ∀ y, g y * g y = 1
  formula : ∀ y y', H y y' = g y * g y' * U (φ y).1 (φ y').1 * V (φ y).2 (φ y').2

namespace TensorForm

variable {H : Matrix ι ι ℂ} (T : TensorForm H α β)

/-- Every diagonal sign of the tensor form is `1` or `-1`. -/
theorem g_sign (y : ι) : T.g y = 1 ∨ T.g y = -1 := mul_self_eq_one_iff.mp (T.g_sq y)

/-- Every diagonal sign of the tensor form is real. -/
theorem star_g (y : ι) : star (T.g y) = T.g y := by
  rcases T.g_sign y with h | h <;> rw [h] <;> simp

/-- The entry of `H` at two colours with prescribed coordinates. -/
theorem entry (p p' : α) (x x' : β) :
    H (T.φ.symm (p, x)) (T.φ.symm (p', x')) =
      T.g (T.φ.symm (p, x)) * T.g (T.φ.symm (p', x')) * T.U p p' * T.V x x' := by
  rw [T.formula]; simp

variable (hH : H.IsHadamard) (hsym : ∀ i j, H i j = H j i) (hdiag : ∀ i, H i i = 1)
include hH hsym hdiag

omit hsym in
/-- The left factor at unit diagonal of the right factor reads off `H`. -/
theorem U_eq (hV : ∀ x, T.V x x = 1) (p p' : α) (x : β) :
    T.U p p' = T.g (T.φ.symm (p, x)) * T.g (T.φ.symm (p', x)) *
      H (T.φ.symm (p, x)) (T.φ.symm (p', x)) := by
  rw [T.entry, hV, mul_one]
  have h1 := T.g_sq (T.φ.symm (p, x))
  have h2 := T.g_sq (T.φ.symm (p', x))
  linear_combination (-(T.U p p')) * (T.g (T.φ.symm (p', x)) * T.g (T.φ.symm (p', x))) * h1 -
    T.U p p' * h2

end TensorForm

/-- Swapping the two factors. -/
def TensorForm.swap {H : Matrix ι ι ℂ} (T : TensorForm H α β) : TensorForm H β α where
  φ := T.φ.trans (Equiv.prodComm α β)
  g := T.g
  U := T.V
  V := T.U
  g_sq := T.g_sq
  formula := fun y y' => by
    simp only [Equiv.trans_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, T.formula]
    ring

namespace TensorForm

variable {H : Matrix ι ι ℂ} (T : TensorForm H α β)
variable (hH : H.IsHadamard) (hsym : ∀ i j, H i j = H j i) (hdiag : ∀ i, H i i = 1)
include hH hsym hdiag

/-- **The left factor at unit diagonals is a symmetric complex Hadamard matrix.** -/
theorem left_props [Nonempty α] [Nonempty β] (hU : ∀ p, T.U p p = 1) (hV : ∀ x, T.V x x = 1) :
    T.U.IsHadamard ∧ (∀ p p', T.U p p' = T.U p' p) := by
  obtain ⟨x₀⟩ := ‹Nonempty β›
  have unitH : ∀ i j, H i j * star (H i j) = 1 := fun i j =>
    Unitary.mul_star_self_of_mem (hH.apply_mem i j)
  have gg : ∀ y, star (T.g y) * T.g y = 1 := fun y => by rw [T.star_g, T.g_sq]
  have uent : ∀ p p', T.U p p' * star (T.U p p') = 1 := by
    intro p p'
    rw [T.U_eq hH hdiag hV p p' x₀]
    simp only [star_mul']
    have := unitH (T.φ.symm (p, x₀)) (T.φ.symm (p', x₀))
    rw [T.star_g, T.star_g]
    linear_combination (T.g (T.φ.symm (p, x₀)) * T.g (T.φ.symm (p, x₀)) *
      (T.g (T.φ.symm (p', x₀)) * T.g (T.φ.symm (p', x₀)))) * this +
      (T.g (T.φ.symm (p', x₀)) * T.g (T.φ.symm (p', x₀))) * T.g_sq (T.φ.symm (p, x₀)) +
      T.g_sq (T.φ.symm (p', x₀))
  have symmU : ∀ p p', T.U p p' = T.U p' p := by
    intro p p'
    rw [T.U_eq hH hdiag hV p p' x₀, T.U_eq hH hdiag hV p' p x₀, hsym]
    ring
  -- the right factor has unit entries too (by the swapped reading)
  have vent : ∀ x x', T.V x x' * star (T.V x x') = 1 := by
    intro x x'
    obtain ⟨p₀⟩ := ‹Nonempty α›
    have e := T.entry p₀ p₀ x x'
    rw [hU, mul_one] at e
    rw [show T.V x x' = T.g (T.φ.symm (p₀, x)) * T.g (T.φ.symm (p₀, x')) *
        H (T.φ.symm (p₀, x)) (T.φ.symm (p₀, x')) by
      rw [e]
      have h1 := T.g_sq (T.φ.symm (p₀, x))
      have h2 := T.g_sq (T.φ.symm (p₀, x'))
      linear_combination (-(T.V x x')) * (T.g (T.φ.symm (p₀, x')) * T.g (T.φ.symm (p₀, x'))) * h1 -
        T.V x x' * h2]
    simp only [star_mul']
    have := unitH (T.φ.symm (p₀, x)) (T.φ.symm (p₀, x'))
    rw [T.star_g, T.star_g]
    linear_combination (T.g (T.φ.symm (p₀, x)) * T.g (T.φ.symm (p₀, x)) *
      (T.g (T.φ.symm (p₀, x')) * T.g (T.φ.symm (p₀, x')))) * this +
      (T.g (T.φ.symm (p₀, x')) * T.g (T.φ.symm (p₀, x'))) * T.g_sq (T.φ.symm (p₀, x)) +
      T.g_sq (T.φ.symm (p₀, x'))
  refine ⟨IsHadamard.of_mul_conjTranspose (fun p p' => ?_) ?_ ?_, symmU⟩
  · rw [Unitary.mem_iff]
    exact ⟨by rw [mul_comm]; exact uent p p', uent p p'⟩
  · ext p p'
    set y := T.φ.symm (p, x₀)
    set y' := T.φ.symm (p', x₀)
    have term : ∀ r w, H y (T.φ.symm (r, w)) * star (H y' (T.φ.symm (r, w))) =
        T.g y * T.g y' * (T.U p r * star (T.U p' r)) := by
      intro r w
      rw [T.entry, T.entry]
      simp only [star_mul', T.star_g]
      have h1 := vent x₀ w
      have h2 := T.g_sq (T.φ.symm (r, w))
      linear_combination (T.g y * T.g y' * (T.U p r * star (T.U p' r))) *
        (T.g (T.φ.symm (r, w)) * T.g (T.φ.symm (r, w))) * h1 +
        (T.g y * T.g y' * (T.U p r * star (T.U p' r))) * h2
    have row := congrFun (congrFun hH.mul_conjTranspose y) y'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero] at row
    rw [← T.φ.symm.sum_comp, Fintype.sum_prod_type] at row
    simp only [term, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at row
    have cardι : (Fintype.card ι : ℂ) = (Fintype.card α : ℂ) * Fintype.card β := by
      rw [Fintype.card_congr T.φ, Fintype.card_prod]; push_cast; ring
    have cβ : (Fintype.card β : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have sumU : ∑ r, (Fintype.card β : ℂ) * (T.g y * T.g y' * (T.U p r * star (T.U p' r))) =
        (Fintype.card β : ℂ) * (T.g y * T.g y') * (T.U * T.Uᴴ) p p' := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      ring
    rw [sumU] at row
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases hp : p = p'
    · subst hp
      rw [ite_eq_left rfl, cardι, T.g_sq, mul_one] at row
      rw [ite_eq_left rfl]
      exact mul_left_cancel₀ cβ (by rw [row]; ring)
    · have hy : y ≠ y' := fun h => hp (by simpa [y, y'] using congrArg (fun v => (T.φ v).1) h)
      rw [ite_eq_right hy] at row
      rw [ite_eq_right hp]
      have gne : T.g y * T.g y' ≠ 0 := by
        rcases T.g_sign y with h | h <;> rcases T.g_sign y' with h' | h' <;> rw [h, h'] <;> norm_num
      exact (mul_eq_zero.mp row).resolve_left (mul_ne_zero cβ gne)
  · exact IsRegular.of_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

end TensorForm


end SymPlGH.Hardness.Ordinary.Channel
