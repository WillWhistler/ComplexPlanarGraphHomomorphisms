module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Span.Defs
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Basic.UnivLE
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.CharZero
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.ToFun
public import Mathlib.Tactic.TypeStar

/-!
# The pairing chart of a projected basis is injective on the corner

Lemma 15.24 (for a consecutive sublist `I` three spaces are used where applicable.
On a physical word `D_I T_I` is used; for a compressed basis matrix `B` an operator stored by matrix elements
`F=B^*TB` has action matrix `G^{-1}F`), Lemma 15.24 (for each interval of a tree
of intervals a basis of `D_I T_I` made of projected ambient basis vectors is kept).

An operator `A` of the corner of a projection `P` (`P A P = A`) is stored by its matrix elements
`c_i A b_j` against a family of row vectors `c_i` spanning the rows of `P` and a family of column vectors
`b_j` spanning the columns of `P` (a basis of the range and its adjoints). `pairing_injective`: the matrix
elements determine `A`. Indeed `A_{xy} = (e_x^T P) A (P e_y)`, and the bilinear form `r A s` vanishes on the
two spanning families, hence on their spans. `pairingChart` is the linear chart of all the matrix elements.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Phase

open Matrix
open scoped BigOperators

variable {K : Type} [Field K] {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- **The matrix elements against spanning families determine a corner operator** (Section 15). -/
theorem pairing_injective {ι₁ ι₂ : Type} (P A : Matrix V V K) (c : ι₁ → V → K) (b : ι₂ → V → K)
    (hc : ∀ x, P x ∈ Submodule.span K (Set.range c))
    (hb : ∀ y, (fun v => P v y) ∈ Submodule.span K (Set.range b)) (hA : P * A * P = A)
    (h0 : ∀ i j, c i ⬝ᵥ A *ᵥ b j = 0) : A = 0 := by
  -- the form vanishes on the span of the rows against each `b j`
  have h1 : ∀ r ∈ Submodule.span K (Set.range c), ∀ j, r ⬝ᵥ A *ᵥ b j = 0 := by
    intro r hr j
    let f : (V → K) →ₗ[K] K :=
      { toFun := fun r => r ⬝ᵥ A *ᵥ b j
        map_add' := fun r r' => add_dotProduct r r' _
        map_smul' := fun a r => smul_dotProduct a r _ }
    have : Submodule.span K (Set.range c) ≤ LinearMap.ker f := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact h0 i j
    exact this hr
  have h2 : ∀ r ∈ Submodule.span K (Set.range c), ∀ s ∈ Submodule.span K (Set.range b),
      r ⬝ᵥ A *ᵥ s = 0 := by
    intro r hr s hs
    let f : (V → K) →ₗ[K] K :=
      { toFun := fun s => r ⬝ᵥ A *ᵥ s
        map_add' := fun s s' => by rw [mulVec_add, dotProduct_add]
        map_smul' := fun a s => by rw [mulVec_smul, dotProduct_smul]; rfl }
    have : Submodule.span K (Set.range b) ≤ LinearMap.ker f := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact h1 r hr j
    exact this hs
  ext x y
  rw [← hA, Matrix.zero_apply]
  have := h2 (P x) (hc x) (fun v => P v y) (hb y)
  rw [← this]
  simp only [Matrix.mul_apply, dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

/-- **The pairing chart**: the matrix elements `c_i A b_j` of an operator, as a linear map. -/
def pairingChart {n₁ n₂ : ℕ} (c : Fin n₁ → V → K) (b : Fin n₂ → V → K) :
    Matrix V V K →ₗ[K] (Fin (n₁ * n₂) → K) where
  toFun A k := c (finProdFinEquiv.symm k).1 ⬝ᵥ A *ᵥ b (finProdFinEquiv.symm k).2
  map_add' A B := funext fun k => by simp [add_mulVec, dotProduct_add]
  map_smul' a A := funext fun k => by simp [smul_mulVec, dotProduct_smul]

omit [DecidableEq V] in
/-- If the pairing chart vanishes, every pairing `c i · A b j` vanishes. -/
theorem pairingChart_eq_zero {n₁ n₂ : ℕ} {c : Fin n₁ → V → K} {b : Fin n₂ → V → K} {A : Matrix V V K}
    (h : pairingChart c b A = 0) (i : Fin n₁) (j : Fin n₂) : c i ⬝ᵥ A *ᵥ b j = 0 := by
  have := congrFun h (finProdFinEquiv (i, j))
  simp only [pairingChart, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply, Pi.zero_apply] at this
  exact this

/-- RULE 31 at the smallest corner: the identity projection with the standard rows and columns. -/
example (A : Matrix V V K) (h : ∀ x y, (Pi.single x 1 : V → K) ⬝ᵥ A *ᵥ Pi.single y 1 = 0) : A = 0 :=
  pairing_injective (1 : Matrix V V K) A (fun x => Pi.single x 1) (fun y => Pi.single y 1)
    (fun x => Submodule.subset_span ⟨x, by funext v; simp [Matrix.one_apply, Pi.single_apply, eq_comm]⟩)
    (fun y => Submodule.subset_span ⟨y, by funext v; simp [Matrix.one_apply, Pi.single_apply]⟩)
    (by simp) h

end SymPlGH.Evaluation.Odd.Phase
