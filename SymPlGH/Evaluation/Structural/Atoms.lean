module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Basic.Complex.Basic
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
# The atoms of the code and the double crossing

See Theorem 17.5 and Lemmas 17.6 and 17.16 (with `M = R²`).

`CodeAtoms ι` is the split model of the code `D = ⊕_a ℂ P_a` of item 1: orthogonal projections
`P_a` on the strand coordinates `ι`, summing to `1`, each of rank `d`, with `P_0 η = η`.

`coefficient_mul_atom`: an element of `D` multiplies each atom by a scalar.
`mul_kron_atoms_of_coefficients`: an operator on two strands whose coefficients on each rail lie
in `D` is a scalar on every `P_a ⊗ P_b`. Applied to `M = R²`, whose rail coefficients lie in `D`
as a unitary with two anchors, this is the monodromy statement of Lemma 17.16: the
double crossing lies in `D ⊗ D` itself, so it is the scalar `z(a, b)` on `V_a V_b`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Structural

open Matrix
open scoped Kronecker

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The atoms of the code** (Theorem 17.5): `D = ⊕_a ℂ P_a` with
orthogonal projections of one rank `d`, summing to the identity, the vacuum atom fixing `η`. -/
structure CodeAtoms (ι : Type) [Fintype ι] [DecidableEq ι] where
  A : Type
  [fintypeA : Fintype A]
  [decEqA : DecidableEq A]
  vac : A
  P : A → Matrix ι ι ℂ
  idem : ∀ a, P a * P a = P a
  herm : ∀ a, (P a)ᴴ = P a
  orth : ∀ {a b}, a ≠ b → P a * P b = 0
  total : ∑ a, P a = 1
  d : ℕ
  d_pos : 0 < d
  rank : ∀ a, (P a).trace = d
  dim : Fintype.card A * d = Fintype.card ι
  unit : P vac *ᵥ (fun _ => 1) = fun _ => 1

attribute [instance] CodeAtoms.fintypeA CodeAtoms.decEqA

namespace CodeAtoms

variable (C : CodeAtoms ι)

/-- The code `D`, the span of the atoms. -/
def code : Submodule ℂ (Matrix ι ι ℂ) := Submodule.span ℂ (Set.range C.P)

/-- Each atom lies in the code. -/
theorem atom_mem (a : C.A) : C.P a ∈ C.code := Submodule.subset_span ⟨a, rfl⟩

/-- The atoms are orthogonal idempotents. -/
theorem atom_mul (a b : C.A) : C.P a * C.P b = if a = b then C.P a else 0 := by
  split_ifs with h
  · subst h; exact C.idem a
  · exact C.orth h

/-- The coefficient of an element of the code at an atom. -/
def coef (X : Matrix ι ι ℂ) (a : C.A) : ℂ := (X * C.P a).trace / C.d

/-- The dimension `d` is nonzero. -/
theorem d_ne_zero : (C.d : ℂ) ≠ 0 := by exact_mod_cast C.d_pos.ne'

/-- Each element of the code acts on each atom by a scalar. -/
theorem exists_mul_atom {X : Matrix ι ι ℂ} (hX : X ∈ C.code) (a : C.A) :
    ∃ c : ℂ, X * C.P a = c • C.P a ∧ C.P a * X = c • C.P a := by
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    by_cases h : b = a
    · subst h; exact ⟨1, by rw [C.idem, one_smul], by rw [C.idem, one_smul]⟩
    · exact ⟨0, by rw [C.orth h, zero_smul], by rw [C.orth (Ne.symm h), zero_smul]⟩
  | zero => exact ⟨0, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, h1, h2⟩ := hx
    obtain ⟨c', h1', h2'⟩ := hy
    exact ⟨c + c', by rw [Matrix.add_mul, h1, h1', add_smul],
      by rw [Matrix.mul_add, h2, h2', add_smul]⟩
  | smul r x _ hx =>
    obtain ⟨c, h1, h2⟩ := hx
    exact ⟨r * c, by rw [Matrix.smul_mul, h1, smul_smul],
      by rw [Matrix.mul_smul, h2, smul_smul]⟩

/-- An element of the code multiplies each atom by its coefficient. -/
theorem coefficient_mul_atom {X : Matrix ι ι ℂ} (hX : X ∈ C.code) (a : C.A) :
    X * C.P a = C.coef X a • C.P a ∧ C.P a * X = C.coef X a • C.P a := by
  obtain ⟨c, h1, h2⟩ := C.exists_mul_atom hX a
  have hc : C.coef X a = c := by
    unfold coef
    rw [h1, Matrix.trace_smul, C.rank, smul_eq_mul, mul_div_assoc, div_self C.d_ne_zero, mul_one]
  rw [hc]; exact ⟨h1, h2⟩

/-- The coefficient matrix on the first rail at the second-rail indices `u, v`. -/
def railOne (M : Matrix (ι × ι) (ι × ι) ℂ) (u v : ι) : Matrix ι ι ℂ := fun x y => M (x, u) (y, v)

/-- The coefficient matrix on the second rail at the first-rail indices `x, y`. -/
def railTwo (M : Matrix (ι × ι) (ι × ι) ℂ) (x y : ι) : Matrix ι ι ℂ := fun u v => M (x, u) (y, v)

/-- The atom coefficients of a rail matrix. -/
theorem coef_railOne (M : Matrix (ι × ι) (ι × ι) ℂ) (a : C.A) :
    (fun u v => C.coef (railOne M u v) a) =
      ∑ x, ∑ y, ((C.P a y x / C.d) • railTwo M x y) := by
  ext u v
  simp only [coef, railOne, railTwo, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

/-- **The double crossing is graded** (Lemma 17.16): an operator on two strands
whose coefficients on both rails lie in the code is a scalar on every `P_a ⊗ P_b`. -/
theorem mul_kron_atoms_of_coefficients (M : Matrix (ι × ι) (ι × ι) ℂ)
    (one : ∀ u v, railOne M u v ∈ C.code) (two : ∀ x y, railTwo M x y ∈ C.code) (a b : C.A) :
    M * (C.P a ⊗ₖ C.P b) =
      C.coef (fun u v => C.coef (railOne M u v) a) b • (C.P a ⊗ₖ C.P b) := by
  set N : Matrix ι ι ℂ := fun u v => C.coef (railOne M u v) a with hN
  have Nmem : N ∈ C.code := by
    rw [hN, coef_railOne]
    exact Submodule.sum_mem _ fun x _ => Submodule.sum_mem _ fun y _ =>
      Submodule.smul_mem _ _ (two x y)
  have hNb := (C.coefficient_mul_atom Nmem b).1
  have hrail : ∀ u u', railOne M u u' * C.P a = C.coef (railOne M u u') a • C.P a :=
    fun u u' => (C.coefficient_mul_atom (one u u') a).1
  ext ⟨x, u⟩ ⟨y, v⟩
  have key : (M * (C.P a ⊗ₖ C.P b)) (x, u) (y, v) = C.P a x y * (N * C.P b) u v := by
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u' _ => ?_
    have h := congrFun (congrFun (hrail u u') x) y
    simp only [Matrix.mul_apply, railOne, Matrix.smul_apply, smul_eq_mul] at h
    calc ∑ x', M (x, u) (x', u') * (C.P a x' y * C.P b u' v)
        = (∑ x', M (x, u) (x', u') * C.P a x' y) * C.P b u' v := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [h, hN]; ring
  rw [key, hNb]
  simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
  ring

end CodeAtoms

end SymPlGH.Evaluation.Structural
