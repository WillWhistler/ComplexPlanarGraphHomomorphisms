module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Analysis.Complex.Basic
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
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Polynomial.Monomial
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.WithTopology

/-!
# Grade projections of coordinates (Lemmas 15.16 and 15.17)

Lemmas 15.16 and 15.17 (`J_(ij)` is the sum over the grades `g` of `L_(ig) ⊗ L_(j,-g)`), Lemma 15.17 (a point acts as
`n⁻¹ Σ_g T_g`).

A family of **grade projections** of a coordinate space is a family of hermitian orthogonal idempotents summing to the
identity (`GradeProjections`). They are stable under:

* the Kronecker product of two families, graded by the pairs of grades (`GradeProjections.kron`);
* the grading of one leg of a product (`GradeProjections.leftLeg`, `GradeProjections.rightLeg`);
* reindexing along an equivalence of coordinates (`GradeProjections.reindex`);
* transport along an isometry `U` (`Uᴴ U = 1`) into a larger space, the complement `1 - U Uᴴ` of the range put into
  one grade `g₀` (`GradeProjections.transport`);
* a family at every pin, read on the pins and the coordinates (`GradeProjections.pinned`).

With an additive group of grades, the **total-zero projection** `T = Σ_g Π_g ⊗ Π_(-g)` is a hermitian idempotent,
and on its range the grade of the first leg is the negated grade of the second (`gradeLeft_mul_totalZero`,
`totalZero_mul_gradeRight`); the grades of the first leg commute with `T` (`gradeLeft_totalZero_comm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker

/-- **Grade projections of a coordinate space**: hermitian orthogonal idempotents `Π_g` with `Σ_g Π_g = 1`. -/
structure GradeProjections (X Gr : Type) [Fintype X] [DecidableEq X] [Fintype Gr] [DecidableEq Gr] where
  /-- The projection onto the coordinates of grade `g`. -/
  proj : Gr → Matrix X X ℂ
  herm : ∀ g, (proj g).IsHermitian
  mul : ∀ g h, proj g * proj h = if g = h then proj g else 0
  sum : ∑ g, proj g = 1

namespace GradeProjections

variable {X Y A Gr Hr : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype A] [DecidableEq A]
  [Fintype Gr] [DecidableEq Gr] [Fintype Hr] [DecidableEq Hr]

/-- Each grade projection is idempotent. -/
theorem idem (π : GradeProjections X Gr) (g : Gr) : π.proj g * π.proj g = π.proj g := by
  rw [π.mul, ite_eq_left rfl]

/-- Distinct grade projections are orthogonal. -/
theorem orth (π : GradeProjections X Gr) {g h : Gr} (hgh : g ≠ h) : π.proj g * π.proj h = 0 := by
  rw [π.mul, ite_eq_right hgh]

/-- Each grade projection is self-adjoint. -/
theorem conjTranspose_proj (π : GradeProjections X Gr) (g : Gr) : (π.proj g)ᴴ = π.proj g :=
  π.herm g

/-- The grade projections sum to the identity, entry by entry. -/
theorem sum_apply_eq_one_apply (π : GradeProjections X Gr) (x x' : X) :
    ∑ g, π.proj g x x' = (1 : Matrix X X ℂ) x x' := by
  rw [← Matrix.sum_apply, π.sum]

/-! ### Kronecker products and legs -/

/-- **The Kronecker product of two families of grade projections**, graded by the pairs of grades. -/
def kron (π : GradeProjections X Gr) (ρ : GradeProjections Y Hr) : GradeProjections (X × Y) (Gr × Hr) where
  proj gh := π.proj gh.1 ⊗ₖ ρ.proj gh.2
  herm gh := by
    change (π.proj gh.1 ⊗ₖ ρ.proj gh.2)ᴴ = _
    rw [conjTranspose_kronecker, π.herm gh.1, ρ.herm gh.2]
  mul gh gh' := by
    rw [← mul_kronecker_mul, π.mul, ρ.mul]
    by_cases h1 : gh.1 = gh'.1
    · by_cases h2 : gh.2 = gh'.2
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (Prod.ext h1 h2)]
      · rw [ite_eq_right h2, kronecker_zero, ite_eq_right fun e => h2 (congrArg Prod.snd e)]
    · rw [ite_eq_right h1, zero_kronecker, ite_eq_right fun e => h1 (congrArg Prod.fst e)]
  sum := by
    ext ⟨x, y⟩ ⟨x', y'⟩
    rw [Matrix.sum_apply, Fintype.sum_prod_type]
    simp only [kroneckerMap_apply]
    rw [← one_kronecker_one, kroneckerMap_apply, ← π.sum_apply_eq_one_apply, ← ρ.sum_apply_eq_one_apply,
      Finset.sum_mul_sum]

/-- The grade projections of a Kronecker product are the Kronecker products of the grade projections. -/
theorem kron_proj (π : GradeProjections X Gr) (ρ : GradeProjections Y Hr) (g : Gr) (h : Hr) :
    (π.kron ρ).proj (g, h) = π.proj g ⊗ₖ ρ.proj h := rfl

/-- **The grades of the first leg of a product.** -/
def leftLeg (π : GradeProjections X Gr) (Y : Type) [Fintype Y] [DecidableEq Y] :
    GradeProjections (X × Y) Gr where
  proj g := π.proj g ⊗ₖ (1 : Matrix Y Y ℂ)
  herm g := by
    change (π.proj g ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ = _
    rw [conjTranspose_kronecker, π.herm g, conjTranspose_one]
  mul g h := by
    rw [← mul_kronecker_mul, Matrix.one_mul, π.mul]
    split_ifs
    · rfl
    · rw [zero_kronecker]
  sum := by
    ext ⟨x, y⟩ ⟨x', y'⟩
    rw [Matrix.sum_apply]
    simp only [kroneckerMap_apply]
    rw [← Finset.sum_mul, π.sum_apply_eq_one_apply, ← one_kronecker_one, kroneckerMap_apply]

/-- **The grades of the second leg of a product**; at the pins `A`, the grade projections `1 ⊗ Π_g` at every
pin. -/
def rightLeg (π : GradeProjections X Gr) (A : Type) [Fintype A] [DecidableEq A] :
    GradeProjections (A × X) Gr where
  proj g := (1 : Matrix A A ℂ) ⊗ₖ π.proj g
  herm g := by
    change ((1 : Matrix A A ℂ) ⊗ₖ π.proj g)ᴴ = _
    rw [conjTranspose_kronecker, π.herm g, conjTranspose_one]
  mul g h := by
    rw [← mul_kronecker_mul, Matrix.one_mul, π.mul]
    split_ifs
    · rfl
    · rw [kronecker_zero]
  sum := by
    ext ⟨a, x⟩ ⟨a', x'⟩
    rw [Matrix.sum_apply]
    simp only [kroneckerMap_apply]
    rw [← Finset.mul_sum, π.sum_apply_eq_one_apply, ← one_kronecker_one, kroneckerMap_apply]

/-! ### Reindexing, transport and pins -/

/-- **Grade projections reindexed along an equivalence of the coordinates.** -/
def reindex {X' : Type} [Fintype X'] [DecidableEq X'] (π : GradeProjections X Gr) (e : X ≃ X') :
    GradeProjections X' Gr where
  proj g := (π.proj g).submatrix e.symm e.symm
  herm g := by
    change ((π.proj g).submatrix e.symm e.symm)ᴴ = _
    rw [conjTranspose_submatrix, π.herm g]
  mul g h := by
    rw [submatrix_mul_equiv _ _ _ e.symm _, π.mul]
    split_ifs
    · rfl
    · rw [submatrix_zero]; rfl
  sum := by
    rw [← submatrix_one_equiv e.symm, ← π.sum]
    ext x x'
    simp only [Matrix.sum_apply, submatrix_apply]

section Transport

variable {Z : Type} [Fintype Z] [DecidableEq Z]

omit [DecidableEq Z] in
/-- The range projection of an isometry is idempotent. -/
theorem range_idem {U : Matrix Z X ℂ} (hU : Uᴴ * U = 1) : U * Uᴴ * (U * Uᴴ) = U * Uᴴ := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul]

/-- **Grade projections carried along an isometry** `U` (`Uᴴ U = 1`): `U Π_g Uᴴ`, with the complement `1 - U Uᴴ` of
the range of `U` in the grade `g₀`. -/
def transport (π : GradeProjections X Gr) (U : Matrix Z X ℂ) (hU : Uᴴ * U = 1) (g₀ : Gr) :
    GradeProjections Z Gr where
  proj g := U * π.proj g * Uᴴ + if g = g₀ then 1 - U * Uᴴ else 0
  herm g := by
    change (U * π.proj g * Uᴴ + if g = g₀ then 1 - U * Uᴴ else 0)ᴴ = _
    rw [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, π.herm g,
      Matrix.mul_assoc]
    split_ifs
    · rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose]
    · rw [conjTranspose_zero]
  mul g h := by
    have hAA : U * π.proj g * Uᴴ * (U * π.proj h * Uᴴ) = U * (π.proj g * π.proj h) * Uᴴ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
    have hAF : ∀ k, U * π.proj k * Uᴴ * (1 - U * Uᴴ) = 0 := fun k => by
      rw [Matrix.mul_sub, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul, sub_self]
    have hFA : ∀ k, (1 - U * Uᴴ) * (U * π.proj k * Uᴴ) = 0 := fun k => by
      rw [Matrix.sub_mul, Matrix.one_mul]
      simp only [← Matrix.mul_assoc]
      rw [Matrix.mul_assoc U Uᴴ U, hU, Matrix.mul_one, sub_self]
    have hFF : (1 - U * Uᴴ) * (1 - U * Uᴴ) = 1 - U * Uᴴ := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, range_idem hU, sub_self, sub_zero]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hAA, π.mul]
    by_cases hgh : g = h
    · subst hgh
      rw [ite_eq_left rfl, ite_eq_left rfl]
      split_ifs
      · rw [hAF, hFA, hFF, add_zero, zero_add]
      · rw [Matrix.mul_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, add_zero, add_zero]
    · rw [ite_eq_right hgh, ite_eq_right hgh, Matrix.mul_zero, Matrix.zero_mul, zero_add]
      by_cases hg : g = g₀
      · have hh : h ≠ g₀ := fun e => hgh (hg.trans e.symm)
        rw [ite_eq_left hg, ite_eq_right hh, Matrix.mul_zero, Matrix.mul_zero, add_zero, hFA, zero_add]
      · rw [ite_eq_right hg, Matrix.zero_mul, Matrix.zero_mul, add_zero]
        split_ifs
        · rw [hAF, add_zero]
        · rw [Matrix.mul_zero, add_zero]
  sum := by
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ g₀, ite_eq_left (Finset.mem_univ _)]
    have e : ∑ g, U * π.proj g * Uᴴ = U * Uᴴ := by
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, π.sum, Matrix.mul_one]
    rw [e, add_sub_cancel]

end Transport

/-- **Grade projections at every pin**: a family `Π^τ` of grade projections of the coordinates at each pin `τ`,
read on the pins and the coordinates, block-diagonal in the pins. -/
def pinned (π : A → GradeProjections X Gr) : GradeProjections (A × X) Gr where
  proj g := Matrix.of fun ax ax' => if ax.1 = ax'.1 then (π ax.1).proj g ax.2 ax'.2 else 0
  herm g := by
    ext ⟨a, x⟩ ⟨a', x'⟩
    simp only [conjTranspose_apply, Matrix.of_apply]
    by_cases h : a = a'
    · subst h
      rw [ite_eq_left rfl, ite_eq_left rfl]
      have e := congrFun (congrFun ((π a).herm g) x) x'
      rw [conjTranspose_apply] at e
      exact e
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, star_zero]
  mul g h := by
    ext ⟨a, x⟩ ⟨a', x'⟩
    simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, ite_mul, zero_mul]
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [Ne.symm hb]) (fun h => absurd (Finset.mem_univ _) h)]
    simp only [ite_true]
    by_cases ha : a = a'
    · subst ha
      simp only [ite_true]
      have e := congrFun (congrFun ((π a).mul g h) x) x'
      rw [Matrix.mul_apply] at e
      rw [e]
      split_ifs <;> simp
    · simp only [ite_eq_right ha]
      split_ifs <;> simp [ha]
  sum := by
    ext ⟨a, x⟩ ⟨a', x'⟩
    rw [Matrix.sum_apply]
    simp only [Matrix.of_apply]
    by_cases ha : a = a'
    · subst ha
      simp only [ite_true]
      rw [(π a).sum_apply_eq_one_apply, ← one_kronecker_one, kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
    · simp only [ite_eq_right ha]
      rw [Finset.sum_const_zero, ← one_kronecker_one, kroneckerMap_apply, Matrix.one_apply_ne ha, zero_mul]

/-! ### The total-zero projection -/

section TotalZero

variable {G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G]

/-- **The total-zero projection** of a pair of graded letters, `T = Σ_g Π_g ⊗ Π_(-g)` (Lemma 15.16). -/
def totalZero (π : GradeProjections X G) : Matrix (X × X) (X × X) ℂ :=
  ∑ g, π.proj g ⊗ₖ π.proj (-g)

/-- **The total-zero projection is idempotent.** -/
theorem totalZero_idem (π : GradeProjections X G) : π.totalZero * π.totalZero = π.totalZero := by
  have hT : π.totalZero = ∑ g, π.proj g ⊗ₖ π.proj (-g) := rfl
  have e : ∀ g, (π.proj g ⊗ₖ π.proj (-g)) * π.totalZero = π.proj g ⊗ₖ π.proj (-g) := fun g => by
    unfold totalZero
    rw [Finset.mul_sum]
    simp only [← mul_kronecker_mul, π.mul, neg_inj]
    rw [Finset.sum_eq_single g (fun h _ hh => by rw [ite_eq_right (Ne.symm hh), zero_kronecker])
      (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl, ite_eq_left rfl]
  nth_rewrite 1 [hT]
  rw [Finset.sum_mul]
  simp only [e]
  exact hT.symm

end TotalZero

end GradeProjections

end SymPlGH.Evaluation.Odd.Record
