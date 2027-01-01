module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Finset.Max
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
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Pow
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
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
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
# The eigenvectors at the positive component row sum

A nonnegative kernel has strictly positive entries within each
component and a common row sum. Its eigenspace at that row
sum consists of the functions constant on the components.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Core

open scoped Classical Matrix

variable {X I : Type} [Fintype X]

/-- A real eigenvector at the row sum is constant on components. -/
theorem realRowSumEigenvector_iff_componentConstant
    (A : Matrix X X ℝ) (component : X → I) (radius : ℝ)
    (nonnegative : ∀ x y, 0 ≤ A x y)
    (support : ∀ x y, 0 < A x y ↔ component x = component y)
    (rowSum : ∀ x, ∑ y, A x y = radius)
    (u : X → ℝ) :
    A.mulVec u = radius • u ↔ ∀ x y, component x = component y → u x = u y := by
  have off (x y : X) (different : component x ≠ component y) : A x y = 0 :=
    le_antisymm (le_of_not_gt (fun h => different ((support x y).mp h))) (nonnegative x y)
  constructor
  · intro eigen x y same
    let C := Finset.univ.filter (fun i => component x = component i)
    have live : x ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
    obtain ⟨p,member,maximal⟩ := Finset.exists_max_image C u ⟨x,live⟩
    have pClass := (Finset.mem_filter.mp member).2
    let gap (j : X) := A p j * (u p - u j)
    have total : ∑ j, gap j = 0 := by
      have atMax := congrFun eigen p
      change (∑ j, A p j * u j) = radius * u p at atMax
      simp only [gap,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,rowSum,atMax,sub_self]
    have positive (j : X) : 0 ≤ gap j := by
      by_cases sameClass : component p = component j
      · exact mul_nonneg (nonnegative p j)
          (sub_nonneg.mpr (maximal j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,pClass.trans sameClass⟩)))
      · simp [gap,off p j sameClass]
    have sameMax (j : X) (mem : j ∈ C) : u j = u p := by
      apply le_antisymm (maximal j mem)
      by_contra! strict
      have inClass := pClass.symm.trans (Finset.mem_filter.mp mem).2
      have term : 0 < gap j := mul_pos ((support p j).mpr inClass) (sub_pos.mpr strict)
      have sumPositive := Finset.sum_pos' (fun i _ => positive i) ⟨j,Finset.mem_univ _,term⟩
      rw [total] at sumPositive
      exact (lt_irrefl _ sumPositive)
    exact (sameMax x live).trans
      (sameMax y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,same⟩)).symm
  · intro regular
    funext x
    change (∑ y, A x y * u y) = radius * u x
    calc
      _ = ∑ y, A x y * u x := by
        apply Finset.sum_congr rfl
        intro y _
        by_cases h : component x = component y
        · rw [regular x y h]
        · simp [off x y h]
      _ = _ := by rw [← Finset.sum_mul,rowSum]

/-- A complex eigenvector at the row sum is constant on components. -/
theorem complexRowSumEigenvector_iff_componentConstant
    (A : Matrix X X ℝ) (component : X → I) (radius : ℝ)
    (nonnegative : ∀ x y, 0 ≤ A x y)
    (support : ∀ x y, 0 < A x y ↔ component x = component y)
    (rowSum : ∀ x, ∑ y, A x y = radius)
    (u : X → ℂ) :
    (A.map Complex.ofRealHom).mulVec u = (radius : ℂ) • u ↔
      ∀ x y, component x = component y → u x = u y := by
  constructor
  · intro eigen
    have real : A.mulVec (fun x => (u x).re) = radius • fun x => (u x).re := by
      funext x
      have read := congrArg Complex.re (congrFun eigen x)
      change (∑ i, (A x i : ℂ) * u i).re = ((radius : ℂ) * u x).re at read
      change (∑ i, A x i * (u i).re) = radius * (u x).re
      simpa only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
        using read
    have imag : A.mulVec (fun x => (u x).im) = radius • fun x => (u x).im := by
      funext x
      have read := congrArg Complex.im (congrFun eigen x)
      change (∑ i, (A x i : ℂ) * u i).im = ((radius : ℂ) * u x).im at read
      change (∑ i, A x i * (u i).im) = radius * (u x).im
      simpa only [Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
        using read
    exact fun x y h => Complex.ext
      ((realRowSumEigenvector_iff_componentConstant A component radius nonnegative support rowSum _).mp real x y h)
      ((realRowSumEigenvector_iff_componentConstant A component radius nonnegative support rowSum _).mp imag x y h)
  · intro regular
    funext x
    change (∑ y, (A x y : ℂ) * u y) = (radius : ℂ) * u x
    calc
      _ = ∑ y, (A x y : ℂ) * u x := by
        apply Finset.sum_congr rfl
        intro y _
        by_cases same : component x = component y
        · rw [regular x y same]
        · have off : A x y = 0 :=
            le_antisymm (le_of_not_gt (fun h => same ((support x y).mp h))) (nonnegative x y)
          rw [off,Complex.ofReal_zero,zero_mul,zero_mul]
      _ = _ := by rw [← Finset.sum_mul, ← Complex.ofReal_sum, rowSum]

/-- A nonnegative matrix with a common row sum bounds the norm
of every eigenvalue of its complexification. -/
theorem norm_eigenvalue_le_nonnegative_rowSum
    (A : Matrix X X ℝ) (radius : ℝ)
    (nonnegative : ∀ x y, 0 ≤ A x y) (rowSum : ∀ x, ∑ y, A x y = radius)
    (value : ℂ) (u : X → ℂ) (live : u ≠ 0)
    (eigen : (A.map Complex.ofRealHom).mulVec u = value • u) : ‖value‖ ≤ radius := by
  have nonzero : ∃ x, u x ≠ 0 := by
    by_contra! absent
    exact live (funext absent)
  obtain ⟨x,xLive⟩ := nonzero
  obtain ⟨p,_,maximal⟩ := Finset.exists_max_image (Finset.univ : Finset X)
    (fun j => ‖u j‖) ⟨x, Finset.mem_univ x⟩
  have atP := congrFun eigen p
  change (∑ j, (A p j : ℂ) * u j) = value * u p at atP
  have pLive : 0 < ‖u p‖ := (norm_pos_iff.mpr xLive).trans_le (maximal x (Finset.mem_univ _))
  apply (mul_le_mul_iff_of_pos_right pLive).mp
  calc
    ‖value‖ * ‖u p‖ = ‖∑ j, (A p j : ℂ) * u j‖ := by rw [atP,norm_mul]
    _ ≤ ∑ j, ‖(A p j : ℂ) * u j‖ := norm_sum_le _ _
    _ ≤ ∑ j, A p j * ‖u p‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul,Complex.norm_of_nonneg (nonnegative p j)]
      exact mul_le_mul_of_nonneg_left (maximal j (Finset.mem_univ _)) (nonnegative p j)
    _ = radius * ‖u p‖ := by rw [← Finset.sum_mul,rowSum]

end SymPlGH.Core
