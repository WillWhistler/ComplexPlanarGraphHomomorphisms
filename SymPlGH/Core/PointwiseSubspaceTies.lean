module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Quotient
public import Mathlib.Tactic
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
public import Mathlib.Algebra.Group.Action.FunLike
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Int.CharZero
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.ToFun
public import Mathlib.Tactic.TypeStar

/-!
# Ties in a finite pointwise algebra

A finite-dimensional real function space stable under pointwise
multiplication and containing a nowhere-zero vector has the constant
function and the indicators of its evaluation classes. Hence it is the
space of all vectors constant within those classes.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open scoped Classical BigOperators

variable {I K : Type*} [Field K]

/-- Positions are tied exactly when they agree on the whole space. -/
def pointwiseTieSetoid (V : Submodule K (I → K)) : Setoid I where
  r i j := ∀ f ∈ V, f i = f j
  iseqv := ⟨fun _ _ _ => rfl,fun h f hf => (h f hf).symm,
    fun h h' f hf => (h f hf).trans (h' f hf)⟩

private theorem pointwiseProd_mem [Fintype I]
    (V : Submodule K (I → K)) (one : (1 : I → K) ∈ V)
    (mul : ∀ f ∈ V, ∀ g ∈ V, f * g ∈ V)
    (S : Finset I) (f : I → I → K) (mem : ∀ j, f j ∈ V) : (∏ j ∈ S, f j) ∈ V := by
  induction S using Finset.induction_on with
  | empty => simpa using one
  | @insert j S absent ih => rw [Finset.prod_insert absent]; exact mul _ (mem j) _ ih

/-- A nowhere-zero member supplies the unit even when the space was
only stipulated to be closed under multiplication. -/
theorem one_mem_of_pointwiseMul [Fintype I]
    (V : Submodule K (I → K)) (mul : ∀ f ∈ V, ∀ g ∈ V, f * g ∈ V)
    (u : I → K) (hU : u ∈ V) (live : ∀ i, u i ≠ 0) : (1 : I → K) ∈ V := by
  let values := Finset.univ.image u
  let f (x : K) : I → K := x⁻¹ • u
  have member (s : Finset K) : (1 - ∏ x ∈ s, (1 - f x)) ∈ V := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s absent ih =>
      have xMem := V.smul_mem x⁻¹ hU
      have sumMem := V.add_mem ih xMem
      have prodMem := mul _ ih _ xMem
      rw [Finset.prod_insert absent]
      convert V.sub_mem sumMem prodMem using 1
      funext i
      simp only [Pi.sub_apply,Pi.add_apply,Pi.mul_apply,Pi.one_apply]
      ring
  have productZero : (∏ x ∈ values, (1 - f x)) = 0 := by
    funext i
    rw [Finset.prod_apply,Pi.zero_apply]
    apply Finset.prod_eq_zero (i := u i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    simp only [f,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.one_apply,inv_mul_cancel₀ (live i),sub_self]
  simpa only [productZero,sub_zero] using member values

private theorem indicator_mem_of_pointwiseMul [Fintype I]
    (V : Submodule K (I → K)) (one : (1 : I → K) ∈ V)
    (mul : ∀ f ∈ V, ∀ g ∈ V, f * g ∈ V) (i : I) :
    (fun j => if (pointwiseTieSetoid V).r i j then (1 : K) else 0) ∈ V := by
  let S := pointwiseTieSetoid V
  have existsFactor (j : I) :
      ∃ g ∈ V, (∀ k, S.r i k → g k = 1) ∧ (¬ S.r i j → g j = 0) := by
    by_cases tied : S.r i j
    · exact ⟨1,one,fun _ _ => rfl,fun h => (h tied).elim⟩
    · change ¬ (∀ f ∈ V, f i = f j) at tied
      push Not at tied
      obtain ⟨f,hf,different⟩ := tied
      let g := (f i - f j)⁻¹ • (f - f j • (1 : I → K))
      have gMem : g ∈ V := V.smul_mem _ (V.sub_mem hf (V.smul_mem _ one))
      have atRoot : g i = 1 := by
        simp only [g,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.one_apply,mul_one]
        exact inv_mul_cancel₀ (sub_ne_zero.mpr different)
      refine ⟨g,gMem,fun k ties => (ties g gMem).symm.trans atRoot,fun _ => ?_⟩
      simp [g,smul_eq_mul]
  choose factor mem root outside using existsFactor
  have product := pointwiseProd_mem V one mul Finset.univ factor mem
  convert product using 1
  funext j
  rw [Finset.prod_apply]
  by_cases tied : S.r i j
  · rw [ite_eq_left tied]
    exact (Finset.prod_eq_one (fun k _ => root k j tied)).symm
  · rw [ite_eq_right tied]
    exact (Finset.prod_eq_zero (f := fun k => factor k j) (Finset.mem_univ j) (outside j tied)).symm

/-- The whole space consists of the vectors constant on its evaluation
classes. In particular, all the class indicators are available. -/
theorem mem_iff_constantOnTies_of_pointwiseMul [Fintype I]
    (V : Submodule K (I → K)) (mul : ∀ f ∈ V, ∀ g ∈ V, f * g ∈ V)
    (u : I → K) (hU : u ∈ V) (live : ∀ i, u i ≠ 0) (f : I → K) :
    f ∈ V ↔ ∀ i j, (pointwiseTieSetoid V).r i j → f i = f j := by
  let S := pointwiseTieSetoid V
  refine ⟨fun hf i j h => h f hf,fun agrees => ?_⟩
  let _ : Fintype (Quotient S) := Fintype.ofFinite _
  have reps (q : Quotient S) : ∃ x : I, Quotient.mk S x = q :=
    Quotient.inductionOn q (fun x => ⟨x,rfl⟩)
  choose rep read using reps
  let basis (q : Quotient S) (j : I) := if S.r (rep q) j then (1 : K) else 0
  have available (q : Quotient S) : basis q ∈ V :=
    indicator_mem_of_pointwiseMul V (one_mem_of_pointwiseMul V mul u hU live) mul (rep q)
  have exactSum : f = ∑ q : Quotient S, f (rep q) • basis q := by
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,basis]
    have tied (q : Quotient S) : S.r (rep q) i ↔ q = Quotient.mk S i := by
      exact ⟨fun h => (read q).symm.trans (Quotient.sound h),
        fun h => Quotient.exact ((read q).trans h)⟩
    simp only [tied,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    exact (agrees _ _ ((tied _).mpr rfl)).symm
  rw [exactSum]
  exact V.sum_mem fun q _ => V.smul_mem _ (available q)

end SymPlGH
