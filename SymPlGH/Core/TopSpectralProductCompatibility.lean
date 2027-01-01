module

public import PlanarHom.ProductCompatibility
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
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
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.WithTopology

/-!
# Select the top mode in exact product interpolation

A word of modes in the closed unit interval has product one
exactly when every factor is one. A common nonzero normalization
per occurrence cancels on words of equal length.
-/

@[expose] public section

namespace SymPlGH

open scoped Classical

private theorem listProduct_eq_one_iff {I : Type*} (rho : I → ℝ)
    (nonnegative : ∀ i, 0 ≤ rho i) (bounded : ∀ i, rho i ≤ 1) (xs : List I) :
    (xs.map rho).prod = 1 ↔ ∀ i ∈ xs, rho i = 1 := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [List.map_cons,List.prod_cons,List.mem_cons,forall_eq_or_imp,← ih]
    have tailNonnegative : 0 ≤ (xs.map rho).prod :=
      List.prod_nonneg (fun y hy => by obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy; exact nonnegative j)
    have tailBound : (xs.map rho).prod ≤ 1 := by
      simpa only [List.map_const',List.prod_replicate,one_pow] using
        List.prod_map_le_prod_map₀ (s := xs) rho (fun _ => (1 : ℝ))
        (fun j _ => nonnegative j) (fun j _ => bounded j)
    constructor
    · intro top
      have head := mul_le_of_le_one_right (nonnegative i) tailBound
      have tail := mul_le_of_le_one_left tailNonnegative (bounded i)
      rw [top] at head tail
      exact ⟨(bounded i).antisymm head,tailBound.antisymm tail⟩
    · rintro ⟨one,ones⟩
      rw [one,ones,mul_one]

/-- For exact modes in a common positive unit interval, one can keep
only the stationary mode by the ordinary product interpolation
machine. The input queries may use unnormalized powers. -/
theorem scaledModes_keepOne_compatible {I K : Type} [Field K] (embed : K →+* ℂ)
    (modes : I → K) (rho : I → ℝ)
    (read : ∀ i, embed (modes i) = (rho i : ℂ))
    (nonnegative : ∀ i, 0 ≤ rho i) (bounded : ∀ i, rho i ≤ 1) (scale : K) (live : scale ≠ 0) :
    let A : I → K := fun i => scale * modes i
    let B : I → K := fun i => if modes i = 1 then 1 else 0
    (∀ i, A i = 0 → B i = 0) ∧ PlanarHom.ProductCompatibility.Compatible A B := by
  classical
  let A := fun i => scale * modes i
  let B : I → K := fun i => if modes i = 1 then 1 else 0
  have isOne (i : I) : modes i = 1 ↔ rho i = 1 := by
    rw [← embed.injective.eq_iff,read,map_one,← Complex.ofReal_one,Complex.ofReal_inj]
  have word (xs : List I) : (xs.map B).prod = if (xs.map rho).prod = 1 then 1 else 0 := by
    by_cases keep : ∀ i ∈ xs, rho i = 1
    · rw [ite_eq_left ((listProduct_eq_one_iff rho nonnegative bounded xs).mpr keep)]
      have ones : xs.map B = xs.map (fun _ => (1 : K)) := by
        apply List.map_congr_left
        intro i hi
        simp only [B,ite_eq_left ((isOne i).mpr (keep i hi))]
      rw [ones,List.map_const',List.prod_replicate,one_pow]
    · rw [ite_eq_right (keep ∘ (listProduct_eq_one_iff rho nonnegative bounded xs).mp)]
      push Not at keep
      obtain ⟨i,hi,notOne⟩ := keep
      apply List.prod_eq_zero_iff.mpr
      exact List.mem_map.mpr ⟨i,hi,ite_eq_right (notOne ∘ (isOne i).mp)⟩
  have normalized (xs : List I) : (xs.map A).prod = scale^xs.length * (xs.map modes).prod := by
    simp only [A,List.prod_map_mul,List.map_const',List.prod_replicate]
  refine ⟨fun i zero => ?_,fun xs ys lengthEq _ _ productEq => ?_⟩
  · have z : modes i = 0 := (mul_eq_zero.mp zero).resolve_left live
    simp only [z,zero_ne_one,ite_false]
  · rw [normalized,normalized,← lengthEq] at productEq
    have same := congrArg embed (mul_left_cancel₀ (pow_ne_zero xs.length live) productEq)
    have exactProduct (zs : List I) : embed ((zs.map modes).prod) = ((zs.map rho).prod : ℂ) := by
      change embed ((zs.map modes).prod) = Complex.ofRealHom ((zs.map rho).prod)
      simp only [map_list_prod,List.map_map,Function.comp_def,read]
      rfl
    rw [exactProduct,exactProduct,Complex.ofReal_inj] at same
    rw [word,word,same]

end SymPlGH
