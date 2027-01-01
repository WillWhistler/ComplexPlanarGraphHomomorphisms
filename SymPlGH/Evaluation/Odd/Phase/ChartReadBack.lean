module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin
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
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

/-!
# Reading a realized image back from an injective chart

See Section 15.

`exists_readBack`: for a finite-dimensional space `M` over `K`, an injective `K`-linear chart
`g : M → K^n` and a `ι`-semilinear map `h : M → T` into a `K′`-module, there is a `K′`-linear `Ψ` with
`Ψ (ι ∘ g m) = h m` for every `m`: the change of coordinates of Step 3 exists as soon as the chart is
injective. `Ψ` is `h` on a basis after the image under `ι` of a left inverse of `g`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Phase

open scoped BigOperators

/-- **The change of coordinates exists for an injective chart** (Section 15). -/
theorem exists_readBack {K K' : Type} [Field K] [Field K'] (ι : K →+* K') {M : Type} [AddCommGroup M]
    [Module K M] [FiniteDimensional K M] {T : Type} [AddCommGroup T] [Module K' T] {n : ℕ}
    (g : M →ₗ[K] (Fin n → K)) (hg : Function.Injective g) (h : M →ₛₗ[ι] T) :
    ∃ Ψ : (Fin n → K') →ₗ[K'] T, ∀ m, Ψ (fun e => ι (g m e)) = h m := by
  classical
  let b := Module.finBasis K M
  obtain ⟨H, hH⟩ := g.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hg)
  let Hc : (Fin n → K) →ₗ[K] (Fin (Module.finrank K M) → K) := b.equivFun.toLinearMap ∘ₗ H
  let Hm := LinearMap.toMatrix' Hc
  let comb : (Fin (Module.finrank K M) → K') →ₗ[K'] T :=
    { toFun := fun c => ∑ k, c k • h (b k)
      map_add' := fun c c' => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c => by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
        RingHom.id_apply] }
  refine ⟨comb ∘ₗ (Hm.map ι).mulVecLin, fun m => ?_⟩
  have h1 : (Hm.map ι).mulVec (fun e => ι (g m e)) = fun k => ι (b.equivFun m k) := by
    have : (fun e => ι (g m e)) = ι ∘ g m := rfl
    rw [this]
    funext k
    rw [← RingHom.map_mulVec]
    simp only [Function.comp_apply, Hm, LinearMap.toMatrix'_mulVec, Hc, LinearMap.coe_comp,
      LinearEquiv.coe_toLinearMap]
    have := congrFun (congrArg DFunLike.coe hH) m
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply] at this
    rw [this]
  simp only [LinearMap.coe_comp, Function.comp_apply, Matrix.mulVecLin_apply, h1, comb,
    LinearMap.coe_mk, AddHom.coe_mk]
  conv_rhs => rw [← b.sum_equivFun m]
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => (map_smulₛₗ h _ _).symm

end SymPlGH.Evaluation.Odd.Phase
