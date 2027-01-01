module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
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
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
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
# A finite subspace can be parametrized by selected coordinates

The ambient coordinate functionals restrict to a spanning family in
the dual of a subspace. A basis drawn from that family gives a linear
equivalence to the corresponding coordinate cube.
-/

@[expose] public section

namespace SymPlGH.Core

open LinearMap

noncomputable section

variable {K I : Type*} [Field K] [Fintype I]

private theorem restrictedCoordinates_span (L : Submodule K (I → K)) :
    Submodule.span K (Set.range (fun i : I => (LinearMap.proj i).comp L.subtype)) = ⊤ := by
  classical
  apply top_unique
  intro functional _
  obtain ⟨retract, retractLaw⟩ := LinearMap.exists_leftInverse_of_injective L.subtype
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  let extended : (I → K) →ₗ[K] K := functional.comp retract
  let coefficient := fun i : I => extended ((Pi.basisFun K I) i)
  have recovered : (∑ i : I, coefficient i • (LinearMap.proj i).comp L.subtype) = functional := by
    ext x
    change (∑ i : I, coefficient i • (LinearMap.proj i).comp L.subtype) x = functional x
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.comp_apply,
      LinearMap.proj_apply, Submodule.subtype_apply]
    have expansion := congrArg extended ((Pi.basisFun K I).sum_repr x.val)
    simp only [Pi.basisFun_repr, map_sum, map_smul, smul_eq_mul] at expansion
    have projected : retract x.val = x := congrArg (fun f : L →ₗ[K] L => f x) retractLaw
    calc
      (∑ i, coefficient i * x.val i) = extended x.val := by
        simpa only [coefficient, mul_comm] using expansion
      _ = functional x := by
        change functional (retract x.val) = functional x
        rw [projected]
  rw [← recovered]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ (coefficient i)
    (Submodule.subset_span (Set.mem_range_self i)))

/-- Some subset of the ambient coordinates parametrizes the subspace
bijectively. The equivalence is literally the ordered restriction to
those coordinates. -/
theorem exists_submodule_coordinateProjection_linearEquiv (L : Submodule K (I → K)) :
    ∃ (n : ℕ) (ports : Fin n ↪ I) (coordinates : L ≃ₗ[K] (Fin n → K)),
      ∀ x i, coordinates x i = x.val (ports i) := by
  classical
  let coordinate (i : I) : Module.Dual K L := (LinearMap.proj i).comp L.subtype
  obtain ⟨J, selected, selectedInjective, spanEq, independent⟩ := exists_linearIndependent' K coordinate
  let _ : Finite J := Finite.of_injective selected selectedInjective
  let _ : Fintype J := Fintype.ofFinite J
  let n := Fintype.card J
  let enum : Fin n ≃ J := (Fintype.equivFin J).symm
  let ports : Fin n ↪ I := enum.toEmbedding.trans ⟨selected, selectedInjective⟩
  have selectedSpans : ⊤ ≤ Submodule.span K (Set.range (coordinate ∘ selected)) := by
    rw [spanEq, show Submodule.span K (Set.range coordinate) = ⊤ from restrictedCoordinates_span L]
  let basis : Module.Basis J K (Module.Dual K L) := Module.Basis.mk independent selectedSpans
  have basisValue (j : J) : basis j = coordinate (selected j) := by
    simp [basis]
  let code : L →ₗ[K] (Fin n → K) := LinearMap.pi (fun i => coordinate (selected (enum i)))
  have faithful : Function.Injective code := by
    intro x y equality
    apply (Module.evalEquiv K L).injective
    apply basis.ext
    intro i
    change basis i x = basis i y
    rw [basisValue]
    have atPort := congrFun equality (enum.symm i)
    change coordinate (selected (enum (enum.symm i))) x =
      coordinate (selected (enum (enum.symm i))) y at atPort
    simpa only [enum.apply_symm_apply] using atPort
  have onto : Function.Surjective code := by
    intro values
    let functional : Module.Dual K (Module.Dual K L) := basis.constr K (values ∘ enum.symm)
    refine ⟨(Module.evalEquiv K L).symm functional, ?_⟩
    funext i
    change coordinate (selected (enum i)) ((Module.evalEquiv K L).symm functional) = values i
    rw [← basisValue, Module.apply_evalEquiv_symm_apply]
    change (basis.constr K (values ∘ enum.symm)) (basis (enum i)) = _
    rw [Module.Basis.constr_basis]
    simp
  exact ⟨n, ports, LinearEquiv.ofBijective code ⟨faithful, onto⟩, fun _ _ => rfl⟩

end

end SymPlGH.Core
