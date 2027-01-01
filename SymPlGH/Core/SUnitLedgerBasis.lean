module

public import SymPlGH.Core.Finite.FinitePlaceSUnitGroup
public import Mathlib.GroupTheory.Torsion
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Count
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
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
# Integer ledger coordinates for every S-unit

The finitely generated quotient by torsion has a finite integer
basis. Lifting that basis fixes the generators used by the ledger.
The residual factor in the original field is torsion.
-/

@[expose] public section

namespace SymPlGH.UnitEquation

open scoped NumberField

noncomputable section

/-- A finitely generated commutative group admits integer ledger
generators, independent modulo torsion. -/
theorem exists_groupLedgerGenerators (G : Type*) [CommGroup G] [Group.FG G] :
    ∃ (k : ℕ) (g : Fin k → G),
      (∀ b : Fin k → ℤ, IsOfFinOrder (∏ i, g i ^ b i) → b = 0) ∧
      ∀ u : G, ∃ (b : Fin k → ℤ) (z : G), IsOfFinOrder z ∧ u = z * ∏ i, g i ^ b i := by
  classical
  let Q := G ⧸ CommGroup.torsion G
  let quotient : G →* Q := QuotientGroup.mk' (CommGroup.torsion G)
  have qSurjective : Function.Surjective quotient := QuotientGroup.mk'_surjective _
  have qFinite : Module.Finite ℤ (Additive Q) := Module.Finite.iff_addGroup_fg.mpr inferInstance
  have qTorsionFree : IsMulTorsionFree Q := inferInstance
  have qRoots : HasUniqueRoots Q := ⟨fun _ nonzero a b eq =>
    eq_of_pow_eq_pow_of_commute nonzero (Commute.all a b) eq⟩
  have qFree : Module.IsTorsionFree ℤ (Additive Q) := Module.isTorsionFree_int_iff_hasUniqueDiv.mpr inferInstance
  let k := Module.finrank ℤ (Additive Q)
  let basis : Module.Basis (Fin k) ℤ (Additive Q) := Module.finBasis ℤ (Additive Q)
  choose g lift using fun i : Fin k => qSurjective (basis i).toMul
  let powers (b : Fin k → ℤ) : G := ∏ i, g i ^ b i
  have read (b : Fin k → ℤ) : Additive.ofMul (quotient (powers b)) = ∑ i, b i • basis i := by
    simp only [powers, map_prod, map_zpow, ofMul_prod, ofMul_zpow, lift, ofMul_toMul]
  refine ⟨k,g,?_,?_⟩
  · intro b finite_order
    have sub : powers b ∈ CommGroup.torsion G := finite_order
    have killed : quotient (powers b) = 1 := (QuotientGroup.eq_one_iff _).mpr sub
    have zero : (∑ i, b i • basis i) = 0 := by
      rw [← read, killed]
      rfl
    exact funext (Fintype.linearIndependent_iff.mp basis.linearIndependent b zero)
  · intro u
    let b (i : Fin k) := basis.repr (Additive.ofMul (quotient u)) i
    have same : quotient (powers b) = quotient u := by
      change Additive.ofMul (quotient (powers b)) = Additive.ofMul (quotient u)
      rw [read]
      exact basis.sum_repr _
    let z := u * (powers b)⁻¹
    have closed : quotient z = 1 := by simp [z,same]
    have torsion : z ∈ CommGroup.torsion G := (QuotientGroup.eq_one_iff _).mp closed
    exact ⟨b,z,torsion,(by simp [z,powers,mul_assoc])⟩

/-- The exact field embedding preserves and detects torsion in groups
of field units. -/
theorem fieldUnitSubgroup_finiteOrder_iff (K : Type*) [Field K] (G : Subgroup Kˣ) (u : G) :
    IsOfFinOrder (u.val : K) ↔ IsOfFinOrder u := by
  let embed : G →* K := (Units.coeHom K).comp G.subtype
  have embedInj : Function.Injective embed := Units.val_injective.comp Subtype.val_injective
  exact embedInj.isOfFinOrder_iff

end
end SymPlGH.UnitEquation
