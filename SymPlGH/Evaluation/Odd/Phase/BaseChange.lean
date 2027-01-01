module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin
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
# Linear relations over the record field persist over the field of the realization

See Section 15.

The physical chart of Step 2 has its entries in the record field `K`; the system is solved over the
field `K′` of the realization. A solution over `K′` is a combination of solutions over `K` (the kernel of
a matrix over `K` spans the kernel of its image over `K′`). Here this is used through linear functionals:

* `dot_map_eq_zero_of_ker`: a functional over `K` vanishing on the kernel of `G` over `K` vanishes, read
  through `ι`, on the kernel of `G` read through `ι` (it is a combination of the rows of `G`).
* `blockMultiple_map`: if every solution over `K` of `∑_j z_j x_j = ∑_β t_β y_β` has `t` a multiple of `c`,
  so has every solution over `K′` of the same system read through `ι`, with `t` a multiple of `ι ∘ c`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Phase

open scoped BigOperators

variable {K K' : Type} [Field K] [Field K'] (ι : K →+* K')

/-- **A functional vanishing on the kernel over `K` vanishes on the kernel over `K′`.** -/
theorem dot_map_eq_zero_of_ker {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (G : Matrix m n K) (f : n → K) (hf : ∀ v : n → K, G.mulVec v = 0 → ∑ k, f k * v k = 0)
    (v' : n → K') (hv' : (G.map ι).mulVec v' = 0) : ∑ k, ι (f k) * v' k = 0 := by
  classical
  let F : Module.Dual K (n → K) :=
    { toFun := fun v => ∑ k, f k * v k
      map_add' := fun v w => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring }
  have hF : F ∈ (LinearMap.ker (Matrix.mulVecLin G)).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro v hv
    exact hf v hv
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hF
  obtain ⟨lam, hlam⟩ := hF
  set c : m → K := fun e => lam (Pi.single e 1)
  have hfk : ∀ k, f k = ∑ e, c e * G e k := by
    intro k
    have h1 := congrArg (fun φ : Module.Dual K (n → K) => φ (Pi.single k 1)) hlam
    simp only [LinearMap.dualMap_apply, F, LinearMap.coe_mk, AddHom.coe_mk] at h1
    have h2 : ∑ k', f k' * (Pi.single k (1 : K) : n → K) k' = f k := by
      rw [Finset.sum_eq_single k (fun b _ hb => by simp [hb]) (by simp)]
      simp
    rw [← h2, ← h1]
    have h3 : Matrix.mulVecLin G (Pi.single k 1) = ∑ e, G e k • (Pi.single e (1 : K) : m → K) := by
      funext e'
      simp [Matrix.mulVec_single, Finset.sum_apply, Pi.single_apply]
    rw [h3, map_sum]
    exact Finset.sum_congr rfl fun e _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have hrow : ∀ e, ∑ k, ι (G e k) * v' k = 0 := by
    intro e
    have := congrFun hv' e
    simpa [Matrix.mulVec, dotProduct] using this
  calc ∑ k, ι (f k) * v' k = ∑ e, ι (c e) * ∑ k, ι (G e k) * v' k := by
        simp only [hfk, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = 0 := by simp [hrow]

/-- **Block multiples persist over `K′`** (Section 15): if every solution over `K` of
`∑_j z_j x_j = ∑_β t_β y_β` has `t = κ c`, every solution over `K′` of the system read through `ι` has
`t = κ (ι ∘ c)`. -/
theorem blockMultiple_map {E J A : Type} [Fintype E] [Fintype J] [Fintype A] [DecidableEq E]
    [DecidableEq J] [DecidableEq A] (x : J → E → K) (y : A → E → K) (c : A → K)
    (h : ∀ (z : J → K) (t : A → K), ∑ j, z j • x j = ∑ β, t β • y β → ∃ κ : K, t = κ • c)
    (z : J → K') (t : A → K')
    (hzt : ∑ j, z j • (fun e => ι (x j e)) = ∑ β, t β • (fun e => ι (y β e))) :
    ∃ κ : K', t = κ • fun β => ι (c β) := by
  classical
  let G : Matrix E (J ⊕ A) K := Matrix.of fun e k => Sum.elim (fun j => x j e) (fun β => -y β e) k
  have hsolK : ∀ v : J ⊕ A → K, G.mulVec v = 0 →
      ∃ κ : K, (fun β => v (Sum.inr β)) = κ • c := by
    intro v hv
    refine h (fun j => v (Sum.inl j)) (fun β => v (Sum.inr β)) ?_
    funext e
    have := congrFun hv e
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, G, Matrix.of_apply, Sum.elim_inl,
      Sum.elim_inr, Pi.zero_apply] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have h' : ∑ j, x j e * v (Sum.inl j) = ∑ β, y β e * v (Sum.inr β) := by
      rw [← sub_eq_zero, ← this]
      simp only [neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
    rw [show ∑ j, v (Sum.inl j) * x j e = ∑ j, x j e * v (Sum.inl j) from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _, h']
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  let v' : J ⊕ A → K' := Sum.elim z t
  have hv' : (G.map ι).mulVec v' = 0 := by
    funext e
    have := congrFun hzt e
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.map_apply, G, Matrix.of_apply,
      Sum.elim_inl,
      Sum.elim_inr, v', Pi.zero_apply, map_neg, neg_mul, Finset.sum_neg_distrib]
    rw [show ∑ j, ι (x j e) * z j = ∑ j, z j * ι (x j e) from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _, this,
      show ∑ β, t β * ι (y β e) = ∑ β, ι (y β e) * t β from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _]
    exact add_neg_cancel _
  -- the functionals `t_β` and `t_α c_β - t_β c_α`
  have hfun : ∀ f : A → K, (∀ κ : K, ∑ β, f β * (κ * c β) = 0) → ∑ β, ι (f β) * t β = 0 := by
    intro f hf
    have := dot_map_eq_zero_of_ker ι G (Sum.elim (fun _ => 0) f) (fun v hv => by
      obtain ⟨κ, hκ⟩ := hsolK v hv
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero,
        zero_add]
      have := hf κ
      rw [← this]
      exact Finset.sum_congr rfl fun β _ => by
        rw [show v (Sum.inr β) = (κ • c) β from congrFun hκ β, Pi.smul_apply, smul_eq_mul]) v' hv'
    simpa [Fintype.sum_sum_type, v'] using this
  by_cases hc : c = 0
  · refine ⟨0, funext fun β => ?_⟩
    have := hfun (Pi.single β 1) (fun κ => by simp [hc])
    simpa [Pi.single_apply] using this
  · obtain ⟨α, hα⟩ : ∃ α, c α ≠ 0 := Function.ne_iff.mp hc
    have hια : ι (c α) ≠ 0 := (map_ne_zero ι).mpr hα
    refine ⟨t α / ι (c α), funext fun β => ?_⟩
    have := hfun (fun γ => (if γ = α then c β else 0) - (if γ = β then c α else 0)) (fun κ => by
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      ring)
    simp only [map_sub, sub_mul, Finset.sum_sub_distrib, apply_ite ι, map_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination (-1 : K') * this

end SymPlGH.Evaluation.Odd.Phase
