module

public import SymPlGH.Core.ProjectiveFrame
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Set.Finite.Basic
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
# Finitely many rays of Schur powers

Theorem 36.5 as used in Section 37: when the Schur powers of a tensor of the residual calculus lie on
finitely many lines, its positive values are one number.

* `SchurRaysFinite v`: the pointwise powers `v^{N+1}` lie on finitely many
  projective rays;
* `exists_pow_eq_of_schurRaysFinite`: two nonzero entries have equal
  powers for some positive exponent (their ratio is a root of unity);
* `eq_of_schurRaysFinite`: two positive real entries are equal.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Moments

/-- The Schur powers `v^{N+1}`, `N ≥ 0`, lie on finitely many rays. -/
def SchurRaysFinite {ι : Type} (v : ι → ℂ) : Prop :=
  (projectiveRay ℂ '' Set.range (fun N : ℕ => fun b => v b ^ (N + 1))).Finite

/-- If the Schur powers of a vector lie on finitely many rays, any two nonzero entries have equal
    positive powers. -/
theorem exists_pow_eq_of_schurRaysFinite {ι : Type} {v : ι → ℂ} (h : SchurRaysFinite v)
    {a b : ι} (ha : v a ≠ 0) (hb : v b ≠ 0) : ∃ m : ℕ, 0 < m ∧ v a ^ m = v b ^ m := by
  obtain ⟨N, M, hNM, hEq⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
    (f := fun N : ℕ => projectiveRay ℂ (fun b => v b ^ (N + 1)))
    (fun N => Set.mem_image_of_mem (projectiveRay ℂ) (Set.mem_range_self (f := fun N : ℕ => fun b => v b ^ (N + 1)) N)) h
  obtain ⟨c, hc⟩ := (projectiveRay_eq_iff ℂ _ _).mp hEq
  have hca := congrFun hc a
  have hcb := congrFun hc b
  simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul] at hca hcb
  refine ⟨M - N, by omega, ?_⟩
  have hsplit : ∀ z : ℂ, z ^ (M + 1) = z ^ (N + 1) * z ^ (M - N) := fun z => by
    rw [← pow_add]; congr 1; omega
  rw [hsplit] at hca hcb
  have e1 : (c : ℂ) = v a ^ (M - N) :=
    mul_right_cancel₀ (pow_ne_zero _ ha) (by rw [hca]; ring)
  have e2 : (c : ℂ) = v b ^ (M - N) :=
    mul_right_cancel₀ (pow_ne_zero _ hb) (by rw [hcb]; ring)
  rw [← e1, ← e2]

/-- Two positive real entries of a tensor whose Schur powers lie on finitely
many rays are equal. -/
theorem eq_of_schurRaysFinite {ι : Type} {v : ι → ℂ} (h : SchurRaysFinite v) {a b : ι}
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (ha : v a = r) (hb : v b = s) : r = s := by
  obtain ⟨m, hm, hpow⟩ := exists_pow_eq_of_schurRaysFinite h
    (by rw [ha]; exact_mod_cast hr.ne') (by rw [hb]; exact_mod_cast hs.ne')
  rw [ha, hb, ← Complex.ofReal_pow, ← Complex.ofReal_pow] at hpow
  exact (pow_left_inj₀ hr.le hs.le hm.ne').mp (Complex.ofReal_injective hpow)

end SymPlGH.Hardness.Ordinary.Moments
