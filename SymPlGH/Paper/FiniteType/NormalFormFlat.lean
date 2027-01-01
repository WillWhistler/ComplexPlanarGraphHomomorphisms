module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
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
# Flat matrices

A tensor is flat when all ratios of its nonzero entries are roots of unity
(Section 40). This file collects the elementary facts about flat
matrices used by the Normal form lemma: a flat matrix is a scalar times a
matrix of roots of unity with a common even order, flatness ignores a
nonzero scalar, and a flat matrix with a positive real entry `d` has all
nonzero entries of norm `d`.
-/

@[expose] public section

namespace SymPlGH.Paper.FiniteType

open Complex

/-- A matrix is flat when every ratio of two of its nonzero entries is a root of unity. -/
def FlatMatrix {ι κ : Type*} (T : ι → κ → ℂ) : Prop :=
  ∀ x y x' y', T x y ≠ 0 → T x' y' ≠ 0 → ∃ n, 0 < n ∧ (T x y / T x' y') ^ n = 1

/-- A complex number is a root of unity. -/
def IsRootOfUnity (z : ℂ) : Prop := ∃ n, 0 < n ∧ z ^ n = 1

theorem IsRootOfUnity.norm_eq_one {z : ℂ} (h : IsRootOfUnity z) : ‖z‖ = 1 := by
  obtain ⟨n, hn, h⟩ := h
  exact norm_eq_one_of_pow_eq_one h hn.ne'

theorem IsRootOfUnity.ne_zero {z : ℂ} (h : IsRootOfUnity z) : z ≠ 0 := by
  intro hz
  have := h.norm_eq_one
  rw [hz, norm_zero] at this
  exact zero_ne_one this

theorem IsRootOfUnity.one : IsRootOfUnity 1 := ⟨1, one_pos, one_pow 1⟩

theorem IsRootOfUnity.mul {z w : ℂ} (hz : IsRootOfUnity z) (hw : IsRootOfUnity w) :
    IsRootOfUnity (z * w) := by
  obtain ⟨n, hn, hz⟩ := hz
  obtain ⟨m, hm, hw⟩ := hw
  refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
  rw [mul_pow, pow_mul, hz, one_pow, mul_comm n m, pow_mul, hw, one_pow, one_mul]

theorem IsRootOfUnity.inv {z : ℂ} (hz : IsRootOfUnity z) : IsRootOfUnity z⁻¹ := by
  obtain ⟨n, hn, h⟩ := hz
  exact ⟨n, hn, by rw [inv_pow, h, inv_one]⟩

theorem IsRootOfUnity.div {z w : ℂ} (hz : IsRootOfUnity z) (hw : IsRootOfUnity w) :
    IsRootOfUnity (z / w) := by
  rw [div_eq_mul_inv]
  exact hz.mul hw.inv

theorem IsRootOfUnity.conj {z : ℂ} (hz : IsRootOfUnity z) :
    IsRootOfUnity ((starRingEnd ℂ) z) := by
  obtain ⟨n, hn, h⟩ := hz
  exact ⟨n, hn, by rw [← map_pow, h, map_one]⟩

/-- For a root of unity the conjugate is the inverse. -/
theorem IsRootOfUnity.conj_eq_inv {z : ℂ} (hz : IsRootOfUnity z) : (starRingEnd ℂ) z = z⁻¹ := by
  have h1 := hz.norm_eq_one
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, h1]
  simp

/-- Two positive reals whose ratio is a root of unity are equal. -/
theorem eq_of_rootOfUnity_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : IsRootOfUnity ((a : ℂ) / b)) : a = b := by
  have h1 := h.norm_eq_one
  rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha.le,
    Real.norm_of_nonneg hb.le, div_eq_one_iff_eq hb.ne'] at h1
  exact h1

variable {ι κ : Type*}

theorem FlatMatrix.ratio {T : ι → κ → ℂ} (hT : FlatMatrix T) {x y x' y'} (h : T x y ≠ 0)
    (h' : T x' y' ≠ 0) : IsRootOfUnity (T x y / T x' y') :=
  hT x y x' y' h h'

/-- In a flat matrix with a positive real entry `d`, every nonzero entry has norm `d`. -/
theorem FlatMatrix.norm_eq {T : ι → κ → ℂ} (hT : FlatMatrix T) {x₀ y₀} {d : ℝ} (hd : 0 < d)
    (h0 : T x₀ y₀ = d) {x y} (hxy : T x y ≠ 0) : ‖T x y‖ = d := by
  have h1 := (hT.ratio hxy (by rw [h0]; exact_mod_cast hd.ne')).norm_eq_one
  rw [norm_div, h0, Complex.norm_real, Real.norm_of_nonneg hd.le, div_eq_one_iff_eq hd.ne'] at h1
  exact h1

/-- In a flat matrix with natural-number entries, all nonzero entries are equal. -/
theorem FlatMatrix.nat_eq {T : ι → κ → ℕ} (hT : FlatMatrix fun x y => (T x y : ℂ)) {x y x' y'}
    (h : T x y ≠ 0) (h' : T x' y' ≠ 0) : T x y = T x' y' := by
  have hc : IsRootOfUnity (((T x y : ℝ) : ℂ) / ((T x' y' : ℝ) : ℂ)) := by
    have := hT.ratio (x := x) (y := y) (x' := x') (y' := y') (by exact_mod_cast h)
      (by exact_mod_cast h')
    simpa using this
  have := eq_of_rootOfUnity_ratio (by exact_mod_cast Nat.pos_of_ne_zero h)
    (by exact_mod_cast Nat.pos_of_ne_zero h') hc
  exact_mod_cast this

/-- Flatness is unchanged by a nonzero scalar. -/
theorem flatMatrix_smul_iff {T : ι → κ → ℂ} {c : ℂ} (hc : c ≠ 0) :
    FlatMatrix (fun x y => c * T x y) ↔ FlatMatrix T := by
  constructor
  · intro h x y x' y' h1 h2
    have := h x y x' y' (mul_ne_zero hc h1) (mul_ne_zero hc h2)
    rwa [mul_div_mul_left _ _ hc] at this
  · intro h x y x' y' h1 h2
    rw [mul_div_mul_left _ _ hc]
    exact h x y x' y' (right_ne_zero_of_mul h1) (right_ne_zero_of_mul h2)

/-- A flat matrix is a nonzero entry times a matrix whose nonzero entries are roots of unity of
one common even order. -/
theorem FlatMatrix.exists_common_order [Fintype ι] [Fintype κ] {T : ι → κ → ℂ}
    (hT : FlatMatrix T) {x₀ y₀} (h0 : T x₀ y₀ ≠ 0) :
    ∃ h, 0 < h ∧ Even h ∧ ∀ x y, T x y ≠ 0 → (T x y / T x₀ y₀) ^ h = 1 := by
  classical
  let n : ι × κ → ℕ := fun p =>
    if hp : T p.1 p.2 ≠ 0 then (hT p.1 p.2 x₀ y₀ hp h0).choose else 1
  have hn : ∀ p, 0 < n p := by
    intro p
    by_cases hp : T p.1 p.2 ≠ 0
    · simp only [n, ne_eq, hp, not_false_eq_true, ↓reduceDIte]
      exact (hT p.1 p.2 x₀ y₀ hp h0).choose_spec.1
    · simp only [n, hp, ↓reduceDIte, Nat.lt_add_one]
  refine ⟨2 * ∏ p, n p, Nat.mul_pos two_pos (Finset.prod_pos fun p _ => hn p),
    even_two_mul _, fun x y hxy => ?_⟩
  obtain ⟨k, hk⟩ : n (x, y) ∣ 2 * ∏ p, n p :=
    Dvd.dvd.mul_left (Finset.dvd_prod_of_mem n (Finset.mem_univ _)) 2
  have hspec : (T x y / T x₀ y₀) ^ n (x, y) = 1 := by
    have := (hT x y x₀ y₀ hxy h0).choose_spec.2
    simp only [n, ne_eq, hxy, not_false_eq_true, ↓reduceDIte]
    exact this
  rw [hk, pow_mul, hspec, one_pow]

end SymPlGH.Paper.FiniteType
