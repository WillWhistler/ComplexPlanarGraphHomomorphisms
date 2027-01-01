module

public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticCoset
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
# Quadratic marks on a coset by finitely many identities

Lemma 45.1: `g_j` is quadratic on its coset, meaning that all
its multiplicative second differences are constant on that coset. On a finite
abelian group `A` a mark `f: A → ℂ` is zero or a quadratic phase on one coset
(`GroupCopyEasyMark`) exactly when (`easyMark_iff_quadCheck`):

* its support `T` is closed under `x - y + z` (a coset),
* `|f|` is constant on `T`,
* the second differences `f(x+g+h) f(x) / (f(x+g) f(x+h))` do not depend on the base
  point `x ∈ T` (written without division).

The polarization of the phase `ph(h) = f(a₀+h)/f(a₀)` is the second difference at
`a₀`; its additivity in each argument is the independence of the base point
(a telescoping product).
-/

@[expose] public section

namespace SymPlGH.Decision.Branch

open SymPlGH.Core
open scoped ComplexConjugate

variable {A : Type*} [AddCommGroup A]

/-- **The finite quadratic test** of Lemma 45.1. -/
def QuadCheck (f : A → ℂ) : Prop :=
  (∀ a, f a = 0) ∨
    ((∀ x y z, f x ≠ 0 → f y ≠ 0 → f z ≠ 0 → f (x - y + z) ≠ 0) ∧
      (∀ x y, f x ≠ 0 → f y ≠ 0 → f x * conj (f x) = f y * conj (f y)) ∧
      (∀ x x' g h, f x ≠ 0 → f x' ≠ 0 → f (x + g) ≠ 0 → f (x + h) ≠ 0 →
        f (x' + g) ≠ 0 → f (x' + h) ≠ 0 →
        f (x + g + h) * f x * f (x' + g) * f (x' + h) =
          f (x' + g + h) * f x' * f (x + g) * f (x + h)))

/-- Two complex numbers with equal `z * conj z` have equal norm. -/
theorem norm_eq_of_mul_conj {z w : ℂ} (h : z * conj z = w * conj w) : ‖z‖ = ‖w‖ := by
  rw [Complex.mul_conj, Complex.mul_conj] at h
  have h' : Complex.normSq z = Complex.normSq w := by exact_mod_cast h
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h'
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h'

/-- **A passing finite test gives an easy mark.** -/
theorem easyMark_of_quadCheck {f : A → ℂ} (h : QuadCheck f) : GroupCopyEasyMark f := by
  by_cases hz : ∀ a, f a = 0
  · exact .inl (funext hz)
  right
  rcases h with h0 | ⟨hcos, hmod, hind⟩
  · exact absurd h0 hz
  push Not at hz
  obtain ⟨a₀, ha₀⟩ := hz
  let H : AddSubgroup A :=
    { carrier := {h | f (a₀ + h) ≠ 0}
      add_mem' := fun {g k} hg hk => by
        have := hcos (a₀ + g) a₀ (a₀ + k) hg ha₀ hk
        have e : a₀ + g - a₀ + (a₀ + k) = a₀ + (g + k) := by abel
        rw [e] at this; exact this
      zero_mem' := by simpa using ha₀
      neg_mem' := fun {g} hg => by
        have := hcos a₀ (a₀ + g) a₀ ha₀ hg ha₀
        have e : a₀ - (a₀ + g) + a₀ = a₀ + -g := by abel
        rw [e] at this; exact this }
  have mem : ∀ g, g ∈ H ↔ f (a₀ + g) ≠ 0 := fun g => Iff.rfl
  let ph : H → ℂ := fun g => f (a₀ + g.1) / f a₀
  have hph : ∀ g : H, f (a₀ + g.1) ≠ 0 := fun g => g.2
  have hsum : ∀ g k : H, f (a₀ + (g.1 + k.1)) ≠ 0 := fun g k => (mem _).1 (H.add_mem g.2 k.2)
  have key : ∀ x y z : H, f (a₀ + (x.1 + (y.1 + z.1))) * f (a₀ + x.1) * f (a₀ + y.1) *
      f (a₀ + z.1) = f (a₀ + (y.1 + z.1)) * f a₀ * f (a₀ + (x.1 + y.1)) * f (a₀ + (x.1 + z.1)) := by
    intro x y z
    have := hind (a₀ + x.1) a₀ y.1 z.1 (hph x) ha₀ (by simpa [add_assoc] using hsum x y)
      (by simpa [add_assoc] using hsum x z) (hph y) (hph z)
    simpa [add_assoc] using this
  refine ⟨GroupCopyQuadraticOnCoset.mk H a₀ (f a₀) ha₀ ph ?_ ?_ ?_⟩
  · refine ⟨by simp [ph, div_self ha₀], fun x => ?_, fun x y z => ?_, fun x y z => ?_⟩
    · have := norm_eq_of_mul_conj (hmod _ _ (hph x) ha₀)
      simp only [ph, norm_div, this, div_self (norm_ne_zero_iff.2 ha₀)]
    · have k := key x y z
      have hx := hph x; have hy := hph y; have hz := hph z
      have hxy := hsum x y; have hxz := hsum x z; have hyz := hsum y z
      have hxyz : f (a₀ + (x.1 + (y.1 + z.1))) ≠ 0 := by
        have := hsum x (y + z); simpa using this
      simp only [groupCopyPolarization, ph, AddSubgroup.coe_add, add_assoc]
      field_simp
      linear_combination k
    · have k := key x y z
      have hx := hph x; have hy := hph y; have hz := hph z
      have hxy := hsum x y; have hxz := hsum x z; have hyz := hsum y z
      have hxyz : f (a₀ + (x.1 + (y.1 + z.1))) ≠ 0 := by
        have := hsum x (y + z); simpa using this
      simp only [groupCopyPolarization, ph, AddSubgroup.coe_add]
      field_simp
      linear_combination k
  · intro x
    simp only [ph]
    field_simp
  · intro a ha
    by_contra hne
    exact ha ((mem _).2 (by simpa using hne))

/-- **An easy mark passes the finite test.** -/
theorem quadCheck_of_easyMark {f : A → ℂ} (h : GroupCopyEasyMark f) : QuadCheck f := by
  rcases h with h0 | hQ
  · exact .inl fun a => by rw [h0]; rfl
  obtain ⟨Q⟩ := hQ
  right
  set L := Q.subgroup
  set s := Q.shift
  set ph := Q.phase
  have hq := Q.phase_quadratic
  have hval : ∀ a (ha : a - s ∈ L), f a = Q.scalar * ph ⟨a - s, ha⟩ := by
    intro a ha
    have := Q.on_coset ⟨a - s, ha⟩
    have e : Q.shift + (a - s) = a := by simp [s]
    rw [e] at this
    exact this
  have hsupp : ∀ a, f a ≠ 0 → a - s ∈ L := by
    intro a ha
    by_contra hn
    exact ha (Q.outside_coset a hn)
  have hne : ∀ a (ha : a - s ∈ L), f a ≠ 0 := fun a ha => by
    rw [hval a ha]; exact mul_ne_zero Q.scalar_ne_zero (hq.ne_zero _)
  have hmul : ∀ x y : L, ph (x + y) = ph x * ph y * groupCopyPolarization L ph x y := by
    intro x y
    have hx : ph x ≠ 0 := hq.ne_zero x
    have hy : ph y ≠ 0 := hq.ne_zero y
    unfold groupCopyPolarization
    field_simp
  refine ⟨fun x y z hx hy hz => hne _ ?_, fun x y hx hy => ?_, fun x x' g k hx hx' hxg hxk hx'g hx'k => ?_⟩
  · have e : x - y + z - s = (x - s) - (y - s) + (z - s) := by abel
    rw [e]
    exact L.add_mem (L.sub_mem (hsupp x hx) (hsupp y hy)) (hsupp z hz)
  · have n1 : ‖ph ⟨x - s, hsupp x hx⟩‖ = 1 := hq.norm_one _
    have n2 : ‖ph ⟨y - s, hsupp y hy⟩‖ = 1 := hq.norm_one _
    rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      hval x (hsupp x hx), hval y (hsupp y hy), norm_mul, norm_mul, n1, n2]
  · have hg : g ∈ L := by
      have := L.sub_mem (hsupp _ hxg) (hsupp x hx)
      have e : x + g - s - (x - s) = g := by abel
      rwa [e] at this
    have hk : k ∈ L := by
      have := L.sub_mem (hsupp _ hxk) (hsupp x hx)
      have e : x + k - s - (x - s) = k := by abel
      rwa [e] at this
    set p : L := ⟨x - s, hsupp x hx⟩
    set p' : L := ⟨x' - s, hsupp x' hx'⟩
    set G : L := ⟨g, hg⟩
    set K : L := ⟨k, hk⟩
    have v : ∀ a (ha : a - s ∈ L) (t : L), (a - s = t.1) → f a = Q.scalar * ph t := by
      intro a ha t ht
      rw [hval a ha]; congr 2; exact Subtype.ext ht
    have mem3 : ∀ a b c : A, a - s ∈ L → b ∈ L → c ∈ L → a + b + c - s ∈ L := fun a b c ha hb hc => by
      have e : a + b + c - s = (a - s) + b + c := by abel
      rw [e]; exact L.add_mem (L.add_mem ha hb) hc
    have mem2 : ∀ a b : A, a - s ∈ L → b ∈ L → a + b - s ∈ L := fun a b ha hb => by
      have e : a + b - s = (a - s) + b := by abel
      rw [e]; exact L.add_mem ha hb
    rw [v (x + g + k) (mem3 _ _ _ p.2 hg hk) (p + G + K) (by simp [p, G, K]; abel),
      v x p.2 p rfl, v (x' + g) (mem2 _ _ p'.2 hg) (p' + G) (by simp [p', G]; abel),
      v (x' + k) (mem2 _ _ p'.2 hk) (p' + K) (by simp [p', K]; abel),
      v (x' + g + k) (mem3 _ _ _ p'.2 hg hk) (p' + G + K) (by simp [p', G, K]; abel),
      v x' p'.2 p' rfl, v (x + g) (mem2 _ _ p.2 hg) (p + G) (by simp [p, G]; abel),
      v (x + k) (mem2 _ _ p.2 hk) (p + K) (by simp [p, K]; abel)]
    rw [hmul (p + G) K, hmul p G, hmul p K, hmul (p' + G) K, hmul p' G, hmul p' K,
      hq.polar_add_left p G K, hq.polar_add_left p' G K]
    ring

end SymPlGH.Decision.Branch
