module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Data.Fintype.Card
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
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Module.End
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# Orienting paths of two matchings

See Lemma 17.9.

Two fixed-point-free involutions `σ` (the pairing of odd legs inside a vertex, completed on the
field legs) and `τ` (the two ends of an edge) of a finite set split it into alternating
polygons. With `ρ = τ σ`, the two elements of a `τ`-pair lie in different `ρ`-orbits
(`not_sameCycle_tau`): if `τ x = ρ^j x`, then `τ` fixes `ρ^{j/2} x` for even `j` and `σ` fixes
`τ ρ^{(j+1)/2} x` for odd `j`, since `τ ρ τ = ρ⁻¹`. Hence comparing the least elements of the
`ρ`-orbits of `x` and of `τ x` orients every polygon consistently (`orient`): the orientation is
reversed by `τ` and by `σ` (`orient_tau`, `orient_sigma`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open Equiv
open scoped Classical

variable {n : ℕ} (σ τ : Perm (Fin n))

/-- The least element of the orbit of `x` under `ρ`. -/
noncomputable def orbitMin (ρ : Perm (Fin n)) (x : Fin n) : Fin n :=
  (Finset.univ.filter fun y => ρ.SameCycle x y).min' ⟨x, by simpa using Equiv.Perm.SameCycle.refl ρ x⟩

/-- The orbit minimum of `x` is at most every point in the cycle of `x`. -/
theorem orbitMin_le (ρ : Perm (Fin n)) {x y : Fin n} (h : ρ.SameCycle x y) : orbitMin ρ x ≤ y :=
  Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

/-- Every point is in the same cycle as its orbit minimum. -/
theorem sameCycle_orbitMin (ρ : Perm (Fin n)) (x : Fin n) : ρ.SameCycle x (orbitMin ρ x) :=
  (Finset.mem_filter.mp (Finset.min'_mem _ _)).2

/-- Two points have the same orbit minimum iff they are in the same cycle. -/
theorem orbitMin_eq_iff (ρ : Perm (Fin n)) (x y : Fin n) :
    orbitMin ρ x = orbitMin ρ y ↔ ρ.SameCycle x y := by
  have hset : ∀ z w, ρ.SameCycle z w →
      (Finset.univ.filter fun t => ρ.SameCycle z t) = Finset.univ.filter fun t => ρ.SameCycle w t := by
    intro z w h
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩
  constructor
  · intro h
    have hx : ρ.SameCycle x (orbitMin ρ x) := (Finset.mem_filter.mp (Finset.min'_mem _ _)).2
    have hy : ρ.SameCycle y (orbitMin ρ y) := (Finset.mem_filter.mp (Finset.min'_mem _ _)).2
    rw [h] at hx
    exact hx.trans hy.symm
  · intro h
    unfold orbitMin
    congr 1
    exact hset x y h

/-- **The two ends of an edge lie in different orbits of `ρ = τ σ`.** -/
theorem not_sameCycle_tau (hσ : ∀ x, σ (σ x) = x) (hτ : ∀ x, τ (τ x) = x)
    (hσf : ∀ x, σ x ≠ x) (hτf : ∀ x, τ x ≠ x) (x : Fin n) :
    ¬ (τ * σ).SameCycle x (τ x) := by
  set ρ := τ * σ
  have hstep : ∀ w, τ (ρ w) = ρ⁻¹ (τ w) := by
    intro w
    rw [eq_comm, Perm.inv_eq_iff_eq]
    simp [ρ, Perm.mul_apply, hτ, hσ]
  have hconj : ∀ (a : ℕ) (y : Fin n), τ ((ρ ^ a) y) = (ρ⁻¹ ^ a) (τ y) := by
    intro a
    induction a with
    | zero => intro y; rfl
    | succ a ih =>
      intro y
      rw [pow_succ', Perm.mul_apply, hstep, ih, pow_succ', Perm.mul_apply]
  have hcancel : ∀ (a : ℕ) (z : Fin n), (ρ⁻¹ ^ a) ((ρ ^ a) z) = z := by
    intro a z
    rw [inv_pow, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
  rintro ⟨j, hj⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (ρ ^ k) x = τ x := by
    obtain ⟨k, hk⟩ := (show ρ.SameCycle x (τ x) from ⟨j, hj⟩).exists_nat_pow_eq
    exact ⟨k, hk⟩
  rcases Nat.even_or_odd k with ⟨a, ha⟩ | ⟨a, ha⟩
  · apply hτf ((ρ ^ a) x)
    rw [hconj, ← hk, ha, pow_add ρ a a, Perm.mul_apply, hcancel]
  · apply hσf ((ρ ^ a) x)
    have h1 : τ ((ρ ^ (a + 1)) x) = (ρ ^ a) x := by
      rw [hconj, ← hk, ha, show 2 * a + 1 = (a + 1) + a by ring, pow_add ρ (a + 1) a,
        Perm.mul_apply, hcancel]
    have h2 : (ρ ^ (a + 1)) x = τ (σ ((ρ ^ a) x)) := by
      rw [pow_succ', Perm.mul_apply]; rfl
    rw [h2, hτ] at h1
    exact h1

/-- **The orientation**: `x` leaves along its edge when its orbit has the smaller least
element. -/
noncomputable def orient (x : Fin n) : Bool :=
  decide (orbitMin (τ * σ) x < orbitMin (τ * σ) (τ x))

variable {σ τ}

/-- For two fixed-point-free involutions, the orientation flips along `τ`. -/
theorem orient_tau (hσ : ∀ x, σ (σ x) = x) (hτ : ∀ x, τ (τ x) = x)
    (hσf : ∀ x, σ x ≠ x) (hτf : ∀ x, τ x ≠ x) (x : Fin n) :
    orient σ τ (τ x) = !orient σ τ x := by
  have hne : orbitMin (τ * σ) x ≠ orbitMin (τ * σ) (τ x) := fun h =>
    not_sameCycle_tau σ τ hσ hτ hσf hτf x ((orbitMin_eq_iff _ _ _).mp h)
  unfold orient
  rw [hτ]
  rcases lt_or_gt_of_ne hne with h | h
  · simp [h, not_lt_of_gt h]
  · simp [h, not_lt_of_gt h]

/-- For two fixed-point-free involutions, the orientation flips along `σ`. -/
theorem orient_sigma (hσ : ∀ x, σ (σ x) = x) (hτ : ∀ x, τ (τ x) = x)
    (hσf : ∀ x, σ x ≠ x) (hτf : ∀ x, τ x ≠ x) (x : Fin n) :
    orient σ τ (σ x) = !orient σ τ x := by
  have hne : orbitMin (τ * σ) x ≠ orbitMin (τ * σ) (τ x) := fun h =>
    not_sameCycle_tau σ τ hσ hτ hσf hτf x ((orbitMin_eq_iff _ _ _).mp h)
  have h1 : orbitMin (τ * σ) (τ (σ x)) = orbitMin (τ * σ) x := by
    rw [orbitMin_eq_iff]
    exact ⟨-1, by simp [Perm.mul_apply]⟩
  have h2 : orbitMin (τ * σ) (σ x) = orbitMin (τ * σ) (τ x) := by
    rw [orbitMin_eq_iff]
    exact ⟨1, by simp [Perm.mul_apply, hσ]⟩
  unfold orient
  rw [h1, h2]
  rcases lt_or_gt_of_ne hne with h | h
  · simp [h, not_lt_of_gt h]
  · simp [h, not_lt_of_gt h]

end SymPlGH.Evaluation.Ordinary.TypedRecord
