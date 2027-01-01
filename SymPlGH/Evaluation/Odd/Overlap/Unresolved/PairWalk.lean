module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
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
# The alternating cycles of two perfect matchings

See Lemma 10.8.

Two matchings of a finite set are fixed-point-free involutions `σ_A`, `σ_B`. Put `π = σ_B σ_A`.
The walk from `x` lists `x, σ_A x, π x, σ_A π x, …` up to the minimal period `k` of `π` at `x`
(`walk`). Then:

* `conj_pi`: `σ_A π σ_A = π⁻¹`, so `σ_A` reverses the orbits of `π`;
* `sigmaA_not_sameCycle`: `σ_A x` is not in the `π`-orbit of `x` (a fixed point of `σ_A` or `σ_B`
  would arise at the middle of the cycle);
* `walk_nodup`, `mem_walk_iff`: the walk lists its alternating cycle without repetition;
* `inCycle` is an equivalence whose classes are the alternating cycles.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap.Walk

open Equiv

variable {α : Type} (σA σB : Perm α)

/-- The product `π = σ_B σ_A`. -/
def pi : Perm α := σB * σA

variable {σA σB}

/-- Conjugating the product of two involutions by the first inverts it. -/
theorem conj_pi (hA : σA * σA = 1) (hB : σB * σB = 1) : σA * pi σA σB * σA = (pi σA σB)⁻¹ := by
  unfold pi
  rw [mul_inv_rev]
  have hA' : σA⁻¹ = σA := inv_eq_of_mul_eq_one_right hA
  have hB' : σB⁻¹ = σB := inv_eq_of_mul_eq_one_right hB
  rw [hA', hB', mul_assoc, mul_assoc, hA, mul_one]

/-- The first involution reverses the powers of the product of the involutions. -/
theorem sigmaA_zpow (hA : σA * σA = 1) (hB : σB * σB = 1) (z : ℤ) (x : α) :
    σA ((pi σA σB ^ z) x) = (pi σA σB ^ (-z)) (σA x) := by
  have h : σA * pi σA σB ^ z * σA = pi σA σB ^ (-z) := by
    rw [zpow_neg, ← inv_zpow, ← conj_pi hA hB]
    have hA' : σA⁻¹ = σA := inv_eq_of_mul_eq_one_right hA
    conv_rhs => rw [show σA * pi σA σB * σA = σA * pi σA σB * σA⁻¹ by rw [hA']]
    rw [← MulAut.conj_apply, ← map_zpow, MulAut.conj_apply, hA']
  have hAA : σA (σA x) = x := by
    have := congrArg (fun g : Perm α => g x) hA
    simpa only [Perm.mul_apply, Perm.one_apply] using this
  rw [← h]
  simp only [Perm.mul_apply]
  rw [hAA]

/-- **`σ_A x` is not in the `π`-orbit of `x`.** -/
theorem sigmaA_not_sameCycle (hA : σA * σA = 1) (hB : σB * σB = 1) (fA : ∀ x, σA x ≠ x)
    (fB : ∀ x, σB x ≠ x) (x : α) : ¬ (pi σA σB).SameCycle x (σA x) := by
  rintro ⟨z, hz⟩
  -- `σ_A x = π^z x`; split by the parity of `z`.
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' z
  · -- `z = 2m`: `σ_A (π^m x) = π^m x`.
    apply fA ((pi σA σB ^ m) x)
    have e := sigmaA_zpow hA hB m x
    rw [e, ← hz]
    rw [← Perm.mul_apply, ← zpow_add]
    congr 1
    ring_nf
  · -- `z = 2m + 1`: `σ_B` fixes `σ_A (π^m x)`.
    apply fB (σA ((pi σA σB ^ m) x))
    have h1 : σA ((pi σA σB ^ m) x) = (pi σA σB ^ (1 + m)) x := by
      rw [sigmaA_zpow hA hB m x, ← hz, ← Perm.mul_apply, ← zpow_add]
      congr 2
      ring
    have h2 : (pi σA σB ^ (1 + m)) x = σB (σA ((pi σA σB ^ m) x)) := by
      rw [zpow_add, zpow_one, Perm.mul_apply]
      rfl
    rw [← h2, h1]

section Walk

variable [Finite α]

/-- The alternating walk has positive period. -/
theorem minimalPeriod_pos (x : α) : 0 < Function.minimalPeriod (pi σA σB) x :=
  Function.minimalPeriod_pos_of_mem_periodicPts
    ((Equiv.injective _).mem_periodicPts x)

omit [Finite α] in
/-- The walk permutation returns after its period. -/
theorem pow_period (x : α) :
    (pi σA σB ^ Function.minimalPeriod (pi σA σB) x) x = x := by
  rw [← Perm.iterate_eq_pow]
  exact Function.isPeriodicPt_minimalPeriod _ x

/-- An integer power of a permutation at `x` reduces modulo the minimal period of `x`. -/
theorem zpow_mod (x : α) (z : ℤ) :
    (pi σA σB ^ z) x = (pi σA σB ^ (z % (Function.minimalPeriod (pi σA σB) x : ℤ)).toNat) x := by
  set p := Function.minimalPeriod (pi σA σB) x
  have hp : (0 : ℤ) < p := by exact_mod_cast minimalPeriod_pos (σA := σA) (σB := σB) x
  have hq : ∀ q : ℤ, (pi σA σB ^ ((p : ℤ) * q)) x = x := by
    intro q
    rw [zpow_mul]
    have h1 : (pi σA σB ^ (p : ℤ)) x = x := by rw [zpow_natCast]; exact pow_period x
    exact Perm.zpow_apply_eq_self_of_apply_eq_self h1 q
  have hnn : 0 ≤ z % (p : ℤ) := Int.emod_nonneg z hp.ne'
  conv_lhs => rw [← Int.mul_ediv_add_emod z p, add_comm, zpow_add, Perm.mul_apply, hq]
  rw [← zpow_natCast, Int.toNat_of_nonneg hnn]

variable (σA σB) in
/-- The `t`-th position of the walk from `x`. -/
def walkAt (x : α) (t : ℕ) : α :=
  if t % 2 = 0 then (pi σA σB ^ (t / 2)) x else σA ((pi σA σB ^ (t / 2)) x)

variable (σA σB) in
/-- **The walk** along the alternating cycle of `x`. -/
def walk (x : α) : List α :=
  (List.range (2 * Function.minimalPeriod (pi σA σB) x)).map (walkAt σA σB x)

variable (σA σB) in
/-- Two points lie on one alternating cycle. -/
def InCycle (x y : α) : Prop := (pi σA σB).SameCycle x y ∨ (pi σA σB).SameCycle (σA x) y

variable (hA : σA * σA = 1) (hB : σB * σB = 1) (fA : ∀ x, σA x ≠ x) (fB : ∀ x, σB x ≠ x)
include hA hB

/-- A point lies on the walk from `x` exactly when it lies in the cycle of `x`. -/
theorem mem_walk_iff (x y : α) : y ∈ walk σA σB x ↔ InCycle σA σB x y := by
  set p := Function.minimalPeriod (pi σA σB) x
  have hp : 0 < p := minimalPeriod_pos x
  constructor
  · intro hy
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hy
    unfold walkAt
    split_ifs
    · exact Or.inl ⟨(t / 2 : ℕ), by rw [zpow_natCast]⟩
    · refine Or.inr ⟨-((t / 2 : ℕ) : ℤ), ?_⟩
      rw [← sigmaA_zpow hA hB, zpow_natCast]
  · rintro (⟨z, hz⟩ | ⟨z, hz⟩)
    · refine List.mem_map.mpr ⟨2 * (z % (p : ℤ)).toNat, List.mem_range.mpr ?_, ?_⟩
      · have : (z % (p : ℤ)).toNat < p := by
          have h1 := Int.emod_lt_of_pos z (by exact_mod_cast hp : (0 : ℤ) < p)
          omega
        omega
      · unfold walkAt
        simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
        rw [← zpow_mod, hz]
    · refine List.mem_map.mpr ⟨2 * ((-z) % (p : ℤ)).toNat + 1, List.mem_range.mpr ?_, ?_⟩
      · have : ((-z) % (p : ℤ)).toNat < p := by
          have h1 := Int.emod_lt_of_pos (-z) (by exact_mod_cast hp : (0 : ℤ) < p)
          omega
        omega
      · unfold walkAt
        have h2 : (2 * ((-z) % (p : ℤ)).toNat + 1) % 2 = 1 := by omega
        have h3 : (2 * ((-z) % (p : ℤ)).toNat + 1) / 2 = ((-z) % (p : ℤ)).toNat := by omega
        simp only [h2, h3, one_ne_zero, ↓reduceIte]
        rw [← zpow_mod, sigmaA_zpow hA hB, neg_neg, hz]

omit [Finite α] in
include fA fB in
/-- The walk from a point is duplicate-free. -/
theorem walk_nodup (x : α) : (walk σA σB x).Nodup := by
  set p := Function.minimalPeriod (pi σA σB) x
  have hinj : ∀ a b : ℕ, a < p → b < p → (pi σA σB ^ a) x = (pi σA σB ^ b) x → a = b := by
    intro a b ha hb h
    rw [← Perm.iterate_eq_pow, ← Perm.iterate_eq_pow] at h
    exact Function.iterate_injOn_Iio_minimalPeriod ha hb h
  have hcross : ∀ a b : ℕ, (pi σA σB ^ a) x ≠ σA ((pi σA σB ^ b) x) := by
    intro a b h
    apply sigmaA_not_sameCycle hA hB fA fB x
    refine ⟨(a : ℤ) + b, ?_⟩
    have e := sigmaA_zpow hA hB (b : ℤ) x
    rw [zpow_natCast] at e
    have e2 : (pi σA σB ^ (-(b : ℤ))) (σA x) = (pi σA σB ^ (a : ℤ)) x := by
      rw [← e, ← h, zpow_natCast]
    calc (pi σA σB ^ ((a : ℤ) + b)) x = (pi σA σB ^ (b : ℤ)) ((pi σA σB ^ (a : ℤ)) x) := by
          rw [← Perm.mul_apply, ← zpow_add, add_comm]
      _ = (pi σA σB ^ (b : ℤ)) ((pi σA σB ^ (-(b : ℤ))) (σA x)) := by rw [e2]
      _ = σA x := by rw [← Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Perm.one_apply]
  apply List.Nodup.map_on _ List.nodup_range
  intro t ht t' ht' h
  have ht1 := List.mem_range.mp ht
  have ht2 := List.mem_range.mp ht'
  unfold walkAt at h
  split_ifs at h with h1 h2 h2
  · have := hinj _ _ (by omega) (by omega) h
    omega
  · exact absurd h (hcross _ _)
  · exact absurd h.symm (hcross _ _)
  · have := hinj _ _ (by omega) (by omega) (σA.injective h)
    omega

omit [Finite α] hA hB in
/-- Even steps of the walk are powers of the walk permutation. -/
theorem walkAt_even (x : α) (j : ℕ) : walkAt σA σB x (2 * j) = (pi σA σB ^ j) x := by
  simp [walkAt]

omit [Finite α] hA hB in
/-- Odd steps of the walk apply the first matching. -/
theorem walkAt_odd (x : α) (j : ℕ) : walkAt σA σB x (2 * j + 1) = σA (walkAt σA σB x (2 * j)) := by
  rw [walkAt_even]
  unfold walkAt
  have h1 : (2 * j + 1) % 2 = 1 := by omega
  have h2 : (2 * j + 1) / 2 = j := by omega
  simp [h1, h2]

omit [Finite α] hA hB in
/-- Steps after odd steps apply the second matching. -/
theorem walkAt_succ_odd (x : α) (j : ℕ) :
    walkAt σA σB x (2 * j + 2) = σB (walkAt σA σB x (2 * j + 1)) := by
  rw [walkAt_odd, walkAt_even, show 2 * j + 2 = 2 * (j + 1) by ring, walkAt_even, pow_succ',
    Perm.mul_apply]
  rfl

omit hA hB in
/-- The walk closes after twice its period. -/
theorem walkAt_close (x : α) :
    σB (walkAt σA σB x (2 * Function.minimalPeriod (pi σA σB) x - 1)) = x := by
  have hp := minimalPeriod_pos (σA := σA) (σB := σB) x
  obtain ⟨n, hn⟩ : ∃ n, Function.minimalPeriod (pi σA σB) x = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hp).symm⟩
  rw [hn, show 2 * (n + 1) - 1 = 2 * n + 1 by omega, ← walkAt_succ_odd, show 2 * n + 2 = 2 * (n + 1) by ring,
    walkAt_even, ← hn]
  exact pow_period x

omit [Finite α] hA hB in
/-- The walk has length twice its period. -/
theorem length_walk (x : α) : (walk σA σB x).length = 2 * Function.minimalPeriod (pi σA σB) x := by
  simp [walk]

omit [Finite α] hA hB in
/-- The entries of the walk are its steps. -/
theorem walk_getElem (x : α) (t : ℕ) (ht : t < (walk σA σB x).length) :
    (walk σA σB x)[t] = walkAt σA σB x t := by
  simp [walk]

omit [Finite α] hA hB in
/-- Being in the same alternating cycle means being a power of the product applied to `x` or to its
    first partner. -/
theorem inCycle_iff (x y : α) :
    InCycle σA σB x y ↔ ∃ z : ℤ, y = (pi σA σB ^ z) x ∨ y = (pi σA σB ^ z) (σA x) := by
  unfold InCycle
  constructor
  · rintro (⟨z, hz⟩ | ⟨z, hz⟩)
    · exact ⟨z, Or.inl hz.symm⟩
    · exact ⟨z, Or.inr hz.symm⟩
  · rintro ⟨z, hz | hz⟩
    · exact Or.inl ⟨z, hz.symm⟩
    · exact Or.inr ⟨z, hz.symm⟩

omit [Finite α] hB in
/-- The first involution is an involution. -/
theorem sigmaA_sigmaA (x : α) : σA (σA x) = x := by
  have := congrArg (fun g : Perm α => g x) hA
  simpa only [Perm.mul_apply, Perm.one_apply] using this

omit [Finite α] in
/-- Being in the same alternating cycle is symmetric. -/
theorem inCycle_symm {x y : α} (h : InCycle σA σB x y) : InCycle σA σB y x := by
  rw [inCycle_iff] at h ⊢
  obtain ⟨z, hz | hz⟩ := h
  · refine ⟨-z, Or.inl ?_⟩
    rw [hz, ← Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Perm.one_apply]
  · refine ⟨z, Or.inr ?_⟩
    rw [hz, sigmaA_zpow hA hB, sigmaA_sigmaA hA, ← Perm.mul_apply, ← zpow_add, add_neg_cancel,
      zpow_zero, Perm.one_apply]

omit [Finite α] in
/-- Being in the same alternating cycle is transitive. -/
theorem inCycle_trans {x y w : α} (h : InCycle σA σB x y) (h' : InCycle σA σB y w) :
    InCycle σA σB x w := by
  rw [inCycle_iff] at h h' ⊢
  obtain ⟨z, hz | hz⟩ := h <;> obtain ⟨z', hz' | hz'⟩ := h'
  · exact ⟨z' + z, Or.inl (by rw [hz', hz, ← Perm.mul_apply, ← zpow_add])⟩
  · refine ⟨z' - z, Or.inr ?_⟩
    rw [hz', hz, sigmaA_zpow hA hB, ← Perm.mul_apply, ← zpow_add, sub_eq_add_neg]
  · exact ⟨z' + z, Or.inr (by rw [hz', hz, ← Perm.mul_apply, ← zpow_add])⟩
  · refine ⟨z' - z, Or.inl ?_⟩
    rw [hz', hz, sigmaA_zpow hA hB, sigmaA_sigmaA hA, ← Perm.mul_apply, ← zpow_add, sub_eq_add_neg]

end Walk

section Partition

variable {N : ℕ} {σA σB : Perm (Fin N)}

variable (σA σB) in
/-- The start of an alternating cycle: its least point. -/
def IsStart (x : Fin N) : Prop := ∀ y ∈ walk σA σB x, x ≤ y

instance (x : Fin N) : Decidable (IsStart σA σB x) := by unfold IsStart; infer_instance

variable (σA σB) in
/-- **All walks**, from the starts in increasing order. -/
def allWalks : List (Fin N) := ((List.finRange N).filter fun x => decide (IsStart σA σB x)).flatMap (walk σA σB)

variable (hA : σA * σA = 1) (hB : σB * σB = 1) (fA : ∀ x, σA x ≠ x) (fB : ∀ x, σB x ≠ x)
include hA hB fA fB

/-- The alternating walks together list every element once. -/
theorem allWalks_perm : (allWalks σA σB).Perm (List.finRange N) := by
  classical
  rw [List.perm_ext_iff_of_nodup _ (List.nodup_finRange N)]
  · intro y
    simp only [List.mem_finRange, iff_true]
    -- the least point of the cycle of `y`
    have hne : (walk σA σB y) ≠ [] := by
      intro h0
      have := (mem_walk_iff hA hB y y).mpr (Or.inl (Perm.SameCycle.refl _ _))
      rw [h0] at this
      simp at this
    set m := (walk σA σB y).minimum_of_length_pos (List.length_pos_of_ne_nil hne)
    have hm : m ∈ walk σA σB y := List.minimum_of_length_pos_mem _
    have hym : InCycle σA σB y m := (mem_walk_iff hA hB y m).mp hm
    refine List.mem_flatMap.mpr ⟨m, List.mem_filter.mpr ⟨List.mem_finRange m, ?_⟩, ?_⟩
    · simp only [decide_eq_true_eq]
      intro w hw
      have hmw := (mem_walk_iff hA hB m w).mp hw
      exact List.minimum_of_length_pos_le_of_mem ((mem_walk_iff hA hB y w).mpr
        (inCycle_trans hA hB hym hmw)) _
    · exact (mem_walk_iff hA hB m y).mpr (inCycle_symm hA hB hym)
  · unfold allWalks
    rw [List.nodup_flatMap]
    refine ⟨fun x _ => walk_nodup hA hB fA fB x, ?_⟩
    refine List.Pairwise.imp_of_mem ?_ ((List.nodup_finRange N).filter _)
    intro x x' hx hx' hne w hw hw'
    have sx := of_decide_eq_true (List.mem_filter.mp hx).2
    have sx' := of_decide_eq_true (List.mem_filter.mp hx').2
    have h1 := (mem_walk_iff hA hB x w).mp hw
    have h2 := (mem_walk_iff hA hB x' w).mp hw'
    have hxx' : InCycle σA σB x x' := inCycle_trans hA hB h1 (inCycle_symm hA hB h2)
    have l1 := sx x' ((mem_walk_iff hA hB x x').mpr hxx')
    have l2 := sx' x ((mem_walk_iff hA hB x' x).mpr (inCycle_symm hA hB hxx'))
    exact hne (le_antisymm l1 l2)

end Partition

end SymPlGH.Evaluation.Odd.Overlap.Walk
