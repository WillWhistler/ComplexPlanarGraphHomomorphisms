module

public import PlanarHom.FinitePermutationCycleCount

/-!
# First-return permutations and merging two cycles

Two facts about permutations of a finite set, used for edge deletion in a map.

* The first-return permutation of `σ` on the points satisfying `p` sends a point to the first later
  point of its `σ`-orbit that satisfies `p`. Its cycles are the `σ`-cycles that meet `p`, cut
  down to `p`.
* Composing `σ` with the transposition of two points in different cycles merges those two cycles
  and leaves every other cycle unchanged.
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

open Equiv PlanarHom.FinitePermutationCycles

variable {α : Type*} [Fintype α]

section Iterates

omit [Fintype α] in
/-- A permutation agreeing with `σ` on a `σ`-invariant set has the same iterates there. -/
theorem pow_apply_eq_of_agree (σ τ : Perm α) (T : α → Prop) (hT : ∀ u, T u → T (σ u))
    (hag : ∀ u, T u → τ u = σ u) (u : α) (hu : T u) (n : ℕ) :
    (τ ^ n) u = (σ ^ n) u ∧ T ((σ ^ n) u) := by
  induction n with
  | zero => exact ⟨rfl, hu⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨?_, ?_⟩
    · rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, h1, hag _ h2]
    · rw [pow_succ', Perm.mul_apply]; exact hT _ h2

/-- On a `σ`-invariant set where `τ` agrees with `σ`, the two permutations have the same cycles. -/
theorem sameCycle_iff_of_agree (σ τ : Perm α) (T : α → Prop) (hT : ∀ u, T u → T (σ u))
    (hag : ∀ u, T u → τ u = σ u) (u w : α) (hu : T u) :
    τ.SameCycle u w ↔ σ.SameCycle u w := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    rw [(pow_apply_eq_of_agree σ τ T hT hag u hu n).1] at hn
    exact ⟨n, by rw [zpow_natCast]; exact hn⟩
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    rw [← (pow_apply_eq_of_agree σ τ T hT hag u hu n).1] at hn
    exact ⟨n, by rw [zpow_natCast]; exact hn⟩

end Iterates

section FirstReturn

variable (σ : Perm α) (p : α → Prop) [DecidablePred p]

omit [DecidablePred p] in
theorem exists_return (x : α) (hx : p x) : ∃ k, p ((σ ^ (k + 1)) x) := by
  obtain ⟨i, hi, -, he⟩ := (Perm.SameCycle.refl σ x).exists_pow_eq''
  refine ⟨i - 1, ?_⟩
  rw [Nat.sub_add_cancel hi, he]
  exact hx

/-- The number of steps, minus one, after which the `σ`-orbit of `x` first returns to `p`. -/
def returnIndex (x : α) (hx : p x) : ℕ :=
  Nat.find (exists_return σ p x hx)

theorem returnIndex_spec (x : α) (hx : p x) : p ((σ ^ (returnIndex σ p x hx + 1)) x) :=
  Nat.find_spec (exists_return σ p x hx)

theorem not_of_lt_returnIndex (x : α) (hx : p x) {k : ℕ} (hk : k < returnIndex σ p x hx) :
    ¬ p ((σ ^ (k + 1)) x) :=
  Nat.find_min (exists_return σ p x hx) hk

theorem returnIndex_le (x : α) (hx : p x) {k : ℕ} (hk : p ((σ ^ (k + 1)) x)) :
    returnIndex σ p x hx ≤ k :=
  Nat.find_min' (exists_return σ p x hx) hk

/-- The first-return map, before it is shown to be a bijection. -/
def returnMap (x : {x // p x}) : {x // p x} :=
  ⟨(σ ^ (returnIndex σ p x.1 x.2 + 1)) x.1, returnIndex_spec σ p x.1 x.2⟩

theorem returnMap_injective : Function.Injective (returnMap σ p) := by
  intro x y hxy
  have h : (σ ^ (returnIndex σ p x.1 x.2 + 1)) x.1 = (σ ^ (returnIndex σ p y.1 y.2 + 1)) y.1 :=
    congrArg Subtype.val hxy
  -- reduce to the case `i ≤ j`
  have key : ∀ (x y : {x // p x}),
      (σ ^ (returnIndex σ p x.1 x.2 + 1)) x.1 = (σ ^ (returnIndex σ p y.1 y.2 + 1)) y.1 →
      returnIndex σ p x.1 x.2 ≤ returnIndex σ p y.1 y.2 → x = y := by
    intro x y h hle
    set i := returnIndex σ p x.1 x.2
    set j := returnIndex σ p y.1 y.2
    have hy : (σ ^ (j - i)) y.1 = x.1 := by
      have : (σ ^ (i + 1)) ((σ ^ (j - i)) y.1) = (σ ^ (i + 1)) x.1 := by
        rw [← Perm.mul_apply, ← pow_add, h]
        congr 2
        omega
      exact (σ ^ (i + 1)).injective this
    rcases Nat.eq_or_lt_of_le hle with heq | hlt
    · rw [heq, Nat.sub_self, pow_zero, Perm.one_apply] at hy
      exact Subtype.ext hy.symm
    · exfalso
      have hlt' : j - i - 1 < j := by omega
      apply not_of_lt_returnIndex σ p y.1 y.2 hlt'
      rw [show j - i - 1 + 1 = j - i by omega, hy]
      exact x.2
  rcases le_total (returnIndex σ p x.1 x.2) (returnIndex σ p y.1 y.2) with hle | hle
  · exact key x y h hle
  · exact (key y x h.symm hle).symm

/-- The first-return permutation of `σ` on the points satisfying `p`. -/
noncomputable def firstReturn : Perm {x // p x} :=
  Equiv.ofBijective (returnMap σ p) (Finite.injective_iff_bijective.mp (returnMap_injective σ p))

theorem firstReturn_apply (x : {x // p x}) :
    (firstReturn σ p x).1 = (σ ^ (returnIndex σ p x.1 x.2 + 1)) x.1 := rfl

theorem firstReturn_apply_of (x : {x // p x}) (h : p (σ x.1)) : (firstReturn σ p x).1 = σ x.1 := by
  have h0 : returnIndex σ p x.1 x.2 = 0 :=
    Nat.le_zero.mp (returnIndex_le σ p x.1 x.2 (k := 0) (by simpa using h))
  rw [firstReturn_apply, h0, zero_add, pow_one]

theorem sameCycle_firstReturn_apply (x : {x // p x}) : σ.SameCycle x.1 (firstReturn σ p x).1 := by
  rw [firstReturn_apply]
  exact Perm.sameCycle_pow_right.mpr (Perm.SameCycle.refl σ _)

/-- The cycles of the first-return permutation are those of `σ`, cut down to `p`. -/
theorem sameCycle_firstReturn_iff (x y : {x // p x}) :
    (firstReturn σ p).SameCycle x y ↔ σ.SameCycle x.1 y.1 := by
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction n with
    | zero => exact Perm.SameCycle.refl σ _
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      exact ih.trans (sameCycle_firstReturn_apply σ p _)
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    clear h
    induction n using Nat.strong_induction_on generalizing x with
    | _ n ih =>
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0
        rw [pow_zero, Perm.one_apply] at hn
        exact (Subtype.ext hn : x = y) ▸ Perm.SameCycle.refl _ x
      · set r := returnIndex σ p x.1 x.2
        have hr : r ≤ n - 1 := returnIndex_le σ p x.1 x.2 (k := n - 1)
          (by rw [Nat.sub_add_cancel hpos, hn]; exact y.2)
        have hstep : (σ ^ (n - (r + 1))) (firstReturn σ p x).1 = y.1 := by
          rw [firstReturn_apply, ← Perm.mul_apply, ← pow_add, show n - (r + 1) + (r + 1) =
              n by omega, hn]
        have := ih (n - (r + 1)) (by omega) (firstReturn σ p x) hstep
        exact (Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl _ x)).trans this

/-- Composing `σ` with a permutation that keeps `p`, fixes every other point and is applied
first, the first return from `x` is the first return of `σ` from the image of `x`. -/
theorem firstReturn_mul_apply (g : Perm α) (hg : ∀ y, ¬ p y → g y = y) (hgp : ∀ y, p y → p (g y))
    (x : {x // p x}) :
    firstReturn (σ * g) p x = firstReturn σ p ⟨g x.1, hgp _ x.2⟩ := by
  set r := returnIndex σ p (g x.1) (hgp _ x.2)
  have hit : ∀ k ≤ r, ((σ * g) ^ (k + 1)) x.1 = (σ ^ (k + 1)) (g x.1) := by
    intro k hk
    induction k with
    | zero => simp [Perm.mul_apply]
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply, ih (by omega), Perm.mul_apply]
      rw [hg _ (not_of_lt_returnIndex σ p (g x.1) (hgp _ x.2) (k := k) (by omega)),
          ← Perm.mul_apply,
        ← pow_succ']
  have hidx : returnIndex (σ * g) p x.1 x.2 = r := by
    apply le_antisymm
    · apply returnIndex_le
      rw [hit r le_rfl]
      exact returnIndex_spec σ p _ _
    · by_contra hlt
      push Not at hlt
      have h1 := returnIndex_spec (σ * g) p x.1 x.2
      rw [hit _ hlt.le] at h1
      exact not_of_lt_returnIndex σ p (g x.1) (hgp _ x.2) hlt h1
  apply Subtype.ext
  rw [firstReturn_apply, firstReturn_apply, hidx, hit r le_rfl]

/-- The first return is the first later point satisfying `p`. -/
theorem firstReturn_eq_of (x : {x // p x}) (k : ℕ) (hk : p ((σ ^ (k + 1)) x.1))
    (hmin : ∀ j < k, ¬ p ((σ ^ (j + 1)) x.1)) : (firstReturn σ p x).1 = (σ ^ (k + 1)) x.1 := by
  have hidx : returnIndex σ p x.1 x.2 = k := by
    apply le_antisymm (returnIndex_le σ p x.1 x.2 hk)
    by_contra hlt
    push Not at hlt
    exact hmin _ hlt (returnIndex_spec σ p x.1 x.2)
  rw [firstReturn_apply, hidx]

/-- Two permutations with the same iterates at `x` have the same first return from `x`. -/
theorem firstReturn_congr (τ : Perm α) (x : {x // p x}) (h : ∀ n : ℕ, (τ ^ n) x.1 = (σ ^ n) x.1) :
    firstReturn τ p x = firstReturn σ p x := by
  apply Subtype.ext
  rw [firstReturn_eq_of τ p x (returnIndex σ p x.1 x.2) (by rw [h]; exact returnIndex_spec σ p _ _)
    (fun j hj => by rw [h]; exact not_of_lt_returnIndex σ p _ _ hj), h, firstReturn_apply]

omit [Fintype α] [DecidablePred p] in
/-- Before the first return the orbit does not repeat. -/
theorem pow_apply_ne_of_lt_le (x : α) (hx : p x) (r : ℕ)
    (hr : ∀ j < r, ¬ p ((σ ^ (j + 1)) x)) {a b : ℕ} (hab : a < b) (hb : b ≤ r) :
    (σ ^ a) x ≠ (σ ^ b) x := by
  intro h
  have h' : (σ ^ a) ((σ ^ (b - a)) x) = (σ ^ a) x := by
    rw [← Perm.mul_apply, ← pow_add, show a + (b - a) = b by omega, h]
  have h'' := (σ ^ a).injective h'
  apply hr (b - a - 1) (by omega)
  rw [show b - a - 1 + 1 = b - a by omega, h'']
  exact hx

/-- The cycles of the first-return permutation correspond to the `σ`-cycles meeting `p`. -/
noncomputable def firstReturnCycleEquiv :
    Quotient (Perm.SameCycle.setoid (firstReturn σ p)) ≃
      {c : Quotient (Perm.SameCycle.setoid σ) // ∃ x, p x ∧ Quotient.mk _ x = c} := by
  refine Equiv.ofBijective
    (Quotient.lift (fun x : {x // p x} => (⟨Quotient.mk _ x.1, x.1, x.2, rfl⟩ :
      {c : Quotient (Perm.SameCycle.setoid σ) // ∃ x, p x ∧ Quotient.mk _ x = c}))
      (fun x y h => Subtype.ext (Quotient.sound ((sameCycle_firstReturn_iff σ p x y).mp h))))
          ⟨?_, ?_⟩
  · intro a b
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    intro h
    apply Quotient.sound
    exact (sameCycle_firstReturn_iff σ p _ _).mpr (Quotient.exact (congrArg Subtype.val h))
  · rintro ⟨c, x, hx, rfl⟩
    exact ⟨Quotient.mk _ ⟨x, hx⟩, rfl⟩

theorem count_firstReturn :
    count (firstReturn σ p) =
      Nat.card {c : Quotient (Perm.SameCycle.setoid σ) // ∃ x, p x ∧ Quotient.mk _ x = c} :=
  Nat.card_congr (firstReturnCycleEquiv σ p)

end FirstReturn

section Merge

variable [DecidableEq α] (σ : Perm α) (x y : α) (p : α → Prop)

omit [Fintype α] in
theorem swap_mul_apply_of_ne {u : α} (hx : u ≠ x) (hy : u ≠ y) : (σ * swap x y) u = σ u := by
  rw [Perm.mul_apply, swap_apply_of_ne_of_ne hx hy]

/-- After composing with the transposition, the whole `σ`-cycle of `y` lies in the cycle of `x`. -/
theorem sameCycle_mul_swap_of_sameCycle (hxy : ¬ σ.SameCycle x y) {w : α} (hw : σ.SameCycle y w) :
    (σ * swap x y).SameCycle x w := by
  set ψ := σ * swap x y
  have hstep : ∀ n : ℕ, ψ.SameCycle x ((σ ^ (n + 1)) y) := by
    intro n
    induction n with
    | zero =>
      have : ψ x = σ y := by simp [ψ, Perm.mul_apply]
      rw [zero_add, pow_one, ← this]
      exact Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl _ x)
    | succ n ih =>
      by_cases hy : (σ ^ (n + 1)) y = y
      · rw [pow_succ', Perm.mul_apply, hy]
        have : ψ x = σ y := by simp [ψ, Perm.mul_apply]
        rw [← this]
        exact Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl _ x)
      · have hx : (σ ^ (n + 1)) y ≠ x := by
          intro h
          exact hxy ⟨-((n + 1 : ℕ) : ℤ), by rw [← h, zpow_neg, zpow_natCast]; simp⟩
        rw [pow_succ', Perm.mul_apply, ← swap_mul_apply_of_ne σ x y hx hy]
        exact Perm.sameCycle_apply_right.mpr ih
  obtain ⟨i, hi, -, he⟩ := hw.exists_pow_eq''
  rw [← he, show i = (i - 1) + 1 by omega]
  exact hstep _

omit [Fintype α] in
theorem mul_swap_comm : σ * swap x y = σ * swap y x := by rw [swap_comm]

/-- The cycles of `σ * swap x y` for `x`, `y` in different cycles of `σ`: the cycles of `x` and
`y` merge and every other cycle stays. -/
theorem sameCycle_mul_swap_iff (hxy : ¬ σ.SameCycle x y) (u w : α) :
    (σ * swap x y).SameCycle u w ↔
      σ.SameCycle u w ∨ ((σ.SameCycle u x ∨ σ.SameCycle u y) ∧
          (σ.SameCycle w x ∨ σ.SameCycle w y)) := by
  set ψ := σ * swap x y
  have hyx : ¬ σ.SameCycle y x := fun h => hxy h.symm
  -- every point of the two cycles is in the cycle of `x` for `ψ`
  have hS : ∀ v, σ.SameCycle v x ∨ σ.SameCycle v y → ψ.SameCycle x v := by
    intro v hv
    rcases hv with hv | hv
    · have h1 : (σ * swap y x).SameCycle y v := sameCycle_mul_swap_of_sameCycle σ y x hyx hv.symm
      rw [← mul_swap_comm] at h1
      have h2 : ψ.SameCycle x y :=
        (sameCycle_mul_swap_of_sameCycle σ x y hxy (Perm.SameCycle.refl σ y))
      exact h2.trans h1
    · exact sameCycle_mul_swap_of_sameCycle σ x y hxy hv.symm
  -- outside the two cycles `ψ` agrees with `σ`
  let T : α → Prop := fun v => ¬ (σ.SameCycle v x ∨ σ.SameCycle v y)
  have hT : ∀ v, T v → T (σ v) := by
    intro v hv h
    apply hv
    rcases h with h | h
    · exact Or.inl (Perm.sameCycle_apply_left.mp h)
    · exact Or.inr (Perm.sameCycle_apply_left.mp h)
  have hag : ∀ v, T v → ψ v = σ v := by
    intro v hv
    apply swap_mul_apply_of_ne
    · rintro rfl; exact hv (Or.inl (Perm.SameCycle.refl _ _))
    · rintro rfl; exact hv (Or.inr (Perm.SameCycle.refl _ _))
  constructor
  · intro h
    by_cases hu : σ.SameCycle u x ∨ σ.SameCycle u y
    · by_cases hw : σ.SameCycle w x ∨ σ.SameCycle w y
      · exact Or.inr ⟨hu, hw⟩
      · -- `w` lies outside, so its `ψ`-cycle is its `σ`-cycle
        have := (sameCycle_iff_of_agree σ ψ T hT hag w u hw).mp h.symm
        exfalso; apply hw
        rcases hu with hu | hu
        · exact Or.inl (this.trans hu)
        · exact Or.inr (this.trans hu)
    · exact Or.inl ((sameCycle_iff_of_agree σ ψ T hT hag u w hu).mp h)
  · rintro (h | ⟨hu, hw⟩)
    · by_cases hu : σ.SameCycle u x ∨ σ.SameCycle u y
      · have hw : σ.SameCycle w x ∨ σ.SameCycle w y := by
          rcases hu with hu | hu
          · exact Or.inl (h.symm.trans hu)
          · exact Or.inr (h.symm.trans hu)
        exact (hS u hu).symm.trans (hS w hw)
      · exact (sameCycle_iff_of_agree σ ψ T hT hag u w hu).mpr h
    · exact (hS u hu).symm.trans (hS w hw)

/-- Removing a point `z` outside `p` from the cycle of `σ` (the permutation `swap z (σ z) * σ`
sends the predecessor of `z` to `σ z` and fixes `z`) does not change the first returns to `p`. -/
theorem firstReturn_swap_mul [DecidablePred p] (z : α) (hz : ¬ p z) (x : {x // p x}) :
    firstReturn (swap z (σ z) * σ) p x = firstReturn σ p x := by
  set τ := swap z (σ z) * σ with hτ
  have hτu : ∀ u, u ≠ z → σ u ≠ z → τ u = σ u := by
    intro u hu hσu
    rw [hτ, Perm.mul_apply, swap_apply_of_ne_of_ne hσu (fun h => hu (σ.injective h))]
  have hτz : ∀ u, σ u = z → τ u = σ z := by
    intro u hu
    rw [hτ, Perm.mul_apply, hu, swap_apply_left]
  set r := returnIndex σ p x.1 x.2
  have hr : ∀ j < r, ¬ p ((σ ^ (j + 1)) x.1) := fun j hj => not_of_lt_returnIndex σ p _ _ hj
  have hspec : p ((σ ^ (r + 1)) x.1) := returnIndex_spec σ p _ _
  have hD : ∀ {a b : ℕ}, a < b → b ≤ r → (σ ^ a) x.1 ≠ (σ ^ b) x.1 :=
    fun hab hb => pow_apply_ne_of_lt_le σ p x.1 x.2 r hr hab hb
  -- `σ ^ j x` differs from `z` at `j = 0` and `j = r + 1`
  have h0 : (σ ^ 0) x.1 ≠ z := by rw [pow_zero, Perm.one_apply]; rintro rfl; exact hz x.2
  have hlast : (σ ^ (r + 1)) x.1 ≠ z := by rintro h; rw [h] at hspec; exact hz hspec
  apply Subtype.ext
  by_cases hhit : ∃ i < r, (σ ^ (i + 1)) x.1 = z
  · obtain ⟨i, hi, hiz⟩ := hhit
    have hne : ∀ j ≤ r, j ≠ i + 1 → (σ ^ j) x.1 ≠ z := by
      intro j hj hji h
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · exact h0 h
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · exact hD hlt (by omega) (h.trans hiz.symm)
      · exact hD hgt hj (hiz.trans h.symm)
    have hlow : ∀ j ≤ i, (τ ^ j) x.1 = (σ ^ j) x.1 := by
      intro j hj
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [pow_succ', Perm.mul_apply, ih (by omega), pow_succ', Perm.mul_apply]
        apply hτu
        · exact hne j (by omega) (by omega)
        · rw [← Perm.mul_apply, ← pow_succ']; exact hne (j + 1) (by omega) (by omega)
    have hhigh : ∀ j, i + 1 ≤ j → j ≤ r → (τ ^ j) x.1 = (σ ^ (j + 1)) x.1 := by
      intro j hj1 hj2
      induction j with
      | zero => omega
      | succ j ih =>
        rcases Nat.eq_or_lt_of_le hj1 with heq | hlt
        · have hj : j = i := by omega
          subst hj
          rw [pow_succ', Perm.mul_apply, hlow j le_rfl, hτz _
              (by rw [← Perm.mul_apply, ← pow_succ']; exact hiz),
            ← hiz, ← Perm.mul_apply, ← pow_succ']
        · rw [pow_succ', Perm.mul_apply, ih (by omega) (by omega), hτu, ← Perm.mul_apply,
              ← pow_succ']
          · exact hne (j + 1) (by omega) (by omega)
          · rw [← Perm.mul_apply, ← pow_succ']
            rcases Nat.eq_or_lt_of_le hj2 with h2 | h2
            · rw [show j + 1 + 1 = r + 1 by omega]; exact hlast
            · exact hne (j + 1 + 1) (by omega) (by omega)
    have hrpos : 1 ≤ r := by omega
    rw [firstReturn_eq_of τ p x (r - 1) ?_ ?_, firstReturn_apply]
    · rw [show r - 1 + 1 = r by omega, hhigh r (by omega) le_rfl]
    · rw [show r - 1 + 1 = r by omega, hhigh r (by omega) le_rfl]; exact hspec
    · intro j hj
      by_cases hji : j + 1 ≤ i
      · rw [hlow (j + 1) hji]; exact hr j (by omega)
      · rw [hhigh (j + 1) (by omega) (by omega)]; exact hr (j + 1) (by omega)
  · push Not at hhit
    have hne : ∀ j ≤ r + 1, (σ ^ j) x.1 ≠ z := by
      intro j hj
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · exact h0
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · exact hlast
      · rw [show j = j - 1 + 1 by omega]; exact hhit (j - 1) (by omega)
    have hall : ∀ j ≤ r + 1, (τ ^ j) x.1 = (σ ^ j) x.1 := by
      intro j hj
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [pow_succ', Perm.mul_apply, ih (by omega), pow_succ', Perm.mul_apply]
        apply hτu
        · exact hne j (by omega)
        · rw [← Perm.mul_apply, ← pow_succ']; exact hne (j + 1) hj
    rw [firstReturn_eq_of τ p x r ?_ ?_, firstReturn_apply, hall (r + 1) le_rfl]
    · rw [hall (r + 1) le_rfl]; exact hspec
    · intro j hj
      rw [hall (j + 1) (by omega)]; exact hr j hj

/-- Merging two cycles lowers the number of cycles by one. -/
theorem count_mul_swap (hxy : ¬ σ.SameCycle x y) : count (σ * swap x y) + 1 = count σ := by
  classical
  set ψ := σ * swap x y
  let Qσ := Quotient (Perm.SameCycle.setoid σ)
  let Qψ := Quotient (Perm.SameCycle.setoid ψ)
  have hle : ∀ u w, σ.SameCycle u w → ψ.SameCycle u w := fun u w h =>
    (sameCycle_mul_swap_iff σ x y hxy u w).mpr (Or.inl h)
  let q : Qσ → Qψ := Quotient.map id hle
  let cy : Qσ := Quotient.mk _ y
  have hbij : Function.Bijective (fun c : {c : Qσ // c ≠ cy} => q c.1) := by
    constructor
    · rintro ⟨a, ha⟩ ⟨b, hb⟩ h
      induction a using Quotient.inductionOn with
      | h a =>
      induction b using Quotient.inductionOn with
      | h b =>
      apply Subtype.ext
      apply Quotient.sound
      have h' : ψ.SameCycle a b := Quotient.exact h
      rcases (sameCycle_mul_swap_iff σ x y hxy a b).mp h' with h'' | ⟨hu, hw⟩
      · exact h''
      · have ha' : ¬ σ.SameCycle a y := fun h => ha (Quotient.sound h)
        have hb' : ¬ σ.SameCycle b y := fun h => hb (Quotient.sound h)
        exact (hu.resolve_right ha').trans (hw.resolve_right hb').symm
    · intro c
      induction c using Quotient.inductionOn with
      | h u =>
      by_cases hu : σ.SameCycle u y
      · refine ⟨⟨Quotient.mk _ x, fun h => hxy (Quotient.exact h)⟩, ?_⟩
        apply Quotient.sound
        exact (sameCycle_mul_swap_iff σ x y hxy x u).mpr
          (Or.inr ⟨Or.inl (Perm.SameCycle.refl _ _), Or.inr hu⟩)
      · exact ⟨⟨Quotient.mk _ u, fun h => hu (Quotient.exact h)⟩, rfl⟩
  have e1 : Nat.card {c : Qσ // c ≠ cy} = count ψ :=
    Nat.card_congr (Equiv.ofBijective _ hbij)
  have e2 : Nat.card {c : Qσ // c ≠ cy} + 1 = Nat.card Qσ := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    simp only [ne_eq, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have : 0 < Fintype.card Qσ := Fintype.card_pos_iff.mpr ⟨cy⟩
    omega
  rw [← e1]
  exact e2

end Merge

end SymPlGH.Paper.Witnesses
