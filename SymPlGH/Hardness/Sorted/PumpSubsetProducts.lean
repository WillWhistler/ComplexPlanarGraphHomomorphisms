module

public import SymPlGH.Structure.Lift.ProfileLevels
public import Mathlib.Data.Multiset.Powerset

/-!
# Recovering Ising parameters from power sums of subset products

Section 28 (all components have the same
parameters): relative to the Perron value the positive
eigenvalues of a block `J ⊗ ⊗ W(ρ_t)` are the subset products of
`τ_t = (1 - ρ_t) / (1 + ρ_t)`, and these determine the parameters.

* `count_eq_of_powerSums`: two finite multisets of positive reals whose
  weighted power sums agree at every positive exponent have proportional
  multiplicities (the largest-level argument of Theorem 20.2).
* `subsetProducts`, `subsetProducts_cons`, `sum_subsetProducts_pow`:
  the multiset of subset products, and `∏ (1 + τ^j) = ∑_S τ_S^j`.
* `eq_of_add_map_mul_eq`: cancellation of `A + τ A = B + τ B` at
  `0 < τ < 1`.
* `eq_of_subsetProducts_eq`: a multiset of numbers in `(0, 1)` is
  determined by its subset products. The text removes the least subset
  sum and its translate repeatedly; here the largest element is
  recovered as the largest subset product below the empty one and
  cancelled.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Channel

open Filter
open scoped BigOperators

/-! ### Power sums -/

/-- A sum over a multiset is the sum over a containing finset weighted by multiplicities. -/
theorem multiset_sum_map_eq_sum_count (s : Multiset ℝ) (S : Finset ℝ) (hS : s.toFinset ⊆ S)
    (f : ℝ → ℂ) : (s.map f).sum = ∑ L ∈ S, (s.count L : ℂ) * f L := by
  classical
  rw [Finset.sum_multiset_map_count, Finset.sum_subset hS]
  · exact Finset.sum_congr rfl fun L _ => by rw [nsmul_eq_mul]
  · intro L _ hL
    rw [Multiset.count_eq_zero.mpr (fun h => hL (Multiset.mem_toFinset.mpr h))]
    simp

/-- Weighted power sums of two multisets of positive reals that agree at
every positive exponent give proportional multiplicities. -/
theorem count_eq_of_powerSums (A B : Multiset ℝ) (hA : ∀ x ∈ A, 0 < x) (hB : ∀ x ∈ B, 0 < x)
    (α β : ℂ) (h : ∀ j : ℕ, 0 < j →
      α * (A.map fun x : ℝ => (x : ℂ) ^ j).sum = β * (B.map fun x : ℝ => (x : ℂ) ^ j).sum)
    (x : ℝ) : α * A.count x = β * B.count x := by
  classical
  let S := (A + B).toFinset
  have hAS : A.toFinset ⊆ S := fun y hy => Multiset.mem_toFinset.mpr
    (Multiset.mem_add.mpr (Or.inl (Multiset.mem_toFinset.mp hy)))
  have hBS : B.toFinset ⊆ S := fun y hy => Multiset.mem_toFinset.mpr
    (Multiset.mem_add.mpr (Or.inr (Multiset.mem_toFinset.mp hy)))
  have positive : ∀ L ∈ S, 0 < L := by
    intro L hL
    rcases Multiset.mem_add.mp (Multiset.mem_toFinset.mp hL) with h | h
    · exact hA L h
    · exact hB L h
  let a (L : ℝ) : ℂ := α * A.count L - β * B.count L
  have zero : ∀ L ∈ S, a L = 0 := by
    by_contra hne
    push Not at hne
    obtain ⟨L, hL, ha⟩ := hne
    obtain ⟨j, hj, hj'⟩ :=
      ((SymPlGH.Structure.eventually_levelSum_ne_zero S positive a ⟨L, hL, ha⟩).and (eventually_gt_atTop 0)).exists
    apply hj
    have hsum := h j hj'
    rw [multiset_sum_map_eq_sum_count A S hAS, multiset_sum_map_eq_sum_count B S hBS,
      Finset.mul_sum, Finset.mul_sum] at hsum
    simp only [a, sub_mul, Finset.sum_sub_distrib]
    rw [sub_eq_zero]
    convert hsum using 2 <;> ring
  by_cases hx : x ∈ S
  · exact sub_eq_zero.mp (zero x hx)
  · have cA : A.count x = 0 := Multiset.count_eq_zero.mpr fun h => hx
      (Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inl h)))
    have cB : B.count x = 0 := Multiset.count_eq_zero.mpr fun h => hx
      (Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inr h)))
    simp [cA, cB]

/-! ### Subset products -/

/-- The multiset of the products of the sub-multisets. -/
def subsetProducts (X : Multiset ℝ) : Multiset ℝ := X.powerset.map Multiset.prod

/-- The empty multiset has the single subset product one. -/
theorem subsetProducts_zero : subsetProducts 0 = {1} := by
  simp [subsetProducts]

/-- The subset products of `a :: X` are those of `X` together with `a` times those of `X`. -/
theorem subsetProducts_cons (a : ℝ) (X : Multiset ℝ) :
    subsetProducts (a ::ₘ X) = subsetProducts X + (subsetProducts X).map (a * ·) := by
  simp [subsetProducts, Multiset.powerset_cons, Multiset.map_map]

/-- A multiset of size `n` has `2 ^ n` subset products. -/
theorem card_subsetProducts (X : Multiset ℝ) :
    Multiset.card (subsetProducts X) = 2 ^ Multiset.card X := by
  simp [subsetProducts, Multiset.card_powerset]

/-- The subset products are exactly the products of submultisets. -/
theorem mem_subsetProducts {X : Multiset ℝ} {p : ℝ} :
    p ∈ subsetProducts X ↔ ∃ T ≤ X, T.prod = p := by
  simp [subsetProducts, Multiset.mem_powerset]

/-- `∏_t (1 + τ_t^j) = ∑_S τ_S^j`. -/
theorem sum_subsetProducts_pow (X : Multiset ℝ) (j : ℕ) :
    ((subsetProducts X).map fun p : ℝ => (p : ℂ) ^ j).sum =
      (X.map fun x : ℝ => 1 + (x : ℂ) ^ j).prod := by
  induction X using Multiset.induction with
  | empty => rw [subsetProducts_zero]; simp
  | cons a X ih =>
    rw [subsetProducts_cons, Multiset.map_add, Multiset.sum_add, Multiset.map_map,
      Multiset.map_cons, Multiset.prod_cons, ← ih]
    have : ((subsetProducts X).map ((fun p : ℝ => (p : ℂ) ^ j) ∘ (a * ·))).sum =
        (a : ℂ) ^ j * ((subsetProducts X).map fun p : ℝ => (p : ℂ) ^ j).sum := by
      rw [← Multiset.sum_map_mul_left]
      congr 1
      refine Multiset.map_congr rfl fun p _ => ?_
      simp [mul_pow]
    rw [this]
    ring

/-- For entries in `(0, 1]`, a product is at most each of its factors. -/
theorem prod_le_of_mem {T : Multiset ℝ} (h : ∀ x ∈ T, 0 < x ∧ x ≤ 1) {z : ℝ} (hz : z ∈ T) :
    T.prod ≤ z := by
  rw [← Multiset.cons_erase hz, Multiset.prod_cons]
  have unit : ∀ U : Multiset ℝ, (∀ x ∈ U, 0 < x ∧ x ≤ 1) → 0 ≤ U.prod ∧ U.prod ≤ 1 := by
    intro U
    induction U using Multiset.induction with
    | empty => intro _; simp
    | cons b U ih =>
      intro hU
      obtain ⟨h0, h1⟩ := ih fun x hx => hU x (Multiset.mem_cons_of_mem hx)
      obtain ⟨b0, b1⟩ := hU b (Multiset.mem_cons_self b U)
      rw [Multiset.prod_cons]
      exact ⟨mul_nonneg b0.le h0, by nlinarith⟩
  obtain ⟨hnn, hle⟩ := unit (T.erase z) fun x hx => h x (Multiset.mem_of_mem_erase hx)
  nlinarith [(h z hz).1]

/-- Cancellation: `A + τ A = B + τ B` with positive entries and
`0 < τ < 1` forces `A = B`. -/
theorem eq_of_add_map_mul_eq {τ : ℝ} (hτ : 0 < τ ∧ τ < 1) :
    ∀ (n : ℕ) (A B : Multiset ℝ), Multiset.card A = n → (∀ x ∈ A, 0 < x) → (∀ x ∈ B, 0 < x) →
      A + A.map (τ * ·) = B + B.map (τ * ·) → A = B := by
  intro n
  induction n with
  | zero =>
    intro A B hc _ _ h
    have hA : A = 0 := Multiset.card_eq_zero.mp hc
    subst hA
    have := congrArg Multiset.card h
    simp only [Multiset.map_zero, add_zero, Multiset.card_zero, Multiset.card_add,
      Multiset.card_map] at this
    exact (Multiset.card_eq_zero.mp (by omega)).symm
  | succ n ih =>
    intro A B hc hA hB h
    have Ane : A ≠ 0 := fun h0 => by simp [h0] at hc
    have Bne : B ≠ 0 := by
      intro h0
      subst h0
      have := congrArg Multiset.card h
      simp only [Multiset.map_zero, add_zero, Multiset.card_zero, Multiset.card_add,
        Multiset.card_map] at this
      omega
    obtain ⟨a, ha, amax⟩ := Multiset.exists_max_image id Ane
    obtain ⟨b, hb, bmax⟩ := Multiset.exists_max_image id Bne
    have bound {C : Multiset ℝ} (hC : ∀ x ∈ C, 0 < x) {c : ℝ} (cmax : ∀ z ∈ C, id z ≤ id c) :
        ∀ z ∈ C + C.map (τ * ·), z ≤ c := by
      intro z hz
      rcases Multiset.mem_add.mp hz with hz | hz
      · exact cmax z hz
      · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hz
        have := cmax y hy
        have := hC y hy
        simp only [id] at *
        nlinarith
    have ab : a ≤ b := bound hB bmax a (h ▸ Multiset.mem_add.mpr (Or.inl ha))
    have ba : b ≤ a := bound hA amax b (h.symm ▸ Multiset.mem_add.mpr (Or.inl hb))
    have eq : a = b := le_antisymm ab ba
    subst eq
    rw [← Multiset.cons_erase ha, ← Multiset.cons_erase hb] at h
    simp only [Multiset.map_cons, Multiset.cons_add, Multiset.add_cons] at h
    have h1 := (Multiset.cons_inj_right _).mp h
    have h2 := (Multiset.cons_inj_right _).mp h1
    have rest := ih (A.erase a) (B.erase a)
      (by rw [Multiset.card_erase_of_mem ha, hc]; rfl)
      (fun x hx => hA x (Multiset.mem_of_mem_erase hx))
      (fun x hx => hB x (Multiset.mem_of_mem_erase hx)) h2
    rw [← Multiset.cons_erase ha, ← Multiset.cons_erase hb, rest]

/-- A multiset of numbers in `(0, 1)` is determined by its subset
products. -/
theorem eq_of_subsetProducts_eq :
    ∀ (n : ℕ) (X Y : Multiset ℝ), Multiset.card X = n → (∀ x ∈ X, 0 < x ∧ x < 1) →
      (∀ y ∈ Y, 0 < y ∧ y < 1) → subsetProducts X = subsetProducts Y → X = Y := by
  intro n
  induction n with
  | zero =>
    intro X Y hc _ _ h
    have hX : X = 0 := Multiset.card_eq_zero.mp hc
    subst hX
    have := congrArg Multiset.card h
    rw [card_subsetProducts, card_subsetProducts, Multiset.card_zero, pow_zero] at this
    have : Multiset.card Y = 0 := by
      rcases Nat.eq_zero_or_pos (Multiset.card Y) with h0 | h0
      · exact h0
      · have := Nat.one_lt_two_pow (Nat.pos_iff_ne_zero.mp h0); omega
    exact (Multiset.card_eq_zero.mp this).symm
  | succ n ih =>
    intro X Y hc hX hY h
    have cards : Multiset.card X = Multiset.card Y := by
      have := congrArg Multiset.card h
      rw [card_subsetProducts, card_subsetProducts] at this
      exact Nat.pow_right_injective (le_refl 2) this
    have Xne : X ≠ 0 := fun h0 => by simp [h0] at hc
    have Yne : Y ≠ 0 := fun h0 => by rw [h0] at cards; simp [hc] at cards
    obtain ⟨a, ha, amax⟩ := Multiset.exists_max_image id Xne
    obtain ⟨b, hb, bmax⟩ := Multiset.exists_max_image id Yne
    -- a maximal element is a subset product below one, hence at most the other maximum
    have bound {Z : Multiset ℝ} (hZ : ∀ z ∈ Z, 0 < z ∧ z < 1) {c : ℝ}
        (cmax : ∀ z ∈ Z, id z ≤ id c) {p : ℝ} (hp : p ∈ subsetProducts Z) (hp1 : p < 1) :
        p ≤ c := by
      obtain ⟨T, hT, rfl⟩ := mem_subsetProducts.mp hp
      have Tne : T ≠ 0 := fun h0 => by simp [h0] at hp1
      obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero Tne
      have hzZ := Multiset.mem_of_le hT hz
      exact (prod_le_of_mem (fun x hx => ⟨(hZ x (Multiset.mem_of_le hT hx)).1,
        (hZ x (Multiset.mem_of_le hT hx)).2.le⟩) hz).trans (cmax z hzZ)
    have single (Z : Multiset ℝ) {z : ℝ} (hz : z ∈ Z) : z ∈ subsetProducts Z :=
      mem_subsetProducts.mpr ⟨{z}, Multiset.singleton_le.mpr hz, by simp⟩
    have ab : a ≤ b := bound hY bmax (h ▸ single X ha) (hX a ha).2
    have ba : b ≤ a := bound hX amax (h.symm ▸ single Y hb) (hY b hb).2
    have eq : a = b := le_antisymm ab ba
    subst eq
    rw [← Multiset.cons_erase ha, ← Multiset.cons_erase hb, subsetProducts_cons,
      subsetProducts_cons] at h
    have positive (Z : Multiset ℝ) (hZ : ∀ z ∈ Z, 0 < z ∧ z < 1) :
        ∀ p ∈ subsetProducts Z, 0 < p := by
      intro p hp
      obtain ⟨T, hT, rfl⟩ := mem_subsetProducts.mp hp
      exact Multiset.prod_pos fun x hx => (hZ x (Multiset.mem_of_le hT hx)).1
    have restX : ∀ x ∈ X.erase a, 0 < x ∧ x < 1 := fun x hx => hX x (Multiset.mem_of_mem_erase hx)
    have restY : ∀ y ∈ Y.erase a, 0 < y ∧ y < 1 := fun y hy => hY y (Multiset.mem_of_mem_erase hy)
    have same := eq_of_add_map_mul_eq (hX a ha) _ _ _ rfl (positive _ restX) (positive _ restY) h
    have rest := ih (X.erase a) (Y.erase a)
      (by rw [Multiset.card_erase_of_mem ha, hc]; rfl) restX restY same
    rw [← Multiset.cons_erase ha, ← Multiset.cons_erase hb, rest]

end SymPlGH.Hardness.Sorted.Channel
