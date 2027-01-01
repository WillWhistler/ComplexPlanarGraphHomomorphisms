module

public import SymPlGH.Source.Permutation.PermutationSwapOrbit
public import SymPlGH.Source.NoncrossingChordWord

/-!
# Crossing chords on a cycle lose an orbit

See Section 38.

The permutation-level heart of the noncrossing contour. Let `c` be a permutation and `σ` an
involution. Right multiplication by `σ` is a product of `|supp σ| / 2` transpositions, each of
which changes the number of orbits by one, so
`orbitCount (c * σ) ≤ orbitCount c + |supp σ| / 2` (`orbitCount_mul_involution_le`).

If two chords `x ↦ σ x` and `y ↦ σ y` cross on one cycle of `c`, that is, `x, y, σ x, σ y`
occur in this order along the cycle, then after the first transposition `y` and `σ y` lie on
different cycles (`not_sameCycle_mul_swap_of_crossing`): the arc from just after `x` up to
`σ x` is invariant. So the second transposition joins two cycles and the bound is not
attained. Hence, when equality holds, the `σ`-moved points of every cycle of `c`, read along
the cycle from any starting point, form a noncrossing chord word
(`chordWordNoncrossing_of_orbitCount_eq`).
-/

@[expose] public section

namespace SymPlGH.Geometry

open SymPlGH.Source SymPlGH.Source.Permutation Equiv

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Peeling one transposition off an involution. -/
theorem involution_peel {σ : Perm α} (hσ : σ * σ = 1) {a : α} (ha : σ a ≠ a) :
    (swap a (σ a) * σ) * (swap a (σ a) * σ) = 1 ∧ σ = swap a (σ a) * (swap a (σ a) * σ) ∧
      (swap a (σ a) * σ).supportFinset.card + 2 = σ.supportFinset.card ∧
      ∀ z, z ≠ a → z ≠ σ a → (swap a (σ a) * σ) z = σ z := by
  have hinv : ∀ z, σ (σ z) = z := fun z => by
    have := congrArg (fun f : Perm α => f z) hσ; simpa using this
  have hsa : σ (σ a) = a := hinv a
  set σ' := swap a (σ a) * σ
  have hother : ∀ z, z ≠ a → z ≠ σ a → σ' z = σ z := by
    intro z hz hz'
    have h1 : σ z ≠ a := fun e => hz' (by rw [← e, hinv])
    have h2 : σ z ≠ σ a := fun e => hz (σ.injective e)
    simp only [σ', Perm.mul_apply]
    rw [swap_apply_of_ne_of_ne h1 h2]
  have hσ' : σ = swap a (σ a) * σ' := by
    simp [σ', ← mul_assoc, swap_mul_self]
  have hcomm : swap a (σ a) * σ = σ * swap a (σ a) := by
    apply Equiv.ext; intro z
    simp only [Perm.mul_apply]
    by_cases hz : z = a
    · subst hz; simp [swap_apply_left, swap_apply_right, hsa]
    by_cases hz' : z = σ a
    · subst hz'; simp [hsa, swap_apply_left, swap_apply_right]
    · have h1 : σ z ≠ a := fun e => hz' (by rw [← e, hinv])
      have h2 : σ z ≠ σ a := fun e => hz (σ.injective e)
      rw [swap_apply_of_ne_of_ne h1 h2, swap_apply_of_ne_of_ne hz hz']
  have hσ'inv : σ' * σ' = 1 := by
    simp only [σ']
    rw [mul_assoc, ← mul_assoc σ, ← hcomm, mul_assoc, hσ, mul_one, swap_mul_self]
  have hsupp : σ'.supportFinset.card + 2 = σ.supportFinset.card := by
    have hsub : σ'.supportFinset = σ.supportFinset \ {a, σ a} := by
      ext z
      by_cases hz : z = a
      · subst hz; simp [σ']
      by_cases hz' : z = σ a
      · subst hz'; simp [σ', hsa]
      simp only [Perm.mem_supportFinset_iff, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
        hother z hz hz']
      simp [hz, hz']
    have hin : ({a, σ a} : Finset α) ⊆ σ.supportFinset := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Perm.mem_supportFinset_iff.2 ha
      · exact Perm.mem_supportFinset_iff.2 (by rw [hsa]; exact ha.symm)
    rw [hsub, Finset.card_sdiff_of_subset hin, Finset.card_pair (Ne.symm ha)]
    have := Finset.card_le_card hin
    rw [Finset.card_pair (Ne.symm ha)] at this
    omega
  exact ⟨hσ'inv, hσ', hsupp, hother⟩

/-- **Each transposition adds at most one orbit.** -/
theorem orbitCount_mul_involution_le :
    ∀ (n : ℕ) (π σ : Perm α), σ * σ = 1 → σ.supportFinset.card = n →
      orbitCount (π * σ) ≤ orbitCount π + n / 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro π σ hσ hcard
  by_cases h0 : σ = 1
  · subst h0; simp
  obtain ⟨a, ha⟩ : ∃ a, σ a ≠ a := by
    by_contra h; push Not at h; exact h0 (Equiv.ext h)
  obtain ⟨hσ'inv, hσ', hsupp, -⟩ := involution_peel hσ ha
  have step := ih (n - 2) (by omega) (π * swap a (σ a)) _ hσ'inv (by omega)
  rw [hσ', ← mul_assoc]
  have hone := orbitCount_mul_swap (permutation := π) (Ne.symm ha)
  have : (n - 2) / 2 + 1 = n / 2 := by omega
  omega

/-- **Crossing chords separate.** Along a cycle of `c` through `r`, with the points
`c^t r` (`t < n`) distinct, if `i0 < i1 < i2 < i3 < n`, then after the transposition of the
points at `i0` and `i2` the points at `i1` and `i3` lie on different cycles: the arc of points
at `i0 < t ≤ i2` is invariant. -/
theorem not_sameCycle_mul_swap_of_crossing (c : Perm α) (r : α) {n i0 i1 i2 i3 : ℕ}
    (hinj : ∀ s t, s < n → t < n → (c ^ s) r = (c ^ t) r → s = t)
    (h01 : i0 < i1) (h12 : i1 < i2) (h23 : i2 < i3) (h3 : i3 < n) :
    ¬ (c * swap ((c ^ i0) r) ((c ^ i2) r)).SameCycle ((c ^ i1) r) ((c ^ i3) r) := by
  set π := c * swap ((c ^ i0) r) ((c ^ i2) r)
  let A : α → Prop := fun z => ∃ t, i0 < t ∧ t ≤ i2 ∧ z = (c ^ t) r
  have hstep : ∀ z, A z → A (π z) := by
    rintro z ⟨t, ht0, ht2, rfl⟩
    by_cases ht : t = i2
    · subst ht
      refine ⟨i0 + 1, by omega, by omega, ?_⟩
      simp only [π, Perm.mul_apply, swap_apply_right, pow_succ', Perm.mul_apply]
    · have hne0 : (c ^ t) r ≠ (c ^ i0) r := fun e => by
        have := hinj t i0 (by omega) (by omega) e; omega
      have hne2 : (c ^ t) r ≠ (c ^ i2) r := fun e => ht (hinj t i2 (by omega) (by omega) e)
      refine ⟨t + 1, by omega, by omega, ?_⟩
      simp only [π, Perm.mul_apply, swap_apply_of_ne_of_ne hne0 hne2, pow_succ', Perm.mul_apply]
  have hiter : ∀ k z, A z → A ((π ^ k) z) := by
    intro k
    induction k with
    | zero => intro z hz; simpa using hz
    | succ k ih => intro z hz; rw [pow_succ', Perm.mul_apply]; exact hstep _ (ih z hz)
  intro hsame
  obtain ⟨k, hk⟩ := hsame.exists_nat_pow_eq
  have hA := hiter k _ ⟨i1, h01, h12.le, rfl⟩
  rw [hk] at hA
  obtain ⟨t, -, ht2, he⟩ := hA
  have := hinj i3 t h3 (by omega) he
  omega

/-- **Noncrossing from the orbit count.** If right multiplication by the involution `σ` adds
the maximal number `|supp σ| / 2` of orbits to `c`, then along every cycle of `c`, read from
any point `r` for `n` distinct steps, the points moved by `σ` form a noncrossing chord word for
`σ`. -/
theorem chordWordNoncrossing_of_orbitCount_eq (c σ : Perm α) (hσ : σ * σ = 1)
    (hcount : orbitCount (c * σ) = orbitCount c + σ.supportFinset.card / 2) (r : α) (n : ℕ)
    (hinj : ∀ s t, s < n → t < n → (c ^ s) r = (c ^ t) r → s = t) :
    ChordWordNoncrossing σ
      (((List.range n).map fun t => (c ^ t) r).filter fun z => decide (σ z ≠ z)) := by
  intro a b hsub
  have hmoved : ∀ z ∈ [a, b, σ a, σ b], σ z ≠ z := fun z hz => by
    have := (List.mem_filter.1 (hsub.subset hz)).2
    simpa using this
  obtain ⟨l, hl, heq⟩ := List.sublist_map_iff.1 (hsub.trans List.filter_sublist)
  have hlen : l.length = 4 := by
    have := congrArg List.length heq; simp at this; omega
  rcases l with _ | ⟨i0, _ | ⟨i1, _ | ⟨i2, _ | ⟨i3, _ | ⟨i4, more⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at heq
  obtain ⟨ea, eb, eσa, eσb⟩ := heq
  have hpw := (List.pairwise_lt_range (n := n)).sublist hl
  simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp,
    List.not_mem_nil, IsEmpty.forall_iff, implies_true, List.Pairwise.nil,
    and_true] at hpw
  have hn : i3 < n := List.mem_range.1 (hl.subset (by simp))
  obtain ⟨⟨h01, h02, h03⟩, ⟨h12, h13⟩, h23⟩ := hpw
  have ha : σ a ≠ a := hmoved a (by simp)
  have hb : σ b ≠ b := hmoved b (by simp)
  obtain ⟨hinv1, hdec1, hcard1, hoth1⟩ := involution_peel hσ ha
  set σ1 := swap a (σ a) * σ
  have hba : b ≠ a := by
    rw [ea, eb]; intro e; have := hinj i1 i0 (by omega) (by omega) e; omega
  have hbσa : b ≠ σ a := by
    rw [eσa, eb]; intro e; have := hinj i1 i2 (by omega) (by omega) e; omega
  have hσ1b : σ1 b = σ b := hoth1 b hba hbσa
  obtain ⟨hinv2, hdec2, hcard2, -⟩ := involution_peel hinv1 (show σ1 b ≠ b by rw [hσ1b]; exact hb)
  set σ2 := swap b (σ1 b) * σ1
  have hsplit : c * σ = ((c * swap a (σ a)) * swap b (σ b)) * σ2 := by
    conv_lhs => rw [hdec1, hdec2, hσ1b]
    simp only [mul_assoc]
  have hcross : ¬ (c * swap a (σ a)).SameCycle b (σ b) := by
    rw [eσa, eσb, ea, eb]
    exact not_sameCycle_mul_swap_of_crossing c r hinj h01 h12 h23 hn
  have hjoin := orbitCount_mul_swap_of_not_sameCycle hcross
  have hfirst := orbitCount_mul_swap (permutation := c) (Ne.symm ha)
  have hrest := orbitCount_mul_involution_le _ ((c * swap a (σ a)) * swap b (σ b)) σ2 hinv2 rfl
  rw [← hsplit] at hrest
  omega

end SymPlGH.Geometry
