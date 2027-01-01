module

public import SymPlGH.Evaluation.Odd.Overlap.Coordinates.StabilizerCoset

/-!
# Coset support and quadratic phase of a stabiliser state

See Section 15.

Main statement: `exists_cosetQuadratic`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace StabCoset

open scoped BigOperators ComplexOrder

variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H] {v : H → ℂ}

/-- The zero shift with the trivial character stabilizes `v`. -/
theorem stab_zero : Stab v 0 1 := ⟨1, by simp, fun x => by simp⟩

/-- Stabilizing pairs of shifts and characters are closed under addition, multiplying the
    characters. -/
theorem stab_add {s s' : H} {χ χ' : AddChar H ℂ} (h : Stab v s χ) (h' : Stab v s' χ') :
    Stab v (s + s') (χ * χ') := by
  obtain ⟨c, hc, hx⟩ := h
  obtain ⟨c', hc', hx'⟩ := h'
  refine ⟨c * c' * χ s', ?_, fun x => ?_⟩
  · have := star_char_mul χ s'
    simp only [star_mul]
    linear_combination (star c' * c' * (star (χ s') * χ s')) * hc + (star (χ s') * χ s') * hc' +
      this
  · rw [← add_assoc, add_right_comm, hx (x + s'), hx' x, AddChar.mul_apply,
      AddChar.map_add_eq_mul]
    ring

/-- A stabiliser at `s` with character `χ` gives one at `-s` with character `χ⁻¹`. -/
theorem stab_neg {s : H} {χ : AddChar H ℂ} (h : Stab v s χ) : Stab v (-s) χ⁻¹ := by
  obtain ⟨c, hc, hx⟩ := h
  have c0 : c ≠ 0 := by rintro rfl; rw [mul_zero] at hc; exact zero_ne_one hc
  refine ⟨c⁻¹ * χ s, ?_, fun x => ?_⟩
  · rw [star_mul, star_inv₀]
    have := star_char_mul χ s
    rw [show star (χ s) * (star c)⁻¹ * (c⁻¹ * χ s) = (star (χ s) * χ s) * (star c * c)⁻¹ by
      rw [mul_inv]; ring, this, hc, inv_one, one_mul]
  · have e := hx (x + -s)
    rw [neg_add_cancel_right] at e
    rw [AddChar.inv_apply, e, AddChar.map_neg_eq_inv]
    have h2 : χ (x + -s) * χ s = χ x := by
      rw [← AddChar.map_add_eq_mul]; simp
    have n1 := char_ne_zero χ (x + -s)
    have n2 := char_ne_zero χ s
    rw [← h2]
    field_simp

/-- Two characters stabilizing `v` with the same shift differ by a character stabilizing with shift
    zero. -/
theorem stab_sub_zero {s : H} {χ φ : AddChar H ℂ} (h : Stab v s χ) (h' : Stab v s φ) :
    Stab v 0 (φ * χ⁻¹) := by
  have := stab_add h' (stab_neg h)
  rwa [add_neg_cancel] at this

/-- The shifts of the stabiliser. -/
def shifts (v : H → ℂ) : AddSubgroup H where
  carrier := {s | ∃ χ, Stab v s χ}
  zero_mem' := ⟨1, stab_zero⟩
  add_mem' := fun ⟨χ, h⟩ ⟨χ', h'⟩ => ⟨χ * χ', stab_add h h'⟩
  neg_mem' := fun ⟨χ, h⟩ => ⟨χ⁻¹, stab_neg h⟩

open Classical in
/-- The diagonal stabiliser characters. -/
def clocks (v : H → ℂ) : Finset (AddChar H ℂ) := Finset.univ.filter (Stab v 0)

/-- For nonzero `v`, a character stabilizing with zero shift is trivial on every stabilizing shift. -/
theorem clock_trivial (hv : v ≠ 0) {ψ : AddChar H ℂ} (hψ : Stab v 0 ψ) {s : H}
    (hs : s ∈ shifts v) : ψ s = 1 := by
  obtain ⟨d, -, hd⟩ := hψ
  obtain ⟨χ, c, hc, hx⟩ := hs
  obtain ⟨x₀, hx₀⟩ : ∃ x, v x ≠ 0 := by
    by_contra h; push Not at h; exact hv (funext h)
  have c0 : c ≠ 0 := by rintro rfl; rw [mul_zero] at hc; exact zero_ne_one hc
  have e1 := hd x₀
  rw [add_zero] at e1
  have hs0 : v (x₀ + s) ≠ 0 := by
    rw [hx x₀]; exact mul_ne_zero (mul_ne_zero c0 (char_ne_zero χ x₀)) hx₀
  have e2 := hd (x₀ + s)
  rw [add_zero] at e2
  have a1 : d * ψ x₀ = 1 := by
    have : v x₀ * 1 = v x₀ * (d * ψ x₀) := by rw [mul_one]; nth_rewrite 1 [e1]; ring
    exact (mul_left_cancel₀ hx₀ this).symm
  have a2 : d * ψ (x₀ + s) = 1 := by
    have : v (x₀ + s) * 1 = v (x₀ + s) * (d * ψ (x₀ + s)) := by
      rw [mul_one]; nth_rewrite 1 [e2]; ring
    exact (mul_left_cancel₀ hs0 this).symm
  rw [AddChar.map_add_eq_mul] at a2
  have d0 : d * ψ x₀ ≠ 0 := by rw [a1]; exact one_ne_zero
  calc ψ s = (d * ψ x₀) * ψ s := by rw [a1, one_mul]
    _ = d * (ψ x₀ * ψ s) := by ring
    _ = 1 := a2

open Classical in
/-- Each shift of the support has as many stabilisers as there are clocks. -/
theorem card_fiber {s : H} (hs : s ∈ shifts v) :
    (Finset.univ.filter (Stab v s)).card = (clocks v).card := by
  obtain ⟨χ, hχ⟩ := hs
  symm
  apply Finset.card_nbij' (fun ψ => ψ * χ) (fun φ => φ * χ⁻¹)
  · intro ψ hψ
    simp only [clocks, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hψ ⊢
    have := stab_add hψ hχ
    rwa [zero_add] at this
  · intro φ hφ
    simp only [clocks, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hφ ⊢
    exact stab_sub_zero hχ hφ
  · intro ψ _; simp
  · intro φ _; simp

open Classical in
/-- The number of stabilizing pairs is the number of shifts times the number of clocks. -/
theorem card_stab_eq :
    (Finset.univ.filter (fun p : H × AddChar H ℂ => Stab v p.1 p.2)).card =
      Fintype.card (shifts v) * (clocks v).card := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have : ∀ s : H, ∑ χ : AddChar H ℂ, (if Stab v s χ then 1 else 0) =
      if s ∈ shifts v then (clocks v).card else 0 := by
    intro s
    rw [← Finset.card_filter]
    split_ifs with hs
    · exact card_fiber hs
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro χ _ hχ
      exact hs ⟨χ, hχ⟩
  rw [Finset.sum_congr rfl fun s _ => this s, ← Finset.sum_filter, Finset.sum_const,
    smul_eq_mul, Fintype.card_subtype]

variable (hv : v ≠ 0) (hmod : ∀ s χ, ‖amp v s χ‖ = 0 ∨ ‖amp v s χ‖ = ‖nrm v‖)
include hv hmod

open Classical in
/-- **`|L| = |H|`.** -/
theorem card_stab :
    (Finset.univ.filter (fun p : H × AddChar H ℂ => Stab v p.1 p.2)).card = Fintype.card H := by
  have N0 := nrm_ne_zero hv
  have term : ∀ s χ, amp v s χ * star (amp v s χ) =
      if Stab v s χ then nrm v * nrm v else 0 := by
    intro s χ
    have sq : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
      rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    split_ifs with h
    · rw [sq, norm_amp_of_stab h, ← sq, star_nrm]
    · rcases hmod s χ with h0 | h1
      · rw [sq, h0]; simp
      · exact absurd (stab_of_norm hv h1) h
  have P := parseval (v := v)
  simp only [term] at P
  rw [← Fintype.sum_prod_type' (f := fun s χ => if Stab v s χ then nrm v * nrm v else 0),
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at P
  exact_mod_cast mul_right_cancel₀ (mul_ne_zero N0 N0) P

open Classical in
/-- **The diagonal characters are the annihilator of the shifts.** -/
theorem mem_clocks_of_trivial {φ : AddChar H ℂ} (hφ : ∀ j ∈ shifts v, φ j = 1) :
    Stab v 0 φ := by
  set J := shifts v
  set Kp := Finset.univ.filter (fun φ : AddChar H ℂ => ∀ j ∈ J, φ j = 1)
  have sub : clocks v ⊆ Kp := by
    intro ψ hψ
    simp only [clocks, Finset.mem_filter, Finset.mem_univ, true_and] at hψ
    simp only [Kp, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun j hj => clock_trivial hv hψ hj
  -- the annihilator injects into the characters of `H / J`
  let lift : AddChar H ℂ → AddChar (H ⧸ J) ℂ := fun φ =>
    if h : ∀ j ∈ J, φ j = 1 then
      { toFun := fun g => Quotient.liftOn' g φ (by
          intro x y rel
          have hr : -x + y ∈ J := QuotientAddGroup.leftRel_apply.mp rel
          change φ x = φ y
          have : y = x + (-x + y) := by abel
          rw [this, AddChar.map_add_eq_mul, h _ hr, mul_one])
        map_zero_eq_one' := φ.map_zero_eq_one
        map_add_eq_mul' := by
          intro g g'
          induction g using QuotientAddGroup.induction_on
          induction g' using QuotientAddGroup.induction_on
          exact φ.map_add_eq_mul _ _ }
    else 1
  have lift_apply : ∀ φ ∈ Kp, ∀ x : H, lift φ (x : H ⧸ J) = φ x := by
    intro φ hφ x
    simp only [Kp, Finset.mem_filter, Finset.mem_univ, true_and] at hφ
    simp only [lift]
    split_ifs
    rfl
  have cardKp : Kp.card ≤ Nat.card (H ⧸ J) := by
    have inj : Set.InjOn lift Kp := by
      intro φ hφ φ' hφ' e
      ext x
      rw [← lift_apply φ hφ x, ← lift_apply φ' hφ' x, e]
    have := Finset.card_le_card_of_injOn lift (fun _ _ => Finset.mem_univ _) inj
    rw [Finset.card_univ, Nat.card_eq_fintype_card (α := H ⧸ J)] at *
    rwa [AddChar.card_eq] at this
  have count := card_stab hv hmod
  rw [card_stab_eq] at count
  have quot := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup J
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card (α := J), ← count] at quot
  have posJ : 0 < Fintype.card J := Fintype.card_pos
  have le : Kp.card ≤ (clocks v).card := by
    have : Nat.card (H ⧸ J) = (clocks v).card := by
      apply Nat.eq_of_mul_eq_mul_right posJ
      rw [← quot, mul_comm]
    rw [← this]; exact cardKp
  have eq := Finset.eq_of_subset_of_card_le sub le
  have : φ ∈ Kp := by simp only [Kp, Finset.mem_filter, Finset.mem_univ, true_and]; exact hφ
  rw [← eq] at this
  simp only [clocks, Finset.mem_filter, Finset.mem_univ, true_and] at this
  exact this

/-- **The support is one coset of the shifts.** -/
theorem sub_mem_shifts {o x : H} (ho : v o ≠ 0) (hx : v x ≠ 0) : x - o ∈ shifts v := by
  by_contra hnot
  have ne : (QuotientAddGroup.mk (x - o) : H ⧸ shifts v) ≠ 0 := by
    rwa [Ne, QuotientAddGroup.eq_zero_iff]
  obtain ⟨ψ, hψ⟩ := AddChar.exists_apply_ne_zero.mpr ne
  let φ : AddChar H ℂ := ψ.compAddMonoidHom (QuotientAddGroup.mk' (shifts v))
  have triv : ∀ j ∈ shifts v, φ j = 1 := by
    intro j hj
    change ψ (QuotientAddGroup.mk' (shifts v) j) = 1
    rw [QuotientAddGroup.mk'_apply, (QuotientAddGroup.eq_zero_iff j).mpr hj,
      AddChar.map_zero_eq_one]
  obtain ⟨d, -, hd⟩ := mem_clocks_of_trivial hv hmod triv
  have e1 := hd o
  have e2 := hd x
  rw [add_zero] at e1 e2
  have a1 : d * φ o = 1 := by
    have : v o * 1 = v o * (d * φ o) := by rw [mul_one]; nth_rewrite 1 [e1]; ring
    exact (mul_left_cancel₀ ho this).symm
  have a2 : d * φ x = 1 := by
    have : v x * 1 = v x * (d * φ x) := by rw [mul_one]; nth_rewrite 1 [e2]; ring
    exact (mul_left_cancel₀ hx this).symm
  apply hψ
  change φ (x - o) = 1
  rw [AddChar.map_sub_eq_div]
  have d0 : d ≠ 0 := by rintro rfl; rw [zero_mul] at a1; exact zero_ne_one a1
  have : φ x = φ o := mul_left_cancel₀ d0 (a2.trans a1.symm)
  rw [this, div_self (char_ne_zero φ o)]

open Classical in
/-- **Coset support and quadratic phase** (Lemma 10.8). A nonzero `v` whose monomial expectations
all have modulus `0` or `‖v‖²` is supported on one coset `o + J`, with `v(o + j) = v(o) q(j)`,
`q(s + t) = q(s) q(t) b(s,t)` for a symmetric bicharacter `b` on `J`, and `q^M = 1` when `M` is
even and `(M/2) • H = 0`. -/
theorem exists_cosetQuadratic (M : ℕ) (hM2 : 2 ∣ M) (half : ∀ x : H, (M / 2) • x = 0) :
    ∃ (o : H) (J : AddSubgroup H) (q : H → ℂ), v o ≠ 0 ∧ q 0 = 1 ∧
      (∀ x, v x = if x - o ∈ J then v o * q (x - o) else 0) ∧
      (∀ j ∈ J, q j ^ M = 1) ∧
      ∃ b : H → H → ℂ, (∀ s ∈ J, ∀ t ∈ J, b s t = b t s) ∧
        (∀ s s' t, b (s + s') t = b s t * b s' t) ∧
        ∀ s ∈ J, ∀ t ∈ J, q (s + t) = q s * q t * b s t := by
  classical
  obtain ⟨o, ho⟩ : ∃ x, v x ≠ 0 := by
    by_contra h; push Not at h; exact hv (funext h)
  set J := shifts v
  have pick : ∀ t, ∃ χ : AddChar H ℂ, ∃ c : ℂ,
      t ∈ J → (star c * c = 1 ∧ ∀ x, v (x + t) = c * χ x * v x) := by
    intro t
    by_cases ht : t ∈ J
    · obtain ⟨χ, c, hc, hx⟩ := ht
      exact ⟨χ, c, fun _ => ⟨hc, hx⟩⟩
    · exact ⟨1, 1, fun h => absurd h ht⟩
  choose χt ct hct using pick
  have shift : ∀ t ∈ J, ∀ x, v (x + t) = ct t * χt t x * v x := fun t ht => (hct t ht).2
  have hc : ∀ t ∈ J, ct t ≠ 0 := fun t ht h0 => by
    have := (hct t ht).1; rw [h0, mul_zero] at this; exact zero_ne_one this
  have hχ : ∀ t, IsCharacter (fun x => χt t x) := fun t s s' => AddChar.map_add_eq_mul _ s s'
  have hχ0 : ∀ t x, χt t x ≠ 0 := fun t x => char_ne_zero _ x
  set q : H → ℂ := fun j => v (o + j) / v o
  have quad : ∀ s, ∀ t ∈ J, q (s + t) = q s * q t * χt t s := fun s t ht =>
    quadraticPhase_of_shifts J v ct (fun t x => χt t x) hχ shift ho ht
  refine ⟨o, J, q, ho, ?_, ?_, ?_, fun s t => χt t s, ?_, ?_, fun s _ t ht => quad s t ht⟩
  · simp only [q, add_zero, div_self ho]
  · intro x
    split_ifs with h
    · simp only [q]
      rw [add_sub_cancel, mul_div_cancel₀ _ ho]
    · by_contra hx
      exact h (sub_mem_shifts hv hmod ho hx)
  · intro j hj
    have iter : ∀ k : ℕ, q (k • j) = q j ^ k * χt j j ^ (∑ i ∈ Finset.range k, i) := by
      intro k
      induction k with
      | zero => simp [q, div_self ho]
      | succ k ih =>
        rw [succ_nsmul, quad _ j hj, ih, AddChar.map_nsmul_eq_pow, Finset.sum_range_succ,
          pow_succ, pow_add]
        ring
    obtain ⟨m, rfl⟩ := hM2
    have hm : (2 * m) / 2 = m := by omega
    have full : (2 * m) • j = 0 := by
      rw [mul_comm, mul_nsmul, ← hm, half j, nsmul_zero]
    have e := iter (2 * m)
    rw [full] at e
    have q0 : q 0 = 1 := by simp only [q, add_zero, div_self ho]
    rw [q0] at e
    have gauss : ∑ i ∈ Finset.range (2 * m), i = m * (2 * m - 1) := by
      have h := Finset.sum_range_id_mul_two (2 * m)
      apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 by norm_num)
      rw [h]
      ring
    have χm : χt j j ^ m = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, ← hm, half j, AddChar.map_zero_eq_one]
    rw [gauss, pow_mul (χt j j) m, χm, one_pow, mul_one] at e
    exact e.symm
  · intro s hs t ht
    exact polar_symm J v ct (fun t x => χt t x) hχ shift hc hχ0 ho hs ht
  · intro s s' t
    exact AddChar.map_add_eq_mul _ s s'

end StabCoset

end SymPlGH.Evaluation.Odd.Overlap
