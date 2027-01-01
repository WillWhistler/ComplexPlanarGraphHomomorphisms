module

public import SymPlGH.Hardness.Sorted.CyclesRoot

/-!
# (Corollary 27.11): the labellings of the monomial `M_0^{m-1} M_1`

See Corollary 27.11. Start from the labelling `etaS g S` of an even
set `S` (the full group `G_g` on the links of `S`). A labelling of degree
`M_0^{m-1} M_1 = (m-1) e_S + e_{S △ C}` agrees with it off the cycle `C`
and differs from it by one bit `ι(a)` of `G_g` on each link `a` of `C`
(`deg_eq_nstar`). If its weight is nonzero, all these bits agree: at a
variable of the cycle by the parity of the labels, at a constraint by the
two-leg slice (`NormalFn.flip_eq`). Every flip of one bit of `G_g` around
the cycle has the same weight (`NormalFn.flip_same`, the two-leg slice is
a tied product).

* `bitInd`, `etaFlip`: the flip of the bit `i` on the links of `C`.
* `NormalFn.flip_eq`, `NormalFn.flip_same`.
* `deg_etaFlip`, `deg_eq_nstar`: the labellings of degree `nstar`.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles

open PlanarHom.Boolean (Cube)
open MvPolynomial
open scoped Classical symmDiff

variable {e : ℕ} {G : Type}

/-- The label with the single bit `i`. -/
def bitInd (i : Fin e) : Cube e := fun j => decide (j = i)

/-- Distinct bits give distinct bit indicators. -/
theorem bitInd_inj {i j : Fin e} (h : bitInd i = bitInd j) : i = j := by
  have := congrFun h i
  simpa [bitInd, eq_comm] using this

namespace NormalFn

variable {group : Fin e → G} {n : ℕ} {A : (Fin n → Cube e) → ℂ}

/-- **A flip on two legs must be the same flip** (two-leg slice). -/
theorem flip_eq (hA : NormalFn group n A) {α : Fin n → Cube e} (hα : ∀ k, IsConst group (α k))
    (hα0 : A α ≠ 0) {p q : Fin n} (hpq : p ≠ q) (c₁ c₂ : Cube e)
    (h : A (Function.update (Function.update α p (cadd (α p) c₁)) q (cadd (α q) c₂)) ≠ 0) :
    c₁ = c₂ := by
  obtain ⟨κ, w, -, -, hval⟩ := hA.two p q hpq α hα
  set D := cadd (fsum α) (cadd (α p) (α q))
  have h0 : α q = cadd (α p) D := by
    have := hval (α p) (α q)
    rw [Function.update_eq_self, Function.update_eq_self] at this
    rw [this] at hα0
    by_contra hne
    exact hα0 (by simp [hne])
  rw [hval] at h
  have h1 : cadd (α q) c₂ = cadd (cadd (α p) c₁) D := by
    by_contra hne
    exact h (by simp [hne])
  rw [h0] at h1
  funext j
  have := congrFun h1 j
  simp only [cadd_apply] at this
  revert this
  cases α p j <;> cases c₁ j <;> cases c₂ j <;> cases D j <;> simp

/-- **Flips of two bits of one group have the same value.** -/
theorem flip_same (hA : NormalFn group n A) {α : Fin n → Cube e} (hα : ∀ k, IsConst group (α k))
    {p q : Fin n} (hpq : p ≠ q) {i i' : Fin e} (hii : group i = group i') :
    A (Function.update (Function.update α p (cadd (α p) (bitInd i))) q (cadd (α q) (bitInd i))) =
      A (Function.update (Function.update α p (cadd (α p) (bitInd i'))) q
        (cadd (α q) (bitInd i'))) := by
  obtain ⟨κ, w, -, -, hval⟩ := hA.two p q hpq α hα
  rw [hval, hval]
  set D := cadd (fsum α) (cadd (α p) (α q))
  have hcond : ∀ c : Cube e, (cadd (α q) c = cadd (cadd (α p) c) D ↔ α q = cadd (α p) D) := by
    intro c
    constructor
    · intro h
      funext j
      have := congrFun h j
      simp only [cadd_apply] at this ⊢
      revert this
      cases α q j <;> cases α p j <;> cases c j <;> cases D j <;> simp
    · intro h
      rw [h]
      funext j
      simp only [cadd_apply]
      cases α p j <;> cases c j <;> cases D j <;> rfl
  by_cases hc : α q = cadd (α p) D
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ((hcond _).mpr hc)),
      ite_eq_left_of_eq_true _ _ (eq_true ((hcond _).mpr hc))]
    congr 1
    rw [← Equiv.prod_comp (Equiv.swap i i')]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hgrp : group (Equiv.swap i i' j) = group j := by
      by_cases h1 : j = i
      · rw [h1, Equiv.swap_apply_left, hii]
      by_cases h2 : j = i'
      · rw [h2, Equiv.swap_apply_right, hii]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hconst : α p (Equiv.swap i i' j) = α p j := hα p _ _ hgrp
    simp only [cadd_apply, bitInd, hgrp, hconst]
    congr 2
    by_cases h1 : j = i
    · subst h1; simp [Equiv.swap_apply_left, eq_comm]
    by_cases h2 : j = i'
    · subst h2; simp [Equiv.swap_apply_right, Ne.symm h1, eq_comm]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      simp [h1, h2]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hc ((hcond _).mp h)),
      ite_eq_right_of_eq_false _ _ (eq_false fun h => hc ((hcond _).mp h))]

end NormalFn

/-! ### Counting bits by group -/

/-- The number of ones of `x` in the group `h`. -/
def cnt (group : Fin e → G) (h : G) (x : Cube e) : ℕ :=
  (Finset.univ.filter fun j => group j = h ∧ x j = true).card

/-- The degree of a labelling at a link and group counts the bits of that group. -/
theorem deg_apply' (group : Fin e → G) {Lk : Type} [Fintype Lk] (η : Lk → Cube e) (a : Lk)
    (h : G) : deg group η (a, h) = cnt group h (η a) := deg_apply group η a h

/-- The zero label has no bits in any group. -/
theorem cnt_cube0 (group : Fin e → G) (h : G) : cnt group h (cube0 : Cube e) = 0 := by
  simp [cnt, cube0]

/-- The group indicator of `g` has `mult g` bits in `g` and none elsewhere. -/
theorem cnt_groupInd (group : Fin e → G) (g h : G) :
    cnt group h (groupInd group g) = if h = g then mult group g else 0 := by
  unfold cnt mult
  split_ifs with hh
  · subst hh; congr 1; ext j; simp [groupInd]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ ⟨h1, h2⟩
    simp only [groupInd, decide_eq_true_eq] at h2
    exact hh (h1.symm.trans h2)

/-- A bit indicator in group `g` has one bit in `g` and none elsewhere. -/
theorem cnt_bitInd (group : Fin e → G) {g : G} {i : Fin e} (hi : group i = g) (h : G) :
    cnt group h (bitInd i) = if h = g then 1 else 0 := by
  unfold cnt
  split_ifs with hh
  · subst hh
    rw [Finset.card_eq_one]
    exact ⟨i, by ext j; simp [bitInd]; intro hj; subst hj; exact hi⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ ⟨h1, h2⟩
    simp only [bitInd, decide_eq_true_eq] at h2
    subst h2
    exact hh (h1.symm.trans hi)

/-- Complementing the group `g` turns `k` ones of `G_g` into `m_g - k`. -/
theorem cnt_cadd_groupInd (group : Fin e → G) (g h : G) (x : Cube e) :
    cnt group h (cadd (groupInd group g) x) =
      if h = g then mult group g - cnt group g x else cnt group h x := by
  unfold cnt mult
  by_cases hh : h = g
  · subst hh
    simp only [eq_self_iff_true, ite_true]
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun j => group j = h)
      (fun j => x j = true)
    rw [Finset.filter_filter, Finset.filter_filter] at this
    rw [Finset.filter_congr (q := fun j => group j = h ∧ ¬ x j = true) fun j _ => by
      by_cases hj : group j = h <;> cases hx : x j <;> simp [groupInd, hj, hx]]
    omega
  · simp only [hh, ite_false]
    refine congrArg Finset.card (Finset.filter_congr fun j _ => ?_)
    by_cases hj : group j = h
    · have : ¬ group j = g := fun e' => hh (hj.symm.trans e')
      simp [groupInd, hj, this, hh]
    · simp [hj]

/-- A label with no bits in any group is zero. -/
theorem eq_cube0_of_cnt (group : Fin e → G) {x : Cube e} (h : ∀ h', cnt group h' x = 0) :
    x = cube0 := by
  funext j
  have := h (group j)
  rw [cnt, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at this
  simpa [cube0] using this (Finset.mem_univ j)

/-- A label with exactly the bit counts of the group indicator of `g` is that indicator. -/
theorem eq_groupInd_of_cnt (group : Fin e → G) {g : G} {x : Cube e}
    (h : ∀ h', cnt group h' x = if h' = g then mult group g else 0) : x = groupInd group g := by
  have hc : ∀ h', cnt group h' (cadd (groupInd group g) x) = 0 := by
    intro h'
    rw [cnt_cadd_groupInd]
    by_cases hh : h' = g
    · subst hh; simp [h]
    · simp [hh, h]
  have := eq_cube0_of_cnt group hc
  rw [← cadd_cancel_left (groupInd group g) x, this, cadd_cube0]

/-- A label with one bit in `g` and none elsewhere is a bit indicator in `g`. -/
theorem exists_bitInd_of_cnt (group : Fin e → G) {g : G} {x : Cube e}
    (h : ∀ h', cnt group h' x = if h' = g then 1 else 0) : ∃ i, group i = g ∧ x = bitInd i := by
  have h1 := h g
  rw [show (if g = g then 1 else 0) = 1 by simp, cnt, Finset.card_eq_one] at h1
  obtain ⟨i, hi⟩ := h1
  have hmem : i ∈ Finset.univ.filter fun j => group j = g ∧ x j = true := by rw [hi]; simp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  refine ⟨i, hmem.1, funext fun j => ?_⟩
  by_cases hj : j = i
  · subst hj; simp [bitInd, hmem.2]
  · simp only [bitInd, hj, decide_false]
    by_contra hxj
    simp only [Bool.not_eq_false] at hxj
    by_cases hg : group j = g
    · have : j ∈ Finset.univ.filter fun j => group j = g ∧ x j = true := by simp [hg, hxj]
      rw [hi] at this
      exact hj (Finset.mem_singleton.mp this)
    · have := h (group j)
      rw [show (if group j = g then 1 else 0) = 0 by simp [hg], cnt, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff] at this
      exact this (Finset.mem_univ j) ⟨rfl, hxj⟩

/-- A label with `mult g - 1` bits in `g` and none elsewhere is the group indicator with one bit
    flipped. -/
theorem exists_flip_of_cnt (group : Fin e → G) {g : G} {x : Cube e}
    (h : ∀ h', cnt group h' x = if h' = g then mult group g - 1 else 0) (hm : 0 < mult group g) :
    ∃ i, group i = g ∧ x = cadd (groupInd group g) (bitInd i) := by
  obtain ⟨i, hi, hx⟩ := exists_bitInd_of_cnt group (g := g) (x := cadd (groupInd group g) x)
      fun h' => by
    rw [cnt_cadd_groupInd]
    by_cases hh : h' = g
    · subst hh
      have hx := h h'
      simp only [eq_self_iff_true, ite_true] at hx ⊢
      rw [hx]
      omega
    · simp [hh, h]
  exact ⟨i, hi, by rw [← hx, cadd_cancel_left]⟩

/-! ### Flips around a cycle -/

variable {Lk Cn V : Type} [Fintype Lk] [Fintype Cn] [Fintype V]

/-- The flip of the bit `i` on the links of `C`. -/
def etaFlip (group : Fin e → G) (g : G) (S C : Finset Lk) (i : Fin e) : Lk → Cube e :=
  fun a => if a ∈ C then cadd (etaS group g S a) (bitInd i) else etaS group g S a

/-- At link `a` and group `h`, the exponent vector `nstar` is `(mult g - 1) [a ∈ S] + [a ∈ S ∆ C]`
    when `h = g`, and zero otherwise. -/
theorem nstar_apply (group : Fin e → G) (g : G) (S C : Finset Lk) (a : Lk) (h : G) :
    Net.nstar group g S C (a, h) = if h = g then
      (mult group g - 1) * (if a ∈ S then 1 else 0) + (if a ∈ S ∆ C then 1 else 0) else 0 := by
  simp only [Net.nstar, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, eS_apply]
  by_cases hh : h = g <;> by_cases ha : a ∈ S <;> by_cases hb : a ∈ S ∆ C <;> simp [hh, ha, hb]

/-- The flip of one bit of `G_g` around `C` has degree `M_0^{m-1} M_1`. -/
theorem deg_etaFlip (group : Fin e → G) {g : G} (hg : ∃ i, group i = g) (S C : Finset Lk)
    {i : Fin e} (hi : group i = g) :
    deg group (etaFlip group g S C i) = Net.nstar group g S C := by
  obtain ⟨j0, hj0⟩ := hg
  have hm : 0 < mult group g := Finset.card_pos.mpr ⟨j0, by simp [hj0]⟩
  ext ⟨a, h⟩
  rw [deg_apply', nstar_apply]
  simp only [etaFlip, etaS]
  by_cases haC : a ∈ C <;> by_cases haS : a ∈ S
  · have : a ∉ S ∆ C := by simp [Finset.mem_symmDiff, haS, haC]
    simp only [haC, haS, this, ↓reduceIte, mul_one, add_zero]
    rw [cnt_cadd_groupInd]
    by_cases hh : h = g <;> simp [hh, cnt_bitInd group hi]
  · have : a ∈ S ∆ C := by simp [Finset.mem_symmDiff, haS, haC]
    simp only [haC, haS, this, ↓reduceIte, mul_zero, zero_add, cube0_cadd]
    rw [cnt_bitInd group hi]
  · have : a ∈ S ∆ C := by simp [Finset.mem_symmDiff, haS, haC]
    simp only [haC, haS, this, ↓reduceIte, mul_one]
    rw [cnt_groupInd]
    by_cases hh : h = g
    · simp only [hh, ↓reduceIte, mult] at *; omega
    · simp [hh]
  · have : a ∉ S ∆ C := by simp [Finset.mem_symmDiff, haS, haC]
    simp [haC, haS, this, cnt_cube0]

/-- **The labellings of degree `M_0^{m-1} M_1`**: they agree with
`etaS g S` off `C` and differ from it by one bit of `G_g` on each link
of `C`. -/
theorem deg_eq_nstar (group : Fin e → G) {g : G} (hg : ∃ i, group i = g) {S C : Finset Lk}
    {η : Lk → Cube e} (h : deg group η = Net.nstar group g S C) :
    (∀ a, a ∉ C → η a = etaS group g S a) ∧
      ∀ a, a ∈ C → ∃ i, group i = g ∧ η a = cadd (etaS group g S a) (bitInd i) := by
  have hm : 0 < mult group g := Finset.card_pos.mpr
    (by obtain ⟨j, hj⟩ := hg; exact ⟨j, by simp [hj]⟩)
  have hc : ∀ a h', cnt group h' (η a) = Net.nstar group g S C (a, h') := fun a h' => by
    rw [← deg_apply', h]
  refine ⟨fun a haC => ?_, fun a haC => ?_⟩
  · by_cases haS : a ∈ S
    · have : a ∈ S ∆ C := by simp [Finset.mem_symmDiff, haS, haC]
      rw [show etaS group g S a = groupInd group g by simp [etaS, haS]]
      refine eq_groupInd_of_cnt group fun h' => ?_
      rw [hc, nstar_apply]
      simp only [haS, this, ↓reduceIte, mul_one]
      split_ifs <;> omega
    · have : a ∉ S ∆ C := by simp [Finset.mem_symmDiff, haS, haC]
      rw [show etaS group g S a = cube0 by simp [etaS, haS]]
      refine eq_cube0_of_cnt group fun h' => ?_
      rw [hc, nstar_apply]
      simp [haS, this]
  · by_cases haS : a ∈ S
    · have : a ∉ S ∆ C := by simp [Finset.mem_symmDiff, haS, haC]
      rw [show etaS group g S a = groupInd group g by simp [etaS, haS]]
      exact exists_flip_of_cnt group (fun h' => by
        rw [hc, nstar_apply]; simp only [haS, this, ↓reduceIte, mul_one, add_zero]) hm
    · have : a ∈ S ∆ C := by simp [Finset.mem_symmDiff, haS, haC]
      rw [show etaS group g S a = cube0 by simp [etaS, haS]]
      simp only [cube0_cadd]
      exact exists_bitInd_of_cnt group (fun h' => by
        rw [hc, nstar_apply]; simp [haS, this])

end SymPlGH.Hardness.Sorted.Cycles
