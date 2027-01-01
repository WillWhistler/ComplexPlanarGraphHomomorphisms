module

public import SymPlGH.Hardness.Ordinary.ResidualCodes
public import SymPlGH.Hardness.Ordinary.CompilerHidden
public import SymPlGH.Hardness.Ordinary.QuadPhase
public import SymPlGH.Hardness.Ordinary.Chart.Walsh
public import SymPlGH.Util.SharedFacts
public import SymPlGH.Hardness.Ordinary.MomentModulusApprox

@[expose] public section

attribute [local simp] Function.swap

/-!
# Correlations of the separated core over an outer class

Lemmas 37.1 and 38.2 (the even four-cycle `Q`, the chord of
the odd passage, the hidden sum of a split).

For colours `x = (i, p, x₂, a)` and `y = (i', p', y₂, a')` of the separated
chart and an outer label `k`:

* `oCorr`: `Σ_{c : O(c) = k} S(c, x) conj S(c, y) =
  h s 2^e γ_x γ_y [b_x = b_y] U_i(a, k) conj U_i(a', k)`, where `b` is the
  base `(i, p, x₂)` (Lemmas 37.1 and 38.2: column orthogonality of `U_k`, the Hadamard
  rows of `A_ik`, the characters of the cube, unimodular `α`);
* `core_of_base`: on one base the core is `γ_x γ_y` (the chord of Lemma 37.1);
* `passage_sum`: `Σ_a U_i(a, m) U_i(a, k) conj U_i(a, l) = h [l = m *_i k]`
  (the hidden sum of Lemma 38.2).
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Coupon

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary.NoPump SymPlGH.Hardness.Ordinary.Chart
open scoped BigOperators ComplexConjugate

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  (C : SeparatedChart P L X)

/-- An `if` with a true condition takes its first branch. -/
alias iteT := SymPlGH.Shared.if_true_of'

/-- An `if` with a false condition takes its second branch. -/
alias iteF := SymPlGH.Shared.if_false_of'

/-- Every gauge sign squares to one. -/
alias gauge_sq' := SymPlGH.Hardness.Ordinary.Moments.gauge_mul_self

/-- The outer label of a colour. -/
def outer (u : Fin L.order) : Fin C.h := (C.label u).1

/-- The base of a colour: outer, residual and active label. -/
def base (u : Fin L.order) : Fin C.h × Fin C.s × Cube C.e :=
  ((C.label u).1, (C.label u).2.1, (C.label u).2.2.1)

/-- The hidden label of a colour. -/
def hid (u : Fin L.order) : Fin C.h := (C.label u).2.2.2

/-- A sum over an outer fibre is a sum over residual, cube and hidden coordinates. -/
theorem sum_outer_fibre (g : Fin L.order → ℂ) (k : Fin C.h) :
    ∑ c ∈ Finset.univ.filter (fun c => outer C c = k), g c =
      ∑ r : Fin C.s, ∑ z : Cube C.e, ∑ d : Fin C.h, g (C.label.symm (k, r, z, d)) := by
  rw [Finset.sum_filter, ← C.label.symm.sum_comp]
  simp only [outer, Equiv.apply_symm_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k (fun j _ hj => by
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero
      fun a _ => ?_
    rw [ite_eq_right_iff]; intro h; exact absurd h hj) (by simp)]
  simp

/-- The sign of the permuted pairing is the Walsh character of the permuted point. -/
theorem neg_one_pow_permPairing {e : ℕ} (π : Equiv.Perm (Fin e)) (z x : Cube e) :
    ((-1 : ℂ) ^ (permPairing π z x).val) = walsh z (x ∘ π) := by
  rw [neg_one_pow_val]
  rfl

/-- **Characters of the cube** through a coordinate permutation. -/
theorem sum_permPairing {e : ℕ} (π : Equiv.Perm (Fin e)) (x y : Cube e) :
    ∑ z : Cube e, (-1 : ℂ) ^ (permPairing π z x).val * (-1 : ℂ) ^ (permPairing π z y).val =
      if x = y then (2 : ℂ) ^ e else 0 := by
  simp only [neg_one_pow_permPairing]
  simp_rw [← walsh_add_right]
  rw [sum_walsh_left]
  have : (x ∘ π + y ∘ π = 0) ↔ x = y := by
    constructor
    · intro h
      funext c
      have := congrFun h (π.symm c)
      simp only [Pi.add_apply, Function.comp_apply, Equiv.apply_symm_apply, Pi.zero_apply] at this
      exact (cube_add_eq_zero_iff (fun _ => x c) (fun _ => y c)).mp
        (funext fun _ => this) |> fun h => congrFun h ⟨0, by
          rcases Nat.eq_zero_or_pos e with he | he
          · exact absurd c.isLt (by omega)
          · exact he⟩
    · rintro rfl
      exact cube_add_self _
  by_cases h : x = y
  · rw [iteT (this.mpr h), iteT h]
  · rw [iteF (fun h' => h (this.mp h')), iteF h]

/-- Every endpoint phase has unit modulus. -/
theorem α_mul_conj (i j : Fin C.h) (z : Cube C.e) : C.α i j z * conj (C.α i j z) = 1 := by
  rw [mul_comm]; exact C.α_unimodular i j z

/-- Every character table entry has unit modulus. -/
theorem U_mul_conj (i a k : Fin C.h) : C.U i a k * conj (C.U i a k) = 1 := by
  rw [Complex.mul_conj, U_normSq]; simp

/-- A triple sum of a product of single-variable functions factors. -/
theorem sum3_mul {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (K : ℂ) (f : α → ℂ)
    (g : β → ℂ) (h : γ → ℂ) :
    ∑ a, ∑ b, ∑ c, K * f a * g b * h c = K * (∑ a, f a) * (∑ b, g b) * (∑ c, h c) := by
  calc ∑ a, ∑ b, ∑ c, K * f a * g b * h c = ∑ a, (K * f a) * ((∑ b, g b) * (∑ c, h c)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        ring
    _ = K * (∑ a, f a) * (∑ b, g b) * (∑ c, h c) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        ring

/-- Powers of `-1` are real. -/
theorem conj_neg_one_pow (n : ℕ) : conj ((-1 : ℂ) ^ n) = (-1) ^ n := by simp

/-- **The correlation over an outer class** (Lemmas 37.1 and 38.2). -/
theorem oCorr (x y : Fin L.order) (k : Fin C.h) :
    ∑ c ∈ Finset.univ.filter (fun c => outer C c = k), L.core c x * conj (L.core c y) =
      if base C x = base C y then
        ((C.h * C.s * 2 ^ C.e : ℕ) : ℂ) * C.gauge x * C.gauge y *
          (C.U (outer C x) (hid C x) k * conj (C.U (outer C x) (hid C y) k))
      else 0 := by
  rw [sum_outer_fibre]
  set i := (C.label x).1
  set i' := (C.label y).1
  set p := (C.label x).2.1
  set p' := (C.label y).2.1
  set x₂ := (C.label x).2.2.1
  set y₂ := (C.label y).2.2.1
  set a := (C.label x).2.2.2
  set a' := (C.label y).2.2.2
  set E : ℂ := C.α i k x₂ * conj (C.α i' k y₂) * (C.U i a k * conj (C.U i' a' k))
  have hterm : ∀ r z d, L.core (C.label.symm (k, r, z, d)) x * conj (L.core (C.label.symm (k, r, z, d)) y) =
      (C.gauge x * conj (C.gauge y) * E) * (C.A k i r p * conj (C.A k i' r p')) *
        (C.α k i z * conj (C.α k i' z) *
            ((-1 : ℂ) ^ (permPairing (C.perm k i) z x₂).val *
              conj ((-1 : ℂ) ^ (permPairing (C.perm k i') z y₂).val))) *
        (C.U k d i * conj (C.U k d i')) := by
    intro r z d
    rw [core_mul_conj C, sepTerm, sepTerm]
    simp only [Equiv.apply_symm_apply, map_mul, E]
    ring
  simp_rw [hterm]
  rw [sum3_mul, U_col]
  by_cases hi : i = i'
  · rw [iteT hi]
    have hA : ∑ r, C.A k i r p * conj (C.A k i' r p') = if p = p' then (C.s : ℂ) else 0 := by
      rw [← hi, C.A_transpose i k]
      simp only [Matrix.transpose_apply]
      exact a_rowC C i k p p'
    have hZ : ∑ z, C.α k i z * conj (C.α k i' z) *
        ((-1 : ℂ) ^ (permPairing (C.perm k i) z x₂).val *
          conj ((-1 : ℂ) ^ (permPairing (C.perm k i') z y₂).val)) =
        if x₂ = y₂ then (2 : ℂ) ^ C.e else 0 := by
      rw [← hi]
      simp_rw [α_mul_conj, one_mul, conj_neg_one_pow]
      exact sum_permPairing _ _ _
    rw [hA, hZ]
    by_cases hb : base C x = base C y
    · have hp : p = p' := congrArg (fun b => b.2.1) hb
      have hx : x₂ = y₂ := congrArg (fun b => b.2.2) hb
      rw [iteT hp, iteT hx, iteT hb]
      simp only [E, ← hi, ← hx, α_mul_conj, one_mul, gauge_conj, outer, hid]
      push_cast
      ring
    · have : ¬ (p = p' ∧ x₂ = y₂) := fun h => hb (by
        simp only [base, Prod.mk.injEq]; exact ⟨hi, h.1, h.2⟩)
      rw [iteF hb]
      by_cases hp : p = p'
      · rw [iteF (fun hx => this ⟨hp, hx⟩)]; ring
      · rw [iteF hp]; ring
  · rw [iteF hi, iteF (fun h : base C x = base C y => hi (by simpa [base] using congrArg Prod.fst h))]
    ring

/-- **The chord on one base** (Lemma 37.1): `S(x, y) = γ_x γ_y`. -/
theorem core_of_base {x y : Fin L.order} (h : base C x = base C y) :
    L.core x y = C.gauge x * C.gauge y := by
  have hs := C.separated x y
  have hi : (C.label y).1 = (C.label x).1 := (congrArg Prod.fst h).symm
  have hp : (C.label y).2.1 = (C.label x).2.1 := (congrArg (fun b => b.2.1) h).symm
  have hx : (C.label y).2.2.1 = (C.label x).2.2.1 := (congrArg (fun b => b.2.2) h).symm
  rw [hi, hp, hx, C.A_diag, C.perm_diag, C.U_one, C.U_one, C.α_diag] at hs
  have hsign : Complex.I ^ hamming (C.label x).2.2.1 * Complex.I ^ hamming (C.label x).2.2.1 *
      (-1) ^ (permPairing 1 (C.label x).2.2.1 (C.label x).2.2.1).val = 1 := by
    set z := (C.label x).2.2.1
    have hsum : permPairing 1 z z = (hamming z : ZMod 2) := by
      unfold permPairing hamming
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [Equiv.Perm.coe_one, id_eq]
      rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (z c) with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hsum, ZMod.val_natCast, ← neg_one_pow_eq_pow_mod_two, ← pow_add, ← two_mul, pow_mul,
      Complex.I_sq, ← pow_add, ← two_mul, pow_mul]
    norm_num
  have hg := gauge_sq' C x
  have hg' := gauge_sq' C y
  have : C.gauge x * C.gauge y * L.core x y = 1 := by rw [hs]; linear_combination hsign
  linear_combination (C.gauge x * C.gauge y) * this - L.core x y * C.gauge y * C.gauge y * hg -
    L.core x y * hg'

/-- **The hidden sum of a passage** (Lemma 38.2). -/
theorem passage_sum (i m k l : Fin C.h) :
    ∑ a, C.U i a m * C.U i a k * conj (C.U i a l) = if l = C.mul i m k then (C.h : ℂ) else 0 := by
  simp_rw [← C.U_mul]
  rw [U_col]
  by_cases h : C.mul i m k = l
  · rw [iteT h, iteT h.symm]
  · rw [iteF h, iteF (fun h' => h h'.symm)]

/-- A character shifted by a translation. -/
theorem u_shift (i a m k : Fin C.h) : conj (C.U i a k) * C.U i a (C.mul i m k) = C.U i a m := by
  rw [C.U_mul]
  have := U_mul_conj C i a k
  linear_combination C.U i a m * this

/-- Summing a function of the outer label over all colours. -/
theorem sum_outer_comp (g : Fin C.h → ℂ) :
    ∑ c : Fin L.order, g (outer C c) = ((C.s * 2 ^ C.e * C.h : ℕ) : ℂ) * ∑ i, g i := by
  rw [← C.label.symm.sum_comp]
  simp only [outer, Equiv.apply_symm_apply, Fintype.sum_prod_type, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Cube, ZMod.card]
  ring_nf
  simp

/-- Summing over the colours of one base. -/
theorem sum_base_eq (b : Fin C.h × Fin C.s × Cube C.e) (φ : Fin L.order → ℂ) :
    ∑ c, (if base C c = b then φ c else 0) = ∑ a, φ (C.label.symm (b.1, b.2.1, b.2.2, a)) := by
  rw [← C.label.symm.sum_comp]
  simp only [base, Equiv.apply_symm_apply, Fintype.sum_prod_type]
  obtain ⟨i, p, x⟩ := b
  rw [Finset.sum_eq_single i (fun j _ hj => Finset.sum_eq_zero fun p' _ => Finset.sum_eq_zero
    fun x' _ => Finset.sum_eq_zero fun a _ => by
      rw [iteF]; intro h; exact hj (congrArg Prod.fst h)) (by simp)]
  rw [Finset.sum_eq_single p (fun p' _ hp => Finset.sum_eq_zero
    fun x' _ => Finset.sum_eq_zero fun a _ => by
      rw [iteF]; intro h; exact hp (congrArg (fun t => t.2.1) h)) (by simp)]
  rw [Finset.sum_eq_single x (fun x' _ hx => Finset.sum_eq_zero fun a _ => by
      rw [iteF]; intro h; exact hx (congrArg (fun t => t.2.2) h)) (by simp)]
  simp

/-- The part of the core at a free end that does not involve its hidden
label. -/
def coreRest (x : Fin L.order) (b : Fin C.h × Fin C.s × Cube C.e) : ℂ :=
  C.gauge x * C.A (C.label x).1 b.1 (C.label x).2.1 b.2.1 * C.α (C.label x).1 b.1 (C.label x).2.2.1 *
    C.α b.1 (C.label x).1 b.2.2 * (-1) ^ (permPairing (C.perm (C.label x).1 b.1) (C.label x).2.2.1 b.2.2).val *
    C.U (C.label x).1 (C.label x).2.2.2 b.1

/-- **The hidden label of a free end enters through one character**:
`S(x, y) = γ_y U_{O(y)}(a_y, O(x)) · rest(x, b_y)`. -/
theorem core_eigen (x y : Fin L.order) :
    L.core x y = C.gauge y * C.U (outer C y) (hid C y) (outer C x) * coreRest C x (base C y) := by
  have hs := C.separated x y
  have gx := gauge_sq' C x
  have gy := gauge_sq' C y
  simp only [coreRest, outer, hid, base]
  linear_combination (C.gauge x * C.gauge y) * hs - L.core x y * C.gauge y * C.gauge y * gx -
    L.core x y * gy

end SymPlGH.Hardness.Ordinary.Coupon
