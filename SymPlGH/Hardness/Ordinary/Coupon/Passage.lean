module

public import SymPlGH.Hardness.Ordinary.Coupon.Gadgets

/-!
# A tag crossing the end of an edge

Lemma 38.2 (the split) and Lemma 38.3 (where `γ_Y` crosses an
edge `e = uw`, one end is split by the odd passage).

Let `R` be a graded tensor on the word `[w, y, t]` whose penultimate mark `y`
is the free end of an edge (exponent one) whose hidden label enters only
through one character: `R(w ++ [y, t]) = γ_y U_{O(y)}(a_y, m) F(w, b_y, O(t))`,
with `m = M(w, b_y)` the current of the edge at `y` (the outer label of its
other end) and `t` a tag read through its outer label. Gluing the odd
passage `Q^o` (`GList.qoF`) to `[y, t]` moves the tag across the end of the
edge: the result lives on `[w, t', y']`, has the same form at `y'`, and its
tag is translated, `O(t') = m *_{O(y')} τ` (`passage`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Coupon

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary.NoPump
open scoped BigOperators ComplexConjugate

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  (C : SeparatedChart P L X)

/-- The constant of one passage. -/
def passageConst (C : SeparatedChart P L X) : ℂ :=
  (L.rowSize : ℂ) ^ 4 * ((C.h * C.s * 2 ^ C.e : ℕ) : ℂ) ^ 2 * ((C.s * 2 ^ C.e * C.h : ℕ) : ℂ) * C.h

/-- The passage constant is nonzero. -/
theorem passageConst_ne_zero : passageConst C ≠ 0 := by
  have hs := C.s_pos
  have hh := C.two_le_h
  have hr := L.rowSize_pos
  unfold passageConst
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ ?_)) ?_) ?_ <;>
    norm_cast <;> positivity

/-- The outer class of a labelled colour is its first coordinate. -/
theorem label_symm_outer (b : Fin C.h × Fin C.s × Cube C.e) (a : Fin C.h) :
    outer C (C.label.symm (b.1, b.2.1, b.2.2, a)) = b.1 := by simp [outer]

/-- The hidden label of a labelled colour is its last coordinate. -/
theorem label_symm_hid (b : Fin C.h × Fin C.s × Cube C.e) (a : Fin C.h) :
    hid C (C.label.symm (b.1, b.2.1, b.2.2, a)) = a := by simp [hid]

/-- The base of a labelled colour is its first three coordinates. -/
theorem label_symm_base (b : Fin C.h × Fin C.s × Cube C.e) (a : Fin C.h) :
    base C (C.label.symm (b.1, b.2.1, b.2.2, a)) = b := by simp [base]

/-- **The algebra of one passage**: the hidden sum at the glued end. -/
theorem passage_alg (m : Fin C.h × Fin C.s × Cube C.e → Fin C.h)
    (F : Fin C.h × Fin C.s × Cube C.e → Fin C.h → ℂ) (t y : Fin L.order) :
    (L.rowSize : ℂ) ^ 2 * ∑ c1, ∑ c2, (C.gauge c1 * C.U (outer C c1) (hid C c1) (m (base C c1)) *
        F (base C c1) (outer C c2)) * GList.qoF C [c2, c1, t, y] =
      passageConst C * C.gauge y * C.U (outer C y) (hid C y) (m (base C y)) *
        ∑ τ, if outer C t = C.mul (outer C y) (m (base C y)) τ then F (base C y) τ else 0 := by
  simp only [GList.qoF_eq]
  -- the inner sum is supported on one base
  have h1 : ∀ c1, ∑ c2, (C.gauge c1 * C.U (outer C c1) (hid C c1) (m (base C c1)) *
        F (base C c1) (outer C c2)) *
      (if base C c1 = base C y then
        ((L.rowSize : ℂ) ^ 2 * ((C.h * C.s * 2 ^ C.e : ℕ) : ℂ) ^ 2) * C.gauge c1 * C.gauge y *
          (C.U (outer C c1) (hid C c1) (outer C c2) * conj (C.U (outer C c1) (hid C y) (outer C c2)) *
            (C.U (outer C c1) (hid C y) (outer C t) * conj (C.U (outer C c1) (hid C c1) (outer C t))))
        else 0) =
      if base C c1 = base C y then
        ((C.s * 2 ^ C.e * C.h : ℕ) : ℂ) * ∑ τ, (C.gauge c1 * C.U (outer C c1) (hid C c1) (m (base C c1)) *
          F (base C c1) τ) *
          (((L.rowSize : ℂ) ^ 2 * ((C.h * C.s * 2 ^ C.e : ℕ) : ℂ) ^ 2) * C.gauge c1 * C.gauge y *
            (C.U (outer C c1) (hid C c1) τ * conj (C.U (outer C c1) (hid C y) τ) *
              (C.U (outer C c1) (hid C y) (outer C t) * conj (C.U (outer C c1) (hid C c1) (outer C t)))))
        else 0 := by
    intro c1
    split_ifs with hb
    · exact sum_outer_comp C (fun τ => (C.gauge c1 * C.U (outer C c1) (hid C c1) (m (base C c1)) *
          F (base C c1) τ) *
          (((L.rowSize : ℂ) ^ 2 * ((C.h * C.s * 2 ^ C.e : ℕ) : ℂ) ^ 2) * C.gauge c1 * C.gauge y *
            (C.U (outer C c1) (hid C c1) τ * conj (C.U (outer C c1) (hid C y) τ) *
              (C.U (outer C c1) (hid C y) (outer C t) * conj (C.U (outer C c1) (hid C c1) (outer C t))))))
    · simp
  simp only [h1]
  rw [sum_base_eq]
  simp only [label_symm_outer, label_symm_hid, label_symm_base]
  set b := base C y
  set i := b.1
  set l := outer C t
  set K0 : ℂ := (L.rowSize : ℂ) ^ 2 * ((C.h * C.s * 2 ^ C.e : ℕ) : ℂ) ^ 2
  set N1 : ℂ := ((C.s * 2 ^ C.e * C.h : ℕ) : ℂ)
  have hiy : outer C y = i := rfl
  rw [hiy]
  have e1 : ∀ a τ, (C.gauge (C.label.symm (i, b.2.1, b.2.2, a)) * C.U i a (m b) * F b τ) *
      (K0 * C.gauge (C.label.symm (i, b.2.1, b.2.2, a)) * C.gauge y *
        (C.U i a τ * conj (C.U i (hid C y) τ) * (C.U i (hid C y) l * conj (C.U i a l)))) =
      (K0 * C.gauge y * F b τ * (conj (C.U i (hid C y) τ) * C.U i (hid C y) l)) *
        (C.U i a (m b) * C.U i a τ * conj (C.U i a l)) := by
    intro a τ
    have hg := gauge_sq' C (C.label.symm (i, b.2.1, b.2.2, a))
    linear_combination ((K0 * C.gauge y * F b τ * (conj (C.U i (hid C y) τ) * C.U i (hid C y) l)) *
        (C.U i a (m b) * C.U i a τ * conj (C.U i a l))) * hg
  simp only [e1]
  have e2 : ∀ (X : Fin C.h → ℂ) (Y : Fin C.h → Fin C.h → ℂ),
      ∑ a, N1 * ∑ τ, X τ * Y a τ = N1 * ∑ τ, X τ * ∑ a, Y a τ := by
    intro X Y
    rw [← Finset.mul_sum, Finset.sum_comm]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.mul_sum]
  rw [e2]
  simp only [passage_sum]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  by_cases hτ : l = C.mul i (m b) τ
  · rw [iteT hτ, iteT hτ, hτ, u_shift]
    simp only [passageConst, K0, N1]
    push_cast
    ring
  · rw [iteF hτ, iteF hτ]
    ring

/-- Taking `|w| + k` entries of `w ++ v` gives `w` followed by `k` entries of `v`. -/
theorem take_len_add {α : Type} (w v : List α) (k : ℕ) :
    (w ++ v).take (w.length + k) = w ++ v.take k := by
  rw [List.take_append, Nat.add_sub_cancel_left, List.take_of_length_le (by omega)]

/-- Dropping `|w| + k` entries of `w ++ v` drops `k` entries of `v`. -/
theorem drop_len_add {α : Type} (w v : List α) (k : ℕ) :
    (w ++ v).drop (w.length + k) = v.drop k := by
  rw [List.drop_append, Nat.add_sub_cancel_left, List.drop_eq_nil_of_le (by omega), List.nil_append]

/-- The algebra of one passage for a sum of eigen terms. -/
theorem passage_alg_sum {ι : Type} [Fintype ι] (m : ι → Fin C.h × Fin C.s × Cube C.e → Fin C.h)
    (F : ι → Fin C.h × Fin C.s × Cube C.e → Fin C.h → ℂ) (t y : Fin L.order) :
    (L.rowSize : ℂ) ^ 2 * ∑ c1, ∑ c2, (∑ k, C.gauge c1 * C.U (outer C c1) (hid C c1) (m k (base C c1)) *
        F k (base C c1) (outer C c2)) * GList.qoF C [c2, c1, t, y] =
      passageConst C * C.gauge y * ∑ k, C.U (outer C y) (hid C y) (m k (base C y)) *
        ∑ τ, if outer C t = C.mul (outer C y) (m k (base C y)) τ then F k (base C y) τ else 0 := by
  have key : ∀ (f : Fin L.order → Fin L.order → ι → ℂ),
      ∑ c1, ∑ c2, ∑ k, f c1 c2 k = ∑ k, ∑ c1, ∑ c2, f c1 c2 k := by
    intro f
    calc ∑ c1, ∑ c2, ∑ k, f c1 c2 k = ∑ c1, ∑ k, ∑ c2, f c1 c2 k :=
          Finset.sum_congr rfl fun c1 _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  simp only [Finset.sum_mul]
  rw [key, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [passage_alg C (m k) (F k) t y]
  ring

/-- **One passage.** -/
theorem passage (hdiag : ∀ a, L.core a a = 1)
    (hO : (fun x : Fin 2 → Fin L.order => GList.oIndF C (x 0) (x 1)) ∈ ApproxEven P L 2)
    {n : ℕ} {ex : ℕ → ℕ} {R : List (Fin L.order) → ℂ} (hR : R ∈ GList P L (n + 2) ex)
    (hy : ex n % L.period = 1 % L.period) (ht : ex (n + 1) % L.period = 0)
    {ι : Type} [Fintype ι]
    (M : ι → List (Fin L.order) → Fin C.h × Fin C.s × Cube C.e → Fin C.h)
    (F : ι → List (Fin L.order) → Fin C.h × Fin C.s × Cube C.e → Fin C.h → ℂ)
    (hform : ∀ w y t, w.length = n → R (w ++ [y, t]) =
      ∑ k, C.gauge y * C.U (outer C y) (hid C y) (M k w (base C y)) * F k w (base C y) (outer C t)) :
    ∃ R' ∈ GList P L (n + 2) (fun j => if j < n then ex j else if j = n then 0 else 1),
      ∀ w t y, w.length = n → R' (w ++ [t, y]) = passageConst C * C.gauge y *
        ∑ k, C.U (outer C y) (hid C y) (M k w (base C y)) *
          ∑ τ, if outer C t = C.mul (outer C y) (M k w (base C y)) τ then F k w (base C y) τ else 0 := by
  have j1 := GList.juxt hR (GList.qoF_mem C hdiag hO)
  have hp := L.toPeriodicLift.two_le_period
  have j2 := GList.contract0 (m := n + 1) (k := 3) (GList.cast j1 (by omega)) (by simp [ht])
  have j3 := GList.contract0 (m := n) (k := 2) (GList.cast j2 (by omega)) (by
    simp [show ¬ (n + 1 + 2 < n + 2) by omega]
    rw [Nat.add_mod, hy, Nat.mod_eq_of_lt (show 1 < L.period by omega),
      Nat.mod_eq_of_lt (show L.period - 1 < L.period by omega)]
    rw [show 1 + (L.period - 1) = L.period by omega, Nat.mod_self])
  refine ⟨_, GList.congr_exp j3 fun j hj => ?_, fun w t y hw => ?_⟩
  · by_cases h1 : j < n
    · simp [h1, show j < n + 1 by omega, show j < n + 2 by omega]
    · by_cases h2 : j = n
      · subst h2; simp
      · have : j = n + 1 := by omega
        subst this
        simp [show ¬ (n + 1 + 2 ≤ n) by omega, show ¬ (n + 1 + 2 < n) by omega]
  · subst hw
    simp only [List.take_left, List.drop_left, take_len_add, drop_len_add, List.append_assoc,
      List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
      List.cons_append, List.nil_append]
    have hf : ∀ y t, R (w ++ [y, t]) = ∑ k, C.gauge y * C.U (outer C y) (hid C y) (M k w (base C y)) *
        F k w (base C y) (outer C t) := fun y t => hform w y t rfl
    simp only [hf]
    rw [← passage_alg_sum C (fun k => M k w) (fun k => F k w) t y, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x1 _ => ?_
    ring


/-- Rotating `u ++ v` by the length of `u` gives `v ++ u`. -/
alias rotate_append_len := SymPlGH.Hardness.Ordinary.Coupon.GList.rotate_len_append

/-- **One passage at any position**: the tag right after the free end `y`
of an edge is moved before it. -/
theorem passageAt (hdiag : ∀ a, L.core a a = 1)
    (hO : (fun x : Fin 2 → Fin L.order => GList.oIndF C (x 0) (x 1)) ∈ ApproxEven P L 2)
    {n1 n2 : ℕ} {ex : ℕ → ℕ} {R : List (Fin L.order) → ℂ} (hR : R ∈ GList P L (n1 + 2 + n2) ex)
    (hy : ex n1 % L.period = 1 % L.period) (ht : ex (n1 + 1) % L.period = 0)
    {ι : Type} [Fintype ι]
    (M : ι → List (Fin L.order) → List (Fin L.order) → Fin C.h × Fin C.s × Cube C.e → Fin C.h)
    (F : ι → List (Fin L.order) → List (Fin L.order) → Fin C.h × Fin C.s × Cube C.e → Fin C.h → ℂ)
    (hform : ∀ w1 w2 y t, w1.length = n1 → w2.length = n2 → R (w1 ++ [y, t] ++ w2) =
      ∑ k, C.gauge y * C.U (outer C y) (hid C y) (M k w1 w2 (base C y)) *
        F k w1 w2 (base C y) (outer C t)) :
    ∃ R' ∈ GList P L (n1 + 2 + n2)
        (fun j => if j < n1 then ex j else if j = n1 then 0 else if j = n1 + 1 then 1 else ex j),
      ∀ w1 w2 t y, w1.length = n1 → w2.length = n2 → R' (w1 ++ [t, y] ++ w2) =
        passageConst C * C.gauge y * ∑ k, C.U (outer C y) (hid C y) (M k w1 w2 (base C y)) *
          ∑ τ, if outer C t = C.mul (outer C y) (M k w1 w2 (base C y)) τ then
            F k w1 w2 (base C y) τ else 0 := by
  have hn : n1 + 2 + n2 = (n2 + n1) + 2 := by omega
  have R1 := GList.cast (GList.rotateBy hR (j := n2) (by omega)) hn
  obtain ⟨R2, hR2, hval⟩ := passage C hdiag hO R1 (n := n2 + n1)
    (by rw [show (n2 + n1 + (n1 + 2 + n2) - n2) = n1 + (n1 + 2 + n2) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show n1 < n1 + 2 + n2 by omega)]; exact hy)
    (by rw [show (n2 + n1 + 1 + (n1 + 2 + n2) - n2) = (n1 + 1) + (n1 + 2 + n2) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (show n1 + 1 < n1 + 2 + n2 by omega)]; exact ht)
    (fun k w => M k (w.drop n2) (w.take n2)) (fun k w => F k (w.drop n2) (w.take n2))
    (fun w y t hw => by
      have e : (w ++ [y, t]).rotate n2 = w.drop n2 ++ [y, t] ++ w.take n2 := by
        rw [List.rotate_eq_drop_append_take (by simp; omega),
          List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
      rw [e, hform _ _ y t (by simp; omega) (by simp; omega)])
  have R3 := GList.cast (GList.rotateBy hR2 (j := n1 + 2) (by omega)) (show n2 + n1 + 2 = n1 + 2 + n2 by omega)
  refine ⟨_, GList.congr_exp R3 fun j hj => ?_, fun w1 w2 t y h1 h2 => ?_⟩
  · congr 1
    have hN : ∀ a : ℕ, a < n1 + 2 + n2 → a % (n1 + 2 + n2) = a := fun a ha => Nat.mod_eq_of_lt ha
    have hN2 : ∀ a : ℕ, a < n1 + 2 + n2 → (a + (n1 + 2 + n2)) % (n1 + 2 + n2) = a := fun a ha => by
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt ha]
    rw [show n2 + n1 + 2 = n1 + 2 + n2 by omega]
    by_cases c1 : j < n1
    · rw [show j + (n1 + 2 + n2) - (n1 + 2) = j + n2 by omega, hN _ (by omega),
        show j + n2 + (n1 + 2 + n2) - n2 = j + (n1 + 2 + n2) by omega, hN2 _ (by omega)]
      simp [c1, show j + n2 < n2 + n1 by omega]
    · by_cases c2 : j = n1
      · subst c2
        rw [show j + (j + 2 + n2) - (j + 2) = n2 + j by omega, hN _ (by omega)]
        simp
      · by_cases c3 : j = n1 + 1
        · subst c3
          rw [show n1 + 1 + (n1 + 2 + n2) - (n1 + 2) = n2 + n1 + 1 by omega, hN _ (by omega)]
          simp
        · rw [show j + (n1 + 2 + n2) - (n1 + 2) = (j - (n1 + 2)) + (n1 + 2 + n2) by omega,
            hN2 _ (by omega),
            show j - (n1 + 2) + (n1 + 2 + n2) - n2 = j by omega, hN _ hj]
          simp [c1, c2, c3, show j - (n1 + 2) < n2 + n1 by omega]
  · have e : (w1 ++ [t, y] ++ w2).rotate (n1 + 2) = w2 ++ w1 ++ [t, y] := by
      have : (w1 ++ [t, y]).length = n1 + 2 := by simp [h1]
      rw [← this, rotate_append_len, List.append_assoc]
    rw [e, hval _ t y (by simp only [List.length_append, h1, h2])]
    have d1 : (w2 ++ w1).drop n2 = w1 := by rw [← h2, List.drop_left]
    have d2 : (w2 ++ w1).take n2 = w2 := by rw [← h2, List.take_left]
    rw [d1, d2]

end SymPlGH.Hardness.Ordinary.Coupon
