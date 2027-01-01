module

public import SymPlGH.Hardness.Ordinary.MomentNetworks
public import SymPlGH.Hardness.Ordinary.MomentBandDefs

/-!
# The band and the equal-current discs

Section 37, in chart labels.

The range `C'` of the band `S_G` consists, in a sector `(i, j)`, of the
matrices `[p = p'] A(x, y) v_j(a) conj v_j(b)` with `v_j = U_i(·, j)/√h`.
Its orthonormal basis `B_ν`, `ν = (i, j, x₀, y₀)` (`bandBasis`), is the
image of the code basis under the band. With `ψ_b = |i, p⟩ ⊗ d_b/√m ⊗ v_k`
(`readerVec`), the two code outputs are `t_b(ν) = √s ⟨ψ_b, B_ν ψ_b⟩`
(`bandCoeff`), and feeding `conj t_b` back to the band gives the disc
`Σ_ν conj t_b(ν) B_ν = s^{-1/2} I_s ⊗ m^{-1} d_b d_b^* ⊗ P_k` (`bandDisc`):
`Moments.band_output`. A unimodular entrywise phase on the band's output
basis (the extra chord `G(x, y)^ε` for odd moments) multiplies the disc by
the same phase (`band_output_phase`), and cancels in the theta graph
(`thetaNetwork_phase`).

The basis is orthonormal (`bandBasis_orthonormal`), so the band is an
isometry onto `C'` (`bandIsometry : BandIsometry C`). The channel
`E_C(Y) = (s/m) Σ_ν B_ν Y B_ν^*` of Lemma 36.1 is `bandChannel`, with its
closed form on colours `bandChannel_colour`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Moments

open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Chart
open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open scoped BigOperators ComplexConjugate

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  (C : SeparatedChart P L X)

/-- **The reader vector** `ψ_b = |i, p⟩ ⊗ d_b/√m ⊗ v_k`. -/
def readerVec (n : ℕ) (b : Cable C) (u : Fin L.order) : ℂ :=
  if (C.label u).1 = b.1 ∧ (C.label u).2.1 = b.2.1 then
    cab C n b (C.label u).2.2.1 / (Real.sqrt ((2 : ℝ) ^ C.e) : ℂ) * curVec C b.1 b.2.2 (C.label u).2.2.2
  else 0

/-- The current vectors are orthonormal. -/
theorem sum_curVec (i j k : Fin C.h) :
    ∑ a, conj (curVec C i j a) * curVec C i k a = if j = k then 1 else 0 := by
  have hh := h_ne_zero C
  have hpos : (0 : ℝ) < C.h := by have := C.two_le_h; exact_mod_cast (by omega : 0 < C.h)
  have hsq : ((Real.sqrt C.h : ℝ) : ℂ) * (Real.sqrt C.h : ℂ) = C.h := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]; simp
  have hne : ((Real.sqrt C.h : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  have e : ∀ a, conj (curVec C i j a) * curVec C i k a =
      (conj (C.U i a j) * C.U i a k) / (C.h : ℂ) := by
    intro a
    simp only [curVec, map_div₀, Complex.conj_ofReal]
    rw [← hsq]; field_simp
  rw [Finset.sum_congr rfl fun a _ => e a, ← Finset.sum_div, U_col_orth]
  split_ifs <;> simp [hh]

/-- A unimodular entrywise phase on both discs cancels in the theta graph. -/
theorem thetaNetwork_phase (n : ℕ) (α β : Cable C) (φ : Fin L.order → Fin L.order → ℂ)
    (hφ : ∀ u v, conj (φ u v) * φ u v = 1) :
    ∑ u, ∑ v, (X u v : ℂ) * ((bandDisc C n α v u * φ v u) * conj (bandDisc C n β v u * φ v u)) =
      thetaNetwork C n α β := by
  unfold thetaNetwork
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [map_mul]
  linear_combination (X u v : ℂ) * bandDisc C n α v u * conj (bandDisc C n β v u) * hφ v u

/-- A fourfold sum may be taken with the last two indices outermost. -/
theorem sum4_swap {α β : Type} [Fintype α] [Fintype β] (f : α → α → β → β → ℂ) :
    ∑ u, ∑ v, ∑ ν, ∑ ν', f u v ν ν' = ∑ ν, ∑ ν', ∑ u, ∑ v, f u v ν ν' := by
  calc ∑ u, ∑ v, ∑ ν, ∑ ν', f u v ν ν' = ∑ u, ∑ ν, ∑ v, ∑ ν', f u v ν ν' :=
        Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ ν, ∑ u, ∑ v, ∑ ν', f u v ν ν' := Finset.sum_comm
    _ = ∑ ν, ∑ u, ∑ ν', ∑ v, f u v ν ν' :=
        Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ ν, ∑ ν', ∑ u, ∑ v, f u v ν ν' := Finset.sum_congr rfl fun ν _ => Finset.sum_comm

/-- **The channel of the band** `E_C(Y) = (s/m) Σ_ν B_ν Y B_ν^*` (Lemma 36.1;
Section 37: the sum of `B_ν Y B_ν^*` is `(m/s) E_C(Y)`). -/
def bandChannel (Y : Matrix (Fin L.order) (Fin L.order) ℂ) (u v : Fin L.order) : ℂ :=
  (C.s : ℂ) / (2 : ℂ) ^ C.e *
    ∑ ν, ∑ w, ∑ z, bandBasis C ν u w * Y w z * conj (bandBasis C ν v z)

/-- The channel of the band in closed form: on colours of one outer label `i`
and one active label it is
`m⁻¹ Σ_j v_j(a) conj v_j(a') Σ_{y, c, c'} conj v_j(c) v_j(c') Y((i, p, y, c), (i, p', y, c'))`,
and zero elsewhere. -/
theorem bandChannel_colour (Y : Matrix (Fin L.order) (Fin L.order) ℂ)
    (i : Fin C.h) (p : Fin C.s) (x : Cube C.e) (a : Fin C.h)
    (i' : Fin C.h) (p' : Fin C.s) (x' : Cube C.e) (a' : Fin C.h) :
    bandChannel C Y (colour C i p x a) (colour C i' p' x' a') =
      if i = i' ∧ x = x' then
        ((2 : ℂ) ^ C.e)⁻¹ * ∑ j, ∑ y, ∑ c, ∑ c',
          curVec C i j a * conj (curVec C i j a') * (conj (curVec C i j c) * curVec C i j c') *
            Y (colour C i p y c) (colour C i p' y c')
      else 0 := by
  have hrow : ∀ (ν : BandIndex C) (G : Fin L.order → ℂ),
      ∑ w, bandBasis C ν (colour C i p x a) w * G w =
        if i = ν.1 ∧ x = ν.2.2.1 then ((Real.sqrt C.s : ℂ))⁻¹ * curVec C ν.1 ν.2.1 a *
          ∑ c, conj (curVec C ν.1 ν.2.1 c) * G (colour C ν.1 p ν.2.2.2 c) else 0 := by
    intro ν G
    rw [sum_label C]
    simp only [bandBasis, label_colour]
    by_cases h : i = ν.1 ∧ x = ν.2.2.1
    · rw [ite_eq_left h]
      rw [Finset.sum_eq_single ν.1 (fun l _ hl => by simp [hl]) (by simp)]
      rw [Finset.sum_eq_single p (fun r _ hr => by simp [Ne.symm hr]) (by simp)]
      rw [Finset.sum_eq_single ν.2.2.2 (fun y _ hy => by simp [hy]) (by simp)]
      simp only [h, and_self, ite_true, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun r _ =>
        Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun c _ => ?_
      rw [ite_eq_right_iff.mpr, zero_mul]
      intro h'; exact absurd ⟨h'.1, h'.2.2.2.1⟩ h
  have hcol : ∀ (ν : BandIndex C) (H : Fin L.order → ℂ),
      ∑ z, H z * conj (bandBasis C ν (colour C i' p' x' a') z) =
        if i' = ν.1 ∧ x' = ν.2.2.1 then ((Real.sqrt C.s : ℂ))⁻¹ * conj (curVec C ν.1 ν.2.1 a') *
          ∑ c, curVec C ν.1 ν.2.1 c * H (colour C ν.1 p' ν.2.2.2 c) else 0 := by
    intro ν H
    rw [sum_label C]
    simp only [bandBasis, label_colour]
    by_cases h : i' = ν.1 ∧ x' = ν.2.2.1
    · rw [ite_eq_left h]
      rw [Finset.sum_eq_single ν.1 (fun l _ hl => by simp [hl]) (by simp)]
      rw [Finset.sum_eq_single p' (fun r _ hr => by simp [Ne.symm hr]) (by simp)]
      rw [Finset.sum_eq_single ν.2.2.2 (fun y _ hy => by simp [hy]) (by simp)]
      simp only [h, and_self, ite_true, Finset.mul_sum, map_mul, map_inv₀, Complex.conj_ofReal,
        Complex.conj_conj]
      exact Finset.sum_congr rfl fun c _ => by ring
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun r _ =>
        Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun c _ => ?_
      rw [ite_eq_right_iff.mpr, map_zero, mul_zero]
      intro h'; exact absurd ⟨h'.1, h'.2.2.2.1⟩ h
  unfold bandChannel
  have hν : ∀ ν : BandIndex C, ∑ w, ∑ z, bandBasis C ν (colour C i p x a) w * Y w z *
      conj (bandBasis C ν (colour C i' p' x' a') z) =
      if i = ν.1 ∧ x = ν.2.2.1 then (if i' = ν.1 ∧ x' = ν.2.2.1 then
        ((Real.sqrt C.s : ℂ))⁻¹ * ((Real.sqrt C.s : ℂ))⁻¹ * ∑ c, ∑ c',
          curVec C ν.1 ν.2.1 a * conj (curVec C ν.1 ν.2.1 a') *
            (conj (curVec C ν.1 ν.2.1 c) * curVec C ν.1 ν.2.1 c') *
              Y (colour C ν.1 p ν.2.2.2 c) (colour C ν.1 p' ν.2.2.2 c') else 0) else 0 := by
    intro ν
    have e : ∀ w, ∑ z, bandBasis C ν (colour C i p x a) w * Y w z *
        conj (bandBasis C ν (colour C i' p' x' a') z) =
        bandBasis C ν (colour C i p x a) w *
          ∑ z, Y w z * conj (bandBasis C ν (colour C i' p' x' a') z) := by
      intro w; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
    rw [Finset.sum_congr rfl fun w _ => e w]
    simp only [hcol]
    rw [hrow]
    split_ifs with h1 h2
    · simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
      ring
    · simp
    · rfl
  rw [Finset.sum_congr rfl fun ν _ => hν ν]
  simp only [Fintype.sum_prod_type]
  by_cases hii : i = i' ∧ x = x'
  · obtain ⟨rfl, rfl⟩ := hii
    rw [ite_eq_left (show i = i ∧ x = x from ⟨rfl, rfl⟩)]
    rw [Finset.sum_eq_single i (fun l _ hl => by simp [Ne.symm hl]) (by simp)]
    have inner : ∀ j : Fin C.h, (∑ x₀, ∑ y₀, if i = i ∧ x = x₀ then (if i = i ∧ x = x₀ then
        ((Real.sqrt C.s : ℂ))⁻¹ * ((Real.sqrt C.s : ℂ))⁻¹ * ∑ c, ∑ c',
          curVec C i j a * conj (curVec C i j a') *
            (conj (curVec C i j c) * curVec C i j c') *
              Y (colour C i p y₀ c) (colour C i p' y₀ c') else 0) else 0) =
        ∑ y₀, ((Real.sqrt C.s : ℂ))⁻¹ * ((Real.sqrt C.s : ℂ))⁻¹ * ∑ c, ∑ c',
          curVec C i j a * conj (curVec C i j a') *
            (conj (curVec C i j c) * curVec C i j c') *
              Y (colour C i p y₀ c) (colour C i p' y₀ c') := by
      intro j
      rw [Finset.sum_eq_single x (fun x₀ _ hx => by simp [Ne.symm hx]) (by simp)]
      simp
    rw [Finset.sum_congr rfl fun j _ => inner j]
    have hs := sqrt_s_sq C
    have h2 : ((2 : ℂ) ^ C.e) ≠ 0 := pow_ne_zero _ two_ne_zero
    simp only [← Finset.mul_sum]
    rw [show (C.s : ℂ) / (2 : ℂ) ^ C.e = ((2 : ℂ) ^ C.e)⁻¹ * C.s by ring]
    linear_combination ((2 : ℂ) ^ C.e)⁻¹ * (∑ j, ∑ y, ∑ c, ∑ c',
      curVec C i j a * conj (curVec C i j a') * (conj (curVec C i j c) * curVec C i j c') *
        Y (colour C i p y c) (colour C i p' y c')) * hs
  · rw [ite_eq_right hii]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun j _ =>
      Finset.sum_eq_zero fun x₀ _ => Finset.sum_eq_zero fun y₀ _ => ?_)
    split_ifs with h1 h2
    · exact absurd ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩ hii
    · rfl
    · rfl

/-- The sum of a current vector is `√h` at the base outer class and zero elsewhere. -/
theorem sum_curVec_all (i j : Fin C.h) :
    ∑ c, curVec C i j c = if j = i then (Real.sqrt C.h : ℂ) else 0 := by
  have hpos : (0 : ℝ) < C.h := by have := C.two_le_h; exact_mod_cast (by omega : 0 < C.h)
  have hsq : ((Real.sqrt C.h : ℝ) : ℂ) * (Real.sqrt C.h : ℂ) = C.h := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]; simp
  have hne : ((Real.sqrt C.h : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  simp only [curVec, ← Finset.sum_div, sum_U]
  split_ifs
  · rw [← hsq]; field_simp
  · simp

/-- The current vector at the base outer class is constant `1 / √h`. -/
theorem curVec_self (i a : Fin C.h) : curVec C i i a = ((Real.sqrt C.h : ℂ))⁻¹ := by
  simp [curVec, C.U_one]

/-- The band channel on a matrix with no hidden dependence, supported on one
outer label `i₀`: it traces out the active label. -/
theorem bandChannel_hiddenFree (Y : Matrix (Fin L.order) (Fin L.order) ℂ) (i₀ : Fin C.h)
    (F : Fin C.s → Fin C.s → Cube C.e → Cube C.e → ℂ)
    (hY : ∀ (i : Fin C.h) (p : Fin C.s) (y : Cube C.e) (c : Fin C.h) (p' : Fin C.s) (y' : Cube C.e)
      (c' : Fin C.h), Y (colour C i p y c) (colour C i p' y' c') = if i = i₀ then F p p' y y' else 0)
    (i : Fin C.h) (p : Fin C.s) (x : Cube C.e) (a : Fin C.h)
    (i' : Fin C.h) (p' : Fin C.s) (x' : Cube C.e) (a' : Fin C.h) :
    bandChannel C Y (colour C i p x a) (colour C i' p' x' a') =
      if i = i' ∧ x = x' ∧ i = i₀ then ((2 : ℂ) ^ C.e)⁻¹ * ∑ y, F p p' y y else 0 := by
  rw [bandChannel_colour]
  simp only [hY]
  by_cases h1 : i = i' ∧ x = x'
  swap
  · rw [ite_eq_right h1, ite_eq_right (fun h => h1 ⟨h.1, h.2.1⟩)]
  rw [ite_eq_left h1]
  by_cases hi : i = i₀
  swap
  · rw [ite_eq_right (fun h => hi h.2.2)]
    simp [hi]
  rw [ite_eq_left ⟨h1.1, h1.2, hi⟩]
  simp only [hi, ite_true]
  congr 1
  have hpos : (0 : ℝ) < C.h := by have := C.two_le_h; exact_mod_cast (by omega : 0 < C.h)
  have hsq : ((Real.sqrt C.h : ℝ) : ℂ) * (Real.sqrt C.h : ℂ) = C.h := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]; simp
  have hne : ((Real.sqrt C.h : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  have hj : ∀ j y, ∑ c, ∑ c', curVec C i₀ j a * conj (curVec C i₀ j a') *
      (conj (curVec C i₀ j c) * curVec C i₀ j c') * F p p' y y =
      curVec C i₀ j a * conj (curVec C i₀ j a') * F p p' y y *
        (conj (∑ c, curVec C i₀ j c) * ∑ c', curVec C i₀ j c') := by
    intro j y
    rw [map_sum, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c' _ => by ring
  simp only [hj, sum_curVec_all]
  rw [Finset.sum_eq_single i₀ (fun j _ hj => by simp [hj]) (by simp)]
  simp only [ite_true, curVec_self, map_inv₀, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun y _ => ?_
  field_simp

end SymPlGH.Hardness.Ordinary.Moments
