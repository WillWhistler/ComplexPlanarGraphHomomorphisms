module

public import SymPlGH.Hardness.Ordinary.MomentBand
public import SymPlGH.Hardness.Ordinary.ResidualCalculus
public import SymPlGH.Hardness.Ordinary.MomentBandGadget

/-!
# The four-mark tensor of the band channel

Lemma 36.1:
the band channel `E_C(Y) = (s/m) Σ_ν B_ν Y B_ν^*` is the reading of a class
tensor with four marks (`bandTensor`): `E_C(Y)(u, v) = Σ_{w,z} T(u, v, w, z) Y(w, z)`
(`bandChannel_eq_kernel`), with
`T(u, v, w, z) = (s/m) Σ_ν B_ν(u, w) conj B_ν(v, z)`. In chart labels
(`bandTensor_colour`) it is
`m⁻¹ [all four outer labels equal] [p_w = p_u] [p_z = p_v] [x_u = x_v] [x_w = x_z]
Σ_j v_j(a_u) conj v_j(a_v) conj v_j(a_w) v_j(a_z)`.

In the plane cyclic order `(u, w, z, v)` of the band glued with its conjugate
reflection (`bandTensorCyclic`) it is a constant times the class tensor of the
physical band gadget cut down by the four code projections
(`bandTensor_eq_gadget`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Moments

open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Chart
open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open scoped BigOperators ComplexConjugate

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  (C : SeparatedChart P L X)

/-- **The four-mark tensor of the band channel**
`T(u, v, w, z) = (s/m) Σ_ν B_ν(u, w) conj B_ν(v, z)`. -/
def bandTensor (u v w z : Fin L.order) : ℂ :=
  (C.s : ℂ) / (2 : ℂ) ^ C.e * ∑ ν, bandBasis C ν u w * conj (bandBasis C ν v z)

/-- The band channel is read from its four-mark tensor. -/
theorem bandChannel_eq_kernel (Y : Matrix (Fin L.order) (Fin L.order) ℂ) (u v : Fin L.order) :
    bandChannel C Y u v = ∑ w, ∑ z, bandTensor C u v w z * Y w z := by
  unfold bandChannel bandTensor
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun ν _ => ?_
  ring

/-- The four-mark tensor in the plane cyclic order `(u, w, z, v)` of the
band glued with its conjugate reflection. -/
def bandTensorCyclic (z : Fin 4 → Fin L.order) : ℂ := bandTensor C (z 0) (z 3) (z 1) (z 2)

/-- The cyclic band tensor at `(u, w, z, v)` is the band tensor at `(u, v, w, z)`. -/
theorem bandTensorCyclic_apply (u w z v : Fin L.order) :
    bandTensorCyclic C ![u, w, z, v] = bandTensor C u v w z := rfl

/-- The relation of the code `F`: same outer and residual label. -/
def sameF (u v : Fin L.order) : Prop :=
  (C.label u).1 = (C.label v).1 ∧ (C.label u).2.1 = (C.label v).2.1

/-- The relation of the code `G`: same outer and active label. -/
def sameG (u v : Fin L.order) : Prop :=
  (C.label u).1 = (C.label v).1 ∧ (C.label u).2.2.1 = (C.label v).2.2.1

/-- The four code constraints of the band tensor: `F` on `(u, w)` and
`(v, z)`, `G` on `(u, v)` and `(w, z)` (a four-cycle of code binaries in the
cyclic order `u, w, z, v`). -/
def codeCycle (u v w z : Fin L.order) : ℂ := by
  classical
  exact if sameF C u w ∧ sameF C v z ∧ sameG C u v ∧ sameG C w z then 1 else 0

/-- **The star** at one centre colour `c` with spokes `H(u, c)`,
`H̄(v, c)`, `H̄(w, c)`, `H(z, c)` (gauged core). -/
def bandStar (u v w z : Fin L.order) : ℂ :=
  ∑ c, gcore C u c * conj (gcore C v c) * conj (gcore C w c) * gcore C z c

/-- The band basis matrix at index `ν` and two chart colours is `(√s)⁻¹ · curVec a · conj (curVec
    a')` when both colours lie in the outer class of `ν`, have equal residual coordinates and have
    the two cube coordinates of `ν`, and zero otherwise. -/
theorem bandBasis_colour (ν : BandIndex C) (i : Fin C.h) (p : Fin C.s) (x : Cube C.e) (a : Fin C.h)
    (i' : Fin C.h) (p' : Fin C.s) (x' : Cube C.e) (a' : Fin C.h) :
    bandBasis C ν (colour C i p x a) (colour C i' p' x' a') =
      if i = ν.1 ∧ i' = ν.1 ∧ p = p' ∧ x = ν.2.2.1 ∧ x' = ν.2.2.2 then
        ((Real.sqrt C.s : ℂ))⁻¹ * curVec C ν.1 ν.2.1 a * conj (curVec C ν.1 ν.2.1 a') else 0 := by
  simp only [bandBasis, label_colour]

/-- **The band tensor in chart labels.** -/
theorem bandTensor_colour (iu : Fin C.h) (pu : Fin C.s) (xu : Cube C.e) (au : Fin C.h)
    (iv : Fin C.h) (pv : Fin C.s) (xv : Cube C.e) (av : Fin C.h)
    (iw : Fin C.h) (pw : Fin C.s) (xw : Cube C.e) (aw : Fin C.h)
    (iz : Fin C.h) (pz : Fin C.s) (xz : Cube C.e) (az : Fin C.h) :
    bandTensor C (colour C iu pu xu au) (colour C iv pv xv av) (colour C iw pw xw aw)
        (colour C iz pz xz az) =
      if iw = iu ∧ iv = iu ∧ iz = iu ∧ pw = pu ∧ pz = pv ∧ xv = xu ∧ xz = xw then
        ((2 : ℂ) ^ C.e)⁻¹ * ∑ j, curVec C iu j au * conj (curVec C iu j av) *
          conj (curVec C iu j aw) * curVec C iu j az
      else 0 := by
  unfold bandTensor
  simp only [bandBasis_colour, Fintype.sum_prod_type]
  have hs := sqrt_s_sq C
  by_cases hc : iw = iu ∧ iv = iu ∧ iz = iu ∧ pw = pu ∧ pz = pv ∧ xv = xu ∧ xz = xw
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hc
    subst iw iv iz pw pz xv xz
    rw [ite_eq_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩]
    rw [Finset.sum_eq_single iu (fun l _ hl => by simp [Ne.symm hl]) (by simp)]
    have inner : ∀ j : Fin C.h, (∑ x₀, ∑ y₀,
        (if iu = iu ∧ iu = iu ∧ pu = pu ∧ xu = x₀ ∧ xw = y₀ then
          ((Real.sqrt C.s : ℂ))⁻¹ * curVec C iu j au * conj (curVec C iu j aw) else 0) *
        conj (if iu = iu ∧ iu = iu ∧ pv = pv ∧ xu = x₀ ∧ xw = y₀ then
          ((Real.sqrt C.s : ℂ))⁻¹ * curVec C iu j av * conj (curVec C iu j az) else 0)) =
        ((Real.sqrt C.s : ℂ))⁻¹ * ((Real.sqrt C.s : ℂ))⁻¹ *
          (curVec C iu j au * conj (curVec C iu j av) * conj (curVec C iu j aw) * curVec C iu j az) := by
      intro j
      rw [Finset.sum_eq_single xu (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
      rw [Finset.sum_eq_single xw (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
      simp only [and_self, ite_true, map_mul, map_inv₀, Complex.conj_ofReal, Complex.conj_conj]
      ring
    rw [Finset.sum_congr rfl fun j _ => inner j, ← Finset.mul_sum]
    have h2 : ((2 : ℂ) ^ C.e) ≠ 0 := pow_ne_zero _ two_ne_zero
    rw [div_eq_mul_inv]
    linear_combination ((2 : ℂ) ^ C.e)⁻¹ * (∑ j, curVec C iu j au * conj (curVec C iu j av) *
      conj (curVec C iu j aw) * curVec C iu j az) * hs
  · rw [ite_eq_right hc]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun j _ =>
      Finset.sum_eq_zero fun x₀ _ => Finset.sum_eq_zero fun y₀ _ => ?_)
    split_ifs with h1 h2
    · exact absurd ⟨h1.2.1.trans h1.1.symm, h2.1.trans h1.1.symm, h2.2.1.trans h1.1.symm,
        h1.2.2.1.symm, h2.2.2.1.symm, h2.2.2.2.1.trans h1.2.2.2.1.symm,
        h2.2.2.2.2.trans h1.2.2.2.2.symm⟩ hc
    · simp
    · simp
    · simp

/-- **The star under the code constraints**: at colours `u = (i, p, x, a_u)`,
`v = (i, p', x, a_v)`, `w = (i, p, x', a_w)`, `z = (i, p', x', a_z)` every
residual, active and endpoint phase cancels in conjugate pairs. -/
theorem bandStar_colour (i : Fin C.h) (p p' : Fin C.s) (x x' : Cube C.e) (au av aw az : Fin C.h) :
    bandStar C (colour C i p x au) (colour C i p' x av) (colour C i p x' aw) (colour C i p' x' az) =
      ((C.s : ℂ) * 2 ^ C.e * C.h) *
        ∑ l, C.U i au l * conj (C.U i av l) * conj (C.U i aw l) * C.U i az l := by
  unfold bandStar
  rw [sum_label C]
  have hterm : ∀ (l : Fin C.h) (r : Fin C.s) (y : Cube C.e) (b : Fin C.h),
      gcore C (colour C i p x au) (colour C l r y b) * conj (gcore C (colour C i p' x av) (colour C l r y b)) *
        conj (gcore C (colour C i p x' aw) (colour C l r y b)) * gcore C (colour C i p' x' az) (colour C l r y b) =
      (C.U i au l * conj (C.U i av l) * conj (C.U i aw l) * C.U i az l) *
        ((conj (C.A i l p r) * C.A i l p r) * (conj (C.A i l p' r) * C.A i l p' r) *
          ((conj (C.α i l x) * C.α i l x) * (conj (C.α i l x') * C.α i l x')) *
          ((conj (C.α l i y) * C.α l i y) * (conj (C.α l i y) * C.α l i y)) *
          ((sgn (permPairing (C.perm i l) x y) * sgn (permPairing (C.perm i l) x y)) *
            (sgn (permPairing (C.perm i l) x' y) * sgn (permPairing (C.perm i l) x' y))) *
          ((conj (C.U l b i) * C.U l b i) * (conj (C.U l b i) * C.U l b i))) := by
    intro l r y b
    simp only [gcore_colour, map_mul, conj_sgn]
    ring
  have hα : ∀ j k z, conj (C.α j k z) * C.α j k z = 1 := fun j k z => C.α_unimodular j k z
  simp only [hterm, a_normSq, hα, U_normSq, sgn_sq, mul_one]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, card_cube, nsmul_eq_mul,
    ← Finset.mul_sum]
  push_cast
  ring

/-- **(Lemma 36.1, in labels)** The band tensor is the star cut down by the
four-cycle of code constraints:
`T = (s m² h³)⁻¹ [F(u,w)] [F(v,z)] [G(u,v)] [G(w,z)] · star(u, v, w, z)`. -/
theorem bandTensor_eq_star (u v w z : Fin L.order) :
    bandTensor C u v w z =
      ((C.s : ℂ) * ((2 : ℂ) ^ C.e) ^ 2 * (C.h : ℂ) ^ 3)⁻¹ * codeCycle C u v w z * bandStar C u v w z := by
  obtain ⟨⟨iu, pu, xu, au⟩, rfl⟩ : ∃ l, C.label.symm l = u := ⟨C.label u, by simp⟩
  obtain ⟨⟨iv, pv, xv, av⟩, rfl⟩ : ∃ l, C.label.symm l = v := ⟨C.label v, by simp⟩
  obtain ⟨⟨iw, pw, xw, aw⟩, rfl⟩ : ∃ l, C.label.symm l = w := ⟨C.label w, by simp⟩
  obtain ⟨⟨iz, pz, xz, az⟩, rfl⟩ : ∃ l, C.label.symm l = z := ⟨C.label z, by simp⟩
  have key := bandTensor_colour C iu pu xu au iv pv xv av iw pw xw aw iz pz xz az
  simp only [colour] at key
  rw [key]
  unfold codeCycle sameF sameG
  simp only [Equiv.apply_symm_apply]
  by_cases hc : iw = iu ∧ iv = iu ∧ iz = iu ∧ pw = pu ∧ pz = pv ∧ xv = xu ∧ xz = xw
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hc
    subst iw iv iz pw pz xv xz
    simp only [and_self, ite_true, mul_one]
    have hst := bandStar_colour C iu pu pv xu xw au av aw az
    simp only [colour] at hst
    rw [hst]
    have hpos : (0 : ℝ) < C.h := by have := C.two_le_h; exact_mod_cast (by omega : 0 < C.h)
    have hsq : ((Real.sqrt C.h : ℝ) : ℂ) * (Real.sqrt C.h : ℂ) = C.h := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]; simp
    have hne : ((Real.sqrt C.h : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
    have hs : (C.s : ℂ) ≠ 0 := by exact_mod_cast C.s_pos.ne'
    have h2 : ((2 : ℂ) ^ C.e) ≠ 0 := pow_ne_zero _ two_ne_zero
    have e : ∀ l, curVec C iu l au * conj (curVec C iu l av) * conj (curVec C iu l aw) *
        curVec C iu l az = (C.U iu au l * conj (C.U iu av l) * conj (C.U iu aw l) * C.U iu az l) /
          ((C.h : ℂ) ^ 2) := by
      intro l
      simp only [curVec, map_div₀, Complex.conj_ofReal]
      rw [← hsq]; field_simp
    simp only [e, ← Finset.sum_div]
    field_simp
  · rw [ite_eq_right hc, ite_eq_right]
    · ring
    · intro h
      exact hc ⟨h.1.1.symm, h.2.2.1.1.symm, (h.2.1.1.symm.trans h.2.2.1.1.symm), h.1.2.symm,
        h.2.1.2.symm, h.2.2.1.2.symm, h.2.2.2.2.symm⟩

/-- The class tensor of the physical band gadget is approximable even (a
constant approximant: the gadget itself). -/
theorem bandClass_approxEven (hdiag : ∀ a, L.core a a = 1) :
    bandClass P L ∈ ApproxEven P L 4 :=
  ⟨fun _ => bandClass P L, fun _ => 1,
    fun _ => ⟨bandGadget P L, bandGadget_mem P L, bandConst P L, bandConst_ne_zero P L,
      fun x => bandGadget_read P L hdiag x⟩,
    fun x => by simp⟩

/-- The core of the lift is the gauged core conjugated by the gauge signs. -/
theorem core_eq_gauge (u v : Fin L.order) : L.core u v = C.gauge u * C.gauge v * gcore C u v := by
  unfold gcore
  have hu := C.gauge_sign u; have hv := C.gauge_sign v
  rcases hu with hu | hu <;> rcases hv with hv | hv <;> rw [hu, hv] <;> ring

/-- **The band tensor from the band gadget**: on the code support the two
chords cancel and the gauge signs appear squared, so
`T(u, v, w, z) = (s m² h³)⁻¹ [code projections] · class tensor of the gadget at (u, w, z, v)`. -/
theorem bandTensor_eq_gadget (u v w z : Fin L.order) :
    bandTensor C u v w z =
      ((C.s : ℂ) * ((2 : ℂ) ^ C.e) ^ 2 * (C.h : ℂ) ^ 3)⁻¹ * codeCycle C u v w z *
        bandClass P L ![u, w, z, v] := by
  have hγ : ∀ t, C.gauge t * C.gauge t = 1 := fun t => by
    rcases C.gauge_sign t with h | h <;> rw [h] <;> norm_num
  have hcg : ∀ t, conj (C.gauge t) = C.gauge t := fun t => by
    rcases C.gauge_sign t with h | h <;> rw [h] <;> simp
  have hclass : codeCycle C u v w z = 1 → bandClass P L ![u, w, z, v] = bandStar C u v w z := by
    intro hc
    unfold codeCycle at hc
    split_ifs at hc with hcode
    swap
    · exact absurd hc zero_ne_one
    obtain ⟨hF1, hF2, hG1, hG2⟩ := hcode
    have eu : u = colour C (C.label u).1 (C.label u).2.1 (C.label u).2.2.1 (C.label u).2.2.2 := by
      simp [colour]
    have ew : w = colour C (C.label w).1 (C.label w).2.1 (C.label w).2.2.1 (C.label w).2.2.2 := by
      simp [colour]
    have ez : z = colour C (C.label z).1 (C.label z).2.1 (C.label z).2.2.1 (C.label z).2.2.2 := by
      simp [colour]
    have ev : v = colour C (C.label v).1 (C.label v).2.1 (C.label v).2.2.1 (C.label v).2.2.2 := by
      simp [colour]
    have h1 : gcore C u w = matchPhase (C.label u).2.2.1 (C.label w).2.2.1 := by
      conv_lhs => rw [eu, ew]
      rw [← hF1.1, ← hF1.2]
      exact gcore_same C _ _ _ _ _ _
    have h2 : gcore C z v = matchPhase (C.label u).2.2.1 (C.label w).2.2.1 := by
      conv_lhs => rw [ez, ev]
      rw [hF2.1, hF2.2, gcore_same, ← hG2.2, ← hG1.2]
      unfold matchPhase
      rw [add_comm]
    have hG : matchPhase (C.label u).2.2.1 (C.label w).2.2.1 *
        conj (matchPhase (C.label u).2.2.1 (C.label w).2.2.1) = 1 := by
      unfold matchPhase
      rw [map_pow, Complex.conj_I, ← mul_pow, show Complex.I * -Complex.I = 1 by
        rw [mul_neg, Complex.I_mul_I, neg_neg], one_pow]
    unfold bandClass bandStar
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    have hsum : ∀ c, L.core u c * conj (L.core w c) * L.core z c * conj (L.core v c) =
        (C.gauge u * C.gauge w * C.gauge z * C.gauge v) *
          (gcore C u c * conj (gcore C v c) * conj (gcore C w c) * gcore C z c) := by
      intro c
      simp only [core_eq_gauge C, map_mul, hcg]
      rcases C.gauge_sign c with h | h <;> rw [h] <;> ring
    simp only [hsum, ← Finset.mul_sum, core_eq_gauge C u w, core_eq_gauge C z v, map_mul, hcg, h1, h2]
    linear_combination (∑ c, gcore C u c * conj (gcore C v c) * conj (gcore C w c) * gcore C z c) *
      ((C.gauge u * C.gauge w * C.gauge z * C.gauge v) ^ 2 * hG +
        (C.gauge w * C.gauge z * C.gauge v) ^ 2 * hγ u + (C.gauge z * C.gauge v) ^ 2 * hγ w +
        C.gauge v ^ 2 * hγ z + hγ v)
  rw [bandTensor_eq_star]
  by_cases hc : codeCycle C u v w z = 1
  · rw [hclass hc]
  · have h0 : codeCycle C u v w z = 0 := by
      unfold codeCycle at hc ⊢; split_ifs at hc ⊢; exact absurd rfl hc; rfl
    rw [h0]; ring

end SymPlGH.Hardness.Ordinary.Moments
