module

public import SymPlGH.Hardness.Ordinary.MomentThetaApprox

/-!
# The theta network in chart labels

See Lemmas 37.2 and 37.4.

* `rpLinked_eq`: the linked reader pair is
  `[F(u, v)] f_k(u) conj f_k(v) G(x_u, x_v)^{n mod 2}` up to a constant, with
  `f_k(i, p, x, a) = d_k(i, p, x) U_i(a, k)` the reader of Section 37 and `k` the
  outer label of the tag: each passage, summed over the outer classes of its
  legs, is `h⁻¹ conj U(a, k) U(a', k)` on equal bases (`readerCycle_eq`), and
  the chord between the field corners is the matching factor `G` times the
  gauges;
* `thetaDiscA_eq`: glued to the band it is the disc
  `s^{-1/2} I_s ⊗ m⁻¹ d d^* ⊗ P_k` of the cable of the port and the tag
  (`bandDisc`), times `G(x_{v'}, x_{u'})^{n mod 2}`;
* `thetaNet_eq`: the theta network is a nonzero constant times the theta
  value of the two cables (`thetaNetwork_phase`, `thetaNetwork_eq`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Moments

open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Chart
open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open scoped BigOperators ComplexConjugate

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}
  {X : Matrix (Fin L.order) (Fin L.order) ℝ} (C : SeparatedChart P L X)

/-- The reader `f_k = d_k ⊗ U_i(·, k)` of Section 37 at a colour. -/
def readerAt (n : ℕ) (k : Fin C.h) (u : Fin L.order) : ℂ :=
  reader C n (C.label u).1 (C.label u).2.1 k (C.label u).2.2.1 * C.U (C.label u).1 (C.label u).2.2.2 k

/-- The reader-pair core splits into two modulus cycles and a power of the core. -/
theorem rpCore_split (k : ℕ) (g v c c' u e a b : Fin L.order) :
    rpCore P L k ![g, v, c, c', u, e] a b =
      modCycle a e u c' * star (modCycle b g v c) * L.core a b ^ k := by
  have h5 : (![g, v, c, c', u, e] : Fin 6 → Fin L.order) 5 = e := rfl
  simp only [rpCore, modCycle, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, h5, Matrix.head_cons,
    Matrix.tail_cons, star_mul', star_star]
  rw [core_symm' u c', core_symm' e u, core_symm' a e, core_symm' c' a]
  ring

/-- The reorganisation of the linked reader pair: the two passages summed over
the outer classes of their legs. -/
theorem rpLinked_split (n : ℕ) (u v t : Fin L.order) :
    rpLinked C n u v t =
      (∑ b, ∑ a, (L.core a b ^ (n % 2) * classMoment L n a * star (classMoment L n b)) *
        (∑ e, ∑ c', codeO C ![u, e] * codeO C ![t, c'] * modCycle a e u c') *
        (∑ g, ∑ c, codeO C ![v, g] * codeO C ![t, c] * star (modCycle b g v c))) *
        codeF C ![u, v] := by
  unfold rpLinked rpClass
  congr 1
  set T : Fin L.order → Fin L.order → Fin L.order → Fin L.order → Fin L.order → Fin L.order → ℂ :=
    fun c' c e g b a => codeO C ![t, c'] * codeO C ![t, c] * codeO C ![u, e] * codeO C ![v, g] *
      (modCycle a e u c' * star (modCycle b g v c) * L.core a b ^ (n % 2) *
        classMoment L n a * star (classMoment L n b)) with hT
  have lhs : ∑ c', codeO C ![t, c'] * ∑ c, codeO C ![t, c] * ∑ e, codeO C ![u, e] *
      ∑ g, codeO C ![v, g] * ∑ b, ∑ a, rpCore P L (n % 2) ![g, v, c, c', u, e] a b *
        classMoment L n a * star (classMoment L n b) =
      ∑ c', ∑ c, ∑ e, ∑ g, ∑ b, ∑ a, T c' c e g b a := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl
      fun e _ => Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun a _ => ?_
    rw [hT, rpCore_split]
    ring
  have rhs : (∑ b, ∑ a, (L.core a b ^ (n % 2) * classMoment L n a * star (classMoment L n b)) *
      (∑ e, ∑ c', codeO C ![u, e] * codeO C ![t, c'] * modCycle a e u c') *
      (∑ g, ∑ c, codeO C ![v, g] * codeO C ![t, c] * star (modCycle b g v c))) =
      ∑ b, ∑ a, ∑ g, ∑ c, ∑ e, ∑ c', T c' c e g b a := by
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl
      fun e _ => Finset.sum_congr rfl fun c' _ => ?_
    rw [hT]
    ring
  rw [lhs, rhs]
  calc ∑ c', ∑ c, ∑ e, ∑ g, ∑ b, ∑ a, T c' c e g b a
      = ∑ c', ∑ c, ∑ e, ∑ b, ∑ g, ∑ a, T c' c e g b a :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c', ∑ c, ∑ b, ∑ e, ∑ g, ∑ a, T c' c e g b a :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c', ∑ b, ∑ c, ∑ e, ∑ g, ∑ a, T c' c e g b a :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b, ∑ c', ∑ c, ∑ e, ∑ g, ∑ a, T c' c e g b a := Finset.sum_comm
    _ = ∑ b, ∑ c', ∑ c, ∑ e, ∑ a, ∑ g, T c' c e g b a :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl
          fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b, ∑ c', ∑ c, ∑ a, ∑ e, ∑ g, T c' c e g b a :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl
          fun _ _ => Finset.sum_comm
    _ = ∑ b, ∑ c', ∑ a, ∑ c, ∑ e, ∑ g, T c' c e g b a :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b, ∑ a, ∑ c', ∑ c, ∑ e, ∑ g, T c' c e g b a :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b, ∑ a, ∑ c', ∑ c, ∑ g, ∑ e, T c' c e g b a :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl
          fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b, ∑ a, ∑ c', ∑ g, ∑ c, ∑ e, T c' c e g b a :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl
          fun _ _ => Finset.sum_comm
    _ = ∑ b, ∑ a, ∑ g, ∑ c', ∑ c, ∑ e, T c' c e g b a :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b, ∑ a, ∑ g, ∑ c, ∑ c', ∑ e, T c' c e g b a :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl
          fun _ _ => Finset.sum_comm
    _ = ∑ b, ∑ a, ∑ g, ∑ c, ∑ e, ∑ c', T c' c e g b a :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl
          fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- The O-code is real. -/
theorem codeO_star (x : Fin 2 → Fin L.order) : star (codeO C x) = codeO C x := by
  unfold codeO; split_ifs <;> simp

/-- One term of the linked reader pair in chart labels. -/
theorem rpLinked_term (n : ℕ) (iu : Fin C.h) (pu : Fin C.s) (xu xv : Cube C.e) (au av kt : Fin C.h)
    (i : Fin C.h) (p : Fin C.s) (x : Cube C.e) (ah : Fin C.h)
    (i' : Fin C.h) (p' : Fin C.s) (x' : Cube C.e) (bh : Fin C.h) :
    (L.core (colour C i p x ah) (colour C i' p' x' bh) ^ (n % 2) * classMoment L n (colour C i p x ah) *
        star (classMoment L n (colour C i' p' x' bh))) *
      readerCycle C (colour C i p x ah) (colour C iu pu xu au) iu kt *
      star (readerCycle C (colour C i' p' x' bh) (colour C iu pu xv av) iu kt) =
      if i = iu ∧ p = pu ∧ x = xu ∧ i' = iu ∧ p' = pu ∧ x' = xv then
        ((C.h : ℂ)⁻¹) ^ 2 * matchPhase xu xv ^ (n % 2) *
          ((field C n iu pu xu ah * conj (C.U iu ah kt)) * C.U iu au kt) *
          conj ((field C n iu pu xv bh * conj (C.U iu bh kt)) * C.U iu av kt)
      else 0 := by
  rw [readerCycle_eq, readerCycle_eq]
  by_cases hc : i = iu ∧ p = pu ∧ x = xu ∧ i' = iu ∧ p' = pu ∧ x' = xv
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hc
    simp only [and_self, ite_true, C.U_one, map_one, one_mul, mul_one]
    unfold field
    rw [core_eq_gauge C, gcore_same, mul_pow, mul_pow, gauge_pow_mod, gauge_pow_mod]
    simp only [Complex.star_def, map_mul, map_pow, map_inv₀, map_natCast, NoPump.gauge_conj C,
      Complex.conj_conj]
    ring
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
    by_cases h1 : i = iu ∧ p = pu ∧ x = xu
    · have h2 : ¬ (i' = iu ∧ p' = pu ∧ x' = xv) := fun h2 => hc ⟨h1.1, h1.2.1, h1.2.2, h2⟩
      rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
      simp
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
      simp

/-- **The linked reader pair** (Section 37 and Lemma 37.4):
`[F(u, v)] f_k(u) conj f_k(v) G(x_u, x_v)^{n mod 2}` up to a constant. -/
theorem rpLinked_eq (n : ℕ) (u v t : Fin L.order) :
    rpLinked C n u v t = ((L.order : ℂ) * (C.h * C.s * 2 ^ C.e)) ^ 2 * codeF C ![u, v] *
      matchPhase (C.label u).2.2.1 (C.label v).2.2.1 ^ (n % 2) *
      readerAt C n (C.label t).1 u * conj (readerAt C n (C.label t).1 v) := by
  rw [rpLinked_split]
  have hstar : ∀ b, ∑ g, ∑ c, codeO C ![v, g] * codeO C ![t, c] * star (modCycle b g v c) =
      star (((L.order : ℂ) * (C.h * C.s * 2 ^ C.e)) *
        readerCycle C b v (C.label v).1 (C.label t).1) := by
    intro b
    rw [← sum_modCycle C b v v t]
    simp only [star_sum, star_mul', codeO_star]
  simp only [sum_modCycle C _ u u t, hstar]
  by_cases hF : sameF C u v
  swap
  · simp [codeF, hF]
  obtain ⟨⟨iu, pu, xu, au⟩, rfl⟩ : ∃ l, C.label.symm l = u := ⟨C.label u, by simp⟩
  obtain ⟨⟨iv, pv, xv, av⟩, rfl⟩ : ∃ l, C.label.symm l = v := ⟨C.label v, by simp⟩
  obtain ⟨hi, hp⟩ := hF
  simp only [Equiv.apply_symm_apply] at hi hp
  subst hi hp
  have hu : C.label.symm (iu, pu, xu, au) = colour C iu pu xu au := rfl
  have hv : C.label.symm (iu, pu, xv, av) = colour C iu pu xv av := rfl
  have hFv : codeF C ![colour C iu pu xu au, colour C iu pu xv av] = 1 := by
    simp [codeF, sameF, label_colour]
  simp only [hu, hv, label_colour, hFv, mul_one]
  simp only [sum_label C]
  set kt := (C.label t).1
  have e : ∀ i p x ah i' p' x' bh,
      (L.core (colour C i p x ah) (colour C i' p' x' bh) ^ (n % 2) * classMoment L n (colour C i p x ah) *
          star (classMoment L n (colour C i' p' x' bh))) *
        (((L.order : ℂ) * (C.h * C.s * 2 ^ C.e)) *
          readerCycle C (colour C i p x ah) (colour C iu pu xu au) iu kt) *
        star (((L.order : ℂ) * (C.h * C.s * 2 ^ C.e)) *
          readerCycle C (colour C i' p' x' bh) (colour C iu pu xv av) iu kt) =
      (((L.order : ℂ) * (C.h * C.s * 2 ^ C.e)) * star ((L.order : ℂ) * (C.h * C.s * 2 ^ C.e))) *
        if i = iu ∧ p = pu ∧ x = xu ∧ i' = iu ∧ p' = pu ∧ x' = xv then
          ((C.h : ℂ)⁻¹) ^ 2 * matchPhase xu xv ^ (n % 2) *
            ((field C n iu pu xu ah * conj (C.U iu ah kt)) * C.U iu au kt) *
            conj ((field C n iu pu xv bh * conj (C.U iu bh kt)) * C.U iu av kt)
        else 0 := by
    intro i p x ah i' p' x' bh
    rw [← rpLinked_term C n iu pu xu xv au av kt, star_mul']
    ring
  simp only [e, ← Finset.mul_sum]
  simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const_zero]
  have hN : star ((L.order : ℂ) * (C.h * C.s * 2 ^ C.e)) = (L.order : ℂ) * (C.h * C.s * 2 ^ C.e) := by
    simp
  rw [hN]
  unfold readerAt reader
  simp only [label_colour, map_mul, map_sum, map_inv₀, map_natCast, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- Each character table entry is `√h` times the current vector entry. -/
theorem u_eq_curVec (i a k : Fin C.h) : C.U i a k = (Real.sqrt C.h : ℂ) * curVec C i k a := by
  have hpos : (0 : ℝ) < C.h := by have := C.two_le_h; exact_mod_cast (by omega : 0 < C.h)
  have hne : ((Real.sqrt C.h : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  unfold curVec
  field_simp

/-- The hidden sums of the disc. -/
theorem disc_hidden (i k av aw : Fin C.h) :
    ∑ a', ∑ a, (∑ j, curVec C i j av * conj (curVec C i j a) * conj (curVec C i j aw) * curVec C i j a') *
      C.U i a k * conj (C.U i a' k) = C.U i av k * conj (C.U i aw k) := by
  have hpos : (0 : ℝ) < C.h := by have := C.two_le_h; exact_mod_cast (by omega : 0 < C.h)
  have hsq : ((Real.sqrt C.h : ℝ) : ℂ) * (Real.sqrt C.h : ℂ) = C.h := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]; simp
  have e : ∀ a' a, (∑ j, curVec C i j av * conj (curVec C i j a) * conj (curVec C i j aw) * curVec C i j a') *
      C.U i a k * conj (C.U i a' k) = ∑ j, (curVec C i j av * conj (curVec C i j aw) * (C.h : ℂ)) *
        ((conj (curVec C i j a) * curVec C i k a) * (conj (curVec C i k a') * curVec C i j a')) := by
    intro a' a
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [u_eq_curVec C i a k, u_eq_curVec C i a' k, ← hsq]
    simp only [map_mul, Complex.conj_ofReal]
    ring
  simp only [e]
  have e2 : ∀ a' : Fin C.h, ∑ a, ∑ j, (curVec C i j av * conj (curVec C i j aw) * (C.h : ℂ)) *
      ((conj (curVec C i j a) * curVec C i k a) * (conj (curVec C i k a') * curVec C i j a')) =
      ∑ j, (curVec C i j av * conj (curVec C i j aw) * (C.h : ℂ)) *
        ((∑ a, conj (curVec C i j a) * curVec C i k a) * (conj (curVec C i k a') * curVec C i j a')) := by
    intro a'
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
  simp only [e2, sum_curVec]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single k]
  · simp only [ite_true, one_mul]
    rw [← Finset.mul_sum, sum_curVec, ite_eq_left_of_eq_true _ _ (eq_true rfl), mul_one, u_eq_curVec C i av k, u_eq_curVec C i aw k,
      ← hsq]
    simp only [map_mul, Complex.conj_ofReal]
    ring
  · intro j _ hj
    simp [hj]
  · simp

/-- The hidden sum of the disc at `av, aw` is `U i av k · conj (U i aw k)`. -/
theorem disc_hidden' (i k av aw : Fin C.h) :
    ∑ a', (∑ a, (∑ j, curVec C i j av * conj (curVec C i j a) * conj (curVec C i j aw) * curVec C i j a') *
      C.U i a k) * conj (C.U i a' k) = C.U i av k * conj (C.U i aw k) := by
  rw [← disc_hidden C i k av aw]
  simp only [Finset.sum_mul]

/-- One term of the disc in chart labels. -/
theorem disc_term (n : ℕ) (k im : Fin C.h) (pm : Fin C.s) (iv : Fin C.h) (pv : Fin C.s) (xv : Cube C.e)
    (av iw : Fin C.h) (pw : Fin C.s) (xw : Cube C.e) (aw : Fin C.h) (N : ℂ)
    (i : Fin C.h) (p : Fin C.s) (x : Cube C.e) (a : Fin C.h)
    (i' : Fin C.h) (p' : Fin C.s) (x' : Cube C.e) (a' : Fin C.h) (xm : Cube C.e) (am : Fin C.h) :
    bandTensorCyclic C ![colour C iv pv xv av, colour C iw pw xw aw, colour C i' p' x' a', colour C i p x a] *
      (codeF C ![colour C im pm xm am, colour C i p x a] *
        (N * codeF C ![colour C i p x a, colour C i' p' x' a'] *
          matchPhase (C.label (colour C i p x a)).2.2.1 (C.label (colour C i' p' x' a')).2.2.1 ^ (n % 2) *
          readerAt C n k (colour C i p x a) * conj (readerAt C n k (colour C i' p' x' a')))) =
      if (iv = im ∧ iw = im ∧ pw = pv) ∧ (i = im ∧ p = pm ∧ x = xv ∧ i' = im ∧ p' = pm ∧ x' = xw) then
        N * ((2 : ℂ) ^ C.e)⁻¹ * matchPhase xv xw ^ (n % 2) *
          ((∑ j, curVec C im j av * conj (curVec C im j a) * conj (curVec C im j aw) * curVec C im j a') *
            C.U im a k * conj (C.U im a' k)) *
          (reader C n im pm k xv * conj (reader C n im pm k xw))
      else 0 := by
  have hb : bandTensorCyclic C ![colour C iv pv xv av, colour C iw pw xw aw, colour C i' p' x' a',
      colour C i p x a] = bandTensor C (colour C iv pv xv av) (colour C i p x a) (colour C iw pw xw aw)
        (colour C i' p' x' a') := rfl
  rw [hb, bandTensor_colour]
  simp only [codeF, sameF, readerAt, label_colour, Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases hc : (iv = im ∧ iw = im ∧ pw = pv) ∧ (i = im ∧ p = pm ∧ x = xv ∧ i' = im ∧ p' = pm ∧ x' = xw)
  · obtain ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hc
    simp only [and_self, ite_true, map_mul]
    ring
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
    by_cases h1 : iw = iv ∧ i = iv ∧ i' = iv ∧ pw = pv ∧ p' = p ∧ x = xv ∧ x' = xw
    · by_cases h2 : im = i ∧ pm = p
      · have h3 : ¬ (i = i' ∧ p = p') := by
          rintro ⟨g1, g2⟩
          obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := h1
          obtain ⟨f1, f2⟩ := h2
          subst_vars
          exact hc ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
        rw [ite_eq_right_of_eq_false _ _ (eq_false h3)]
        simp
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
        simp
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
      simp

/-- The cable of a port and a tag. -/
def cableOf (m t : Fin L.order) : Cable C := ((C.label m).1, (C.label m).2.1, (C.label t).1)

/-- **The disc** (Lemma 37.4): the band glued to the linked reader
pair is the disc of the cable of the port and the tag, times the matching
phase `G(x_{v'}, x_{u'})^{n mod 2}`. -/
theorem thetaDiscA_eq (n : ℕ) (t m v' u' : Fin L.order) :
    thetaDiscA C n t m v' u' = (((L.order : ℂ) * (C.h * C.s * 2 ^ C.e)) ^ 2 * (Real.sqrt C.s : ℂ) * C.h) *
      bandDisc C n (cableOf C m t) v' u' *
        matchPhase (C.label v').2.2.1 (C.label u').2.2.1 ^ (n % 2) := by
  unfold thetaDiscA rpA
  simp only [rpLinked_eq]
  obtain ⟨⟨im, pm, xm, am⟩, rfl⟩ : ∃ l, C.label.symm l = m := ⟨C.label m, by simp⟩
  obtain ⟨⟨iv, pv, xv, av⟩, rfl⟩ : ∃ l, C.label.symm l = v' := ⟨C.label v', by simp⟩
  obtain ⟨⟨iw, pw, xw, aw⟩, rfl⟩ : ∃ l, C.label.symm l = u' := ⟨C.label u', by simp⟩
  have hm : C.label.symm (im, pm, xm, am) = colour C im pm xm am := rfl
  have hv : C.label.symm (iv, pv, xv, av) = colour C iv pv xv av := rfl
  have hw : C.label.symm (iw, pw, xw, aw) = colour C iw pw xw aw := rfl
  simp only [hm, hv, hw]
  simp only [sum_label C]
  simp only [disc_term]
  simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const_zero]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  unfold bandDisc cableOf cab
  simp only [label_colour]
  have hs : (0 : ℝ) < C.s := by exact_mod_cast C.s_pos
  have hsne : ((Real.sqrt C.s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hs).ne'
  have hh := h_ne_zero C
  by_cases h1 : iv = im
  · subst h1
    by_cases h2 : iw = iv
    · subst h2
      by_cases h3 : pw = pv
      · subst h3
        simp only [ite_true, and_self]
        field_simp
        rw [disc_hidden']
        ring
      · simp [h3, Ne.symm h3]
    · simp [h2]
  · simp [h1]

/-- The second theta disc is the first with two arguments exchanged. -/
theorem thetaDiscB_eq_A (n : ℕ) (m t v' u' : Fin L.order) :
    thetaDiscB C n m t v' u' = thetaDiscA C n t m v' u' := by
  unfold thetaDiscA thetaDiscB rpA rpB
  refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun c _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  rw [rpLinked_eq]
  by_cases h1 : sameF C c c'
  · by_cases h2 : sameF C m c
    · have h3 : sameF C c' m := ⟨(h2.1.trans h1.1).symm, (h2.2.trans h1.2).symm⟩
      simp only [codeF, Matrix.cons_val_zero, Matrix.cons_val_one, h1, h2, h3,
        ite_true]
    · have h3 : ¬ sameF C c' m := fun h => h2 ⟨(h1.1.trans h.1).symm, (h1.2.trans h.2).symm⟩
      simp only [codeF, Matrix.cons_val_zero, Matrix.cons_val_one, h2, h3,
        ite_false, zero_mul]
  · simp only [codeF, Matrix.cons_val_zero, Matrix.cons_val_one, h1, ite_false,
      mul_zero, zero_mul]

/-- The selected pump is symmetric. -/
theorem pump_symm (C : SeparatedChart P L X) (u v : Fin L.order) : X u v = X v u := by
  rw [C.pump_form, C.pump_form]
  by_cases h : (C.label u).1 = (C.label v).1 ∧ (C.label u).2.1 = (C.label v).2.1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true ⟨h.1.symm, h.2.symm⟩)]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [h.1]
    by_cases hc : (C.label u).2.2.1 c = (C.label v).2.2.1 c
    · simp [hc]
    · simp [hc, Ne.symm hc]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
      ite_eq_right_of_eq_false _ _ (eq_false fun h' => h ⟨h'.1.symm, h'.2.symm⟩)]

/-- The constant of the theta network. -/
def thetaConst : ℂ :=
  ((((L.order : ℂ) * (C.h * C.s * 2 ^ C.e)) ^ 2 * (Real.sqrt C.s : ℂ) * C.h)) ^ 2 * (C.scale : ℂ) *
    (((2 : ℂ) ^ C.e)⁻¹) ^ 2

/-- The theta constant is nonzero. -/
theorem thetaConst_ne_zero : thetaConst C ≠ 0 := by
  have hs : (0 : ℝ) < C.s := by exact_mod_cast C.s_pos
  have hsne : ((Real.sqrt C.s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hs).ne'
  have hh := h_ne_zero C
  have hs' : (C.s : ℂ) ≠ 0 := by exact_mod_cast C.s_pos.ne'
  have ho : (L.order : ℂ) ≠ 0 := by exact_mod_cast L.order_pos.ne'
  have hsc : (C.scale : ℂ) ≠ 0 := by exact_mod_cast C.scale_pos.ne'
  unfold thetaConst
  have h2 : (2 : ℂ) ^ C.e ≠ 0 := pow_ne_zero _ two_ne_zero
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne_zero (mul_ne_zero (pow_ne_zero _
    (mul_ne_zero ho (mul_ne_zero (mul_ne_zero hh hs') h2))) hsne) hh)) hsc) (pow_ne_zero _ (inv_ne_zero h2))

/-- **The theta network is a constant times the theta value** (Lemma 37.4). -/
theorem thetaNet_eq (n : ℕ) (x : Fin 4 → Fin L.order) :
    thetaNet C n x = thetaConst C * thetaValue C n (cableOf C (x 0) (x 1)) (cableOf C (x 2) (x 3)) := by
  unfold thetaNet
  simp only [thetaDiscB_eq_A, thetaDiscA_eq]
  set κ : ℂ := ((L.order : ℂ) * (C.h * C.s * 2 ^ C.e)) ^ 2 * (Real.sqrt C.s : ℂ) * C.h with hκ
  have hκr : conj κ = κ := by
    rw [hκ]; simp only [map_mul, map_pow, map_natCast, map_ofNat, Complex.conj_ofReal]
  set φ : Fin L.order → Fin L.order → ℂ := fun v u =>
    matchPhase (C.label v).2.2.1 (C.label u).2.2.1 ^ (n % 2) with hφ
  have hφ1 : ∀ u v, conj (φ u v) * φ u v = 1 := by
    intro u v
    simp only [hφ, map_pow, ← mul_pow]
    unfold matchPhase
    rw [map_pow, Complex.conj_I, ← mul_pow, show -Complex.I * Complex.I = 1 by
      rw [neg_mul, Complex.I_mul_I, neg_neg], one_pow, one_pow]
  have key := thetaNetwork_phase C n (cableOf C (x 0) (x 1)) (cableOf C (x 2) (x 3)) φ hφ1
  rw [thetaNetwork_eq] at key
  unfold thetaConst
  rw [← hκ, show κ ^ 2 * (C.scale : ℂ) * (((2 : ℂ) ^ C.e)⁻¹) ^ 2 *
      thetaValue C n (cableOf C (x 0) (x 1)) (cableOf C (x 2) (x 3)) =
    κ ^ 2 * ((C.scale : ℂ) * (((2 : ℂ) ^ C.e)⁻¹) ^ 2 *
      thetaValue C n (cableOf C (x 0) (x 1)) (cableOf C (x 2) (x 3))) by ring, ← key, Finset.sum_comm,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pump_symm C v u]
  simp only [map_mul, hκr, hφ]
  ring

end SymPlGH.Hardness.Ordinary.Moments
