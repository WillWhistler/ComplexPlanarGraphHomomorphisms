module

public import SymPlGH.Evaluation.Ordinary.ClassStar

/-!
# The edge state and the class product of two odd letters in the class library

Lemma 17.2 (at an all-even boundary the phase is one) and Lemmas 17.7 and 17.9, with Section 43 (the edge state
`vec S` and the products of the tested palette). Read through the
chart `j e_C = e_C ⊗ S̄(C, ·) φ` of the odd sort, with `φ ∝ Σ_x S(·, x) conj W_x(r)`:

* the edge state `(j ⊗ j) vec S` is, on its contour `[C₁, y₁, C₂, y₂]`, the plane class net
  `S(C₁, C₂) S̄(C₁, y₁) φ(y₁) S̄(C₂, y₂) φ(y₂)`: the base edge `C₁ C₂`, the mark `y₁` between them with `h − 1` edges to
  `C₁` and a hidden field vertex, and the mark `y₂` after `C₂` with `h − 1` edges to `C₂` and a hidden field vertex
  (`edge_net`); all four mark degrees are `h`;
* the class product `μ (j* ⊗ j*)` is, on its contour `[y₂, C₂, y₁, C₁, C]`, the plane class net
  `[C₂ = C] [C₁ = C] S(C, y₁) φ̄(y₁) S(C, y₂) φ̄(y₂)`: a twin path from `C₂` to `C`, the mark `C₁` between them with a
  twin path from `C`, the marks `y₁` and `y₂` with one edge to `C₁` and `C₂` and hidden field vertices, and loops at
  `C₁` (`self_pair_net`); all five mark degrees are `h`.

Both lie in the class library (`edgeStar_mem`, `selfPairStar_mem`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly
open scoped BigOperators

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-! ### The edge state -/

/-- The value of the edge net on its names `[C₁, y₁, C₂, y₂] = [0, 1, 2, 3]`. -/
def edgeNetValue (r : ℕ) (v : ℕ → Fin L.order) : ℂ :=
  L.core (v 0) (v 2) ^ 1 * L.core (v 0) (v 1) ^ (L.period - 1) *
    (∑ a, liftMoment L a (L.period - r) * L.core a (v 1) ^ 1) *
      L.core (v 2) (v 3) ^ (L.period - 1) * ∑ a, liftMoment L a (L.period - r) * L.core a (v 3) ^ 1

/-- **The edge net**: all mark degrees `h`, marks in contour order `[C₁, y₁, C₂, y₂] = [0, 1, 2, 3]`. -/
theorem edge_net (hdiag : ∀ a, L.core a a = 1) (r : ℕ) (hr : Odd r) (hrh : r < L.period) :
    ClassNet ι L [0, 1, 2, 3] (deg7 L.period L.period L.period L.period 0 (L.period - r) (L.period - r))
      (edgeNetValue L r) := by
  have hp := L.toPeriodicLift.two_le_period
  have hk : 1 + 2 * ((L.period - r - 1) / 2) = L.period - r := by
    obtain ⟨t, rfl⟩ := hr
    obtain ⟨m, hm⟩ : 2 ∣ L.period := L.toPeriodicLift.period_even.two_dvd
    omega
  -- the base edge `C₁ C₂`
  have s0 : ClassNet ι L [0, 2] (deg7 1 0 1 0 0 0 0) (fun v => L.core (v 0) (v 2) ^ 1) :=
    ClassNet.base (by decide) 1 (by simp [deg7]) (by simp [deg7])
  -- the mark `y₁` between `C₁` and `C₂`, with `h − 1` edges to `C₁`
  have s1 : ClassNet ι L [2, 0] _ _ := s0.rotate
  have s2 := s1.prepend (u := 1) (by decide) (by simp [deg7])
  have s3 : ClassNet ι L [0, 1, 2] _ _ := s2.rotate.rotate
  have s4 := s3.edge (L.period - 1)
  -- the hidden field vertex `5` of `y₁`, of degree `h − r`
  have s5 : ClassNet ι L [1, 2, 0] _ _ := s4.rotate
  have s6 := s5.prepend (u := 5) (by decide) (by simp [addDeg, deg7])
  have s7 := s6.edge 1
  have s8 := ClassNet.loops hdiag (x := 5) (y := 7) (rest := [1, 2, 0]) (by decide)
    ((L.period - r - 1) / 2) s7 (by simp [addDeg, deg7])
  have s9 : ClassNet ι L [5, 1, 2, 0] (deg7 L.period L.period 1 0 0 (L.period - r) 0)
      (fun v => (L.core (v 0) (v 2) ^ 1 * L.core (v 0) (v 1) ^ (L.period - 1)) * L.core (v 5) (v 1) ^ 1) := by
    refine s8.congr_deg fun nm hnm => ?_
    simp at hnm
    rcases hnm with rfl | rfl | rfl | rfl <;> simp [addDeg, deg7] <;> omega
  have s10 := s9.hide_moment
  -- the mark `y₂` after `C₂`, with `h − 1` edges to `C₂`
  have s11 : ClassNet ι L [0, 1, 2] _ _ := s10.rotate.rotate
  have s12 := s11.prepend (u := 3) (by decide) (by simp [deg7])
  have s13 : ClassNet ι L [2, 3, 0, 1] _ _ := s12.rotate.rotate.rotate
  have s14 := s13.edge (L.period - 1)
  -- the hidden field vertex `6` of `y₂`, of degree `h − r`
  have s15 : ClassNet ι L [3, 0, 1, 2] _ _ := s14.rotate
  have s16 := s15.prepend (u := 6) (by decide) (by simp [addDeg, deg7])
  have s17 := s16.edge 1
  have s18 := ClassNet.loops hdiag (x := 6) (y := 7) (rest := [3, 0, 1, 2]) (by decide)
    ((L.period - r - 1) / 2) s17 (by simp [addDeg, deg7])
  have s19 : ClassNet ι L [6, 3, 0, 1, 2]
      (deg7 L.period L.period L.period L.period 0 (L.period - r) (L.period - r))
      (fun v => (∑ a, liftMoment L a (L.period - r) *
          ((L.core ((Function.update v 5 a) 0) ((Function.update v 5 a) 2) ^ 1 *
            L.core ((Function.update v 5 a) 0) ((Function.update v 5 a) 1) ^ (L.period - 1)) *
            L.core ((Function.update v 5 a) 5) ((Function.update v 5 a) 1) ^ 1)) *
          L.core (v 2) (v 3) ^ (L.period - 1) * L.core (v 6) (v 3) ^ 1) := by
    refine s18.congr_deg fun nm hnm => ?_
    simp at hnm
    rcases hnm with rfl | rfl | rfl | rfl | rfl <;> simp [addDeg, deg7] <;> omega
  have s20 := s19.hide_moment
  have s21 : ClassNet ι L [0, 1, 2, 3] _ _ := s20.rotate
  refine s21.congr fun v => ?_
  simp only [deg7, show (6 : ℕ) ≠ 0 from by decide, show (6 : ℕ) ≠ 1 from by decide,
    show (6 : ℕ) ≠ 2 from by decide, show (6 : ℕ) ≠ 3 from by decide,
    show (6 : ℕ) ≠ 4 from by decide, show (6 : ℕ) ≠ 5 from by decide, ite_true, ite_false]
  simp only [edgeNetValue]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 6),
    Function.update_of_ne (by decide : (1 : ℕ) ≠ 6), Function.update_of_ne (by decide : (2 : ℕ) ≠ 6),
    Function.update_of_ne (by decide : (3 : ℕ) ≠ 6), Function.update_of_ne (by decide : (5 : ℕ) ≠ 6),
    Function.update_of_ne (by decide : (0 : ℕ) ≠ 5), Function.update_of_ne (by decide : (1 : ℕ) ≠ 5),
    Function.update_of_ne (by decide : (2 : ℕ) ≠ 5)]
  have hs : (∑ x, liftMoment L x (L.period - r) *
        (L.core (v 0) (v 2) ^ 1 * L.core (v 0) (v 1) ^ (L.period - 1) * L.core x (v 1) ^ 1)) =
      L.core (v 0) (v 2) ^ 1 * L.core (v 0) (v 1) ^ (L.period - 1) *
        ∑ x, liftMoment L x (L.period - r) * L.core x (v 1) ^ 1 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hs]
  ring

/-- The edge state on its contour `[C₁, y₁, C₂, y₂]`:
`S(C₁, C₂) S̄(C₁, y₁) (Σ_x S(y₁, x) conj W_x(r)) S̄(C₂, y₂) (Σ_x S(y₂, x) conj W_x(r))`. -/
def edgeStarFn (r : ℕ) (p : Fin 4 → Fin L.order) : ℂ :=
  L.core (p 0) (p 2) * star (L.core (p 0) (p 1)) * (∑ x, L.core (p 1) x * star (liftMoment L x r)) *
    star (L.core (p 2) (p 3)) * ∑ x, L.core (p 3) x * star (liftMoment L x r)

/-- **The edge state lies in the class library** for an odd residue `r < h`. -/
theorem edgeStar_mem (hdiag : ∀ a, L.core a a = 1) {r : ℕ} (hr : Odd r) (hrh : r < L.period) :
    edgeStarFn L r ∈ (classLibrary L).values 4 := by
  have h := ClassNet.mem_classLibrary L (edge_net L hdiag r hr hrh) (by
    intro i
    fin_cases i <;> simp [deg7])
  have e : edgeStarFn L r = fun y => edgeNetValue L r (namesOf L [0, 1, 2, 3] y) := by
    funext y
    have n0 : namesOf L [0, 1, 2, 3] y 0 = y 0 := by simp [namesOf]
    have n1 : namesOf L [0, 1, 2, 3] y 1 = y 1 := by simp [namesOf]
    have n2 : namesOf L [0, 1, 2, 3] y 2 = y 2 := by simp [namesOf]
    have n3 : namesOf L [0, 1, 2, 3] y 3 = y 3 := by simp [namesOf]
    simp only [edgeStarFn, edgeNetValue, n0, n1, n2, n3, lift_core_pow_pred, liftMoment_complement L hrh.le,
      pow_one]
    have e1 : ∀ x, L.core x (y 1) = L.core (y 1) x := fun x => lift_core_symm L x (y 1)
    have e3 : ∀ x, L.core x (y 3) = L.core (y 3) x := fun x => lift_core_symm L x (y 3)
    simp only [e1, e3]
    have s1 : ∑ x, star (liftMoment L x r) * L.core (y 1) x = ∑ x, L.core (y 1) x * star (liftMoment L x r) :=
      Finset.sum_congr rfl fun x _ => mul_comm _ _
    have s3 : ∑ x, star (liftMoment L x r) * L.core (y 3) x = ∑ x, L.core (y 3) x * star (liftMoment L x r) :=
      Finset.sum_congr rfl fun x _ => mul_comm _ _
    rw [s1, s3]
  rw [e]
  exact h

/-! ### The class product of two odd letters -/

/-- The value of the self-pair net on its names `[y₂, C₂, y₁, C₁, C] = [0, 1, 2, 3, 4]`. -/
def selfPairNetValue (r : ℕ) (v : ℕ → Fin L.order) : ℂ :=
  ((L.order : ℂ) * if v 4 = v 1 then 1 else 0) ^ 1 * ((L.order : ℂ) * if v 3 = v 4 then 1 else 0) ^ 1 *
    L.core (v 2) (v 3) ^ 1 * (∑ a, liftMoment L a (L.period + r) * L.core a (v 2) ^ (L.period - 1)) *
      L.core (v 0) (v 1) ^ 1 * ∑ a, liftMoment L a (L.period + r) * L.core a (v 0) ^ (L.period - 1)

/-- **The self-pair net**: all mark degrees `h`, marks in contour order `[y₂, C₂, y₁, C₁, C] = [0, 1, 2, 3, 4]`. -/
theorem self_pair_net (hdiag : ∀ a, L.core a a = 1) (r : ℕ) (hr : Odd r) :
    ClassNet ι L [0, 1, 2, 3, 4]
      (deg7 L.period L.period L.period L.period L.period (L.period + r) (L.period + r))
      (selfPairNetValue L r) := by
  have hp := L.toPeriodicLift.two_le_period
  have hk : L.period - 1 + 2 * ((r + 1) / 2) = L.period + r := by
    obtain ⟨t, rfl⟩ := hr
    omega
  have hk3 : 2 + 2 * ((L.period - 2) / 2) = L.period := by
    obtain ⟨m, hm⟩ : 2 ∣ L.period := L.toPeriodicLift.period_even.two_dvd
    omega
  -- a twin path from `C₂ = 1` to `C = 4`
  have t0 : ClassNet ι L [1, 4] (fun _ => 0) (fun v => L.core (v 1) (v 4) ^ 0) :=
    ClassNet.base (by decide) 0 rfl rfl
  have t1 := ClassNet.attach_twins (R := []) (z := 1) (l := 4) t0 (ms := [20]) (by decide) (fun _ _ => rfl)
  -- the mark `C₁ = 3` between `C₂` and `C`, with a twin path from `C`
  have t2 : ClassNet ι L [4, 1] _ _ := t1.rotate
  have t3 := t2.prepend (u := 3) (by decide) (by simp [twinDeg, addDeg])
  have t4 : ClassNet ι L [4, 1, 3] _ _ := t3.rotate
  have t5 := ClassNet.attach_twins (z := 4) (R := [1]) (l := 3) t4 (ms := [21]) (by decide)
    (fun m hm => by simp at hm; subst hm; simp [twinDeg, addDeg])
  -- the mark `y₁ = 2` between `C₂` and `C₁`, with one edge to `C₁`
  have t6 : ClassNet ι L [3, 4, 1] _ _ := t5.rotate.rotate
  have t7 := t6.prepend (u := 2) (by decide) (by simp [twinDeg, addDeg])
  have t8 := t7.edge 1
  -- the hidden field vertex `5` of `y₁`, of degree `h + r`
  have t9 := t8.prepend (u := 5) (by decide) (by simp [twinDeg, addDeg])
  have t10 := t9.edge (L.period - 1)
  have t11 := ClassNet.loops hdiag (x := 5) (y := 7) (rest := [2, 3, 4, 1]) (by decide)
    ((r + 1) / 2) t10 (by simp [twinDeg, addDeg])
  have t12 : ClassNet ι L [5, 2, 3, 4, 1] (deg7 0 (L.period - 1) L.period 2 L.period (L.period + r) 0)
      (fun v => (L.core (v 1) (v 4) ^ 0 * ((L.order : ℂ) * if v 4 = v 1 then 1 else 0) ^ [20].length *
        ((L.order : ℂ) * if v 3 = v 4 then 1 else 0) ^ [21].length) * L.core (v 2) (v 3) ^ 1 *
          L.core (v 5) (v 2) ^ (L.period - 1)) := by
    refine t11.congr_deg fun nm hnm => ?_
    simp at hnm
    rcases hnm with rfl | rfl | rfl | rfl | rfl <;> simp [twinDeg, addDeg, deg7] <;> omega
  have t13 := t12.hide_moment
  -- the mark `y₂ = 0` between `C` and `C₂`, with one edge to `C₂`
  have t14 : ClassNet ι L [1, 2, 3, 4] _ _ := t13.rotate.rotate.rotate
  have t15 := t14.prepend (u := 0) (by decide) (by simp [deg7])
  have t16 := t15.edge 1
  -- the hidden field vertex `6` of `y₂`, of degree `h + r`
  have t17 := t16.prepend (u := 6) (by decide) (by simp [addDeg, deg7])
  have t18 := t17.edge (L.period - 1)
  have t19 := ClassNet.loops hdiag (x := 6) (y := 7) (rest := [0, 1, 2, 3, 4]) (by decide)
    ((r + 1) / 2) t18 (by simp [addDeg, deg7])
  have t20 : ClassNet ι L [6, 0, 1, 2, 3, 4]
      (deg7 L.period L.period L.period 2 L.period (L.period + r) (L.period + r))
      (fun v => (∑ a, liftMoment L a (L.period + r) *
          ((L.core ((Function.update v 5 a) 1) ((Function.update v 5 a) 4) ^ 0 *
            ((L.order : ℂ) * if (Function.update v 5 a) 4 = (Function.update v 5 a) 1 then 1 else 0) ^ [20].length *
            ((L.order : ℂ) * if (Function.update v 5 a) 3 = (Function.update v 5 a) 4 then 1 else 0) ^ [21].length) *
            L.core ((Function.update v 5 a) 2) ((Function.update v 5 a) 3) ^ 1 *
            L.core ((Function.update v 5 a) 5) ((Function.update v 5 a) 2) ^ (L.period - 1))) *
          L.core (v 0) (v 1) ^ 1 * L.core (v 6) (v 0) ^ (L.period - 1)) := by
    refine t19.congr_deg fun nm hnm => ?_
    simp at hnm
    rcases hnm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [addDeg, deg7] <;> omega
  have t21 := t20.hide_moment
  -- loops at `C₁ = 3`
  have t22 : ClassNet ι L [3, 4, 0, 1, 2] _ _ := t21.rotate.rotate.rotate
  have t23 := ClassNet.loops hdiag (x := 3) (y := 7) (rest := [4, 0, 1, 2]) (by decide)
    ((L.period - 2) / 2) t22 (by simp [deg7])
  have t24 : ClassNet ι L [0, 1, 2, 3, 4] _ _ := t23.rotate.rotate
  refine (t24.congr fun v => ?_).congr_deg fun nm hnm => ?_
  · simp only [deg7, show (6 : ℕ) ≠ 0 from by decide, show (6 : ℕ) ≠ 1 from by decide,
      show (6 : ℕ) ≠ 2 from by decide, show (6 : ℕ) ≠ 3 from by decide,
      show (6 : ℕ) ≠ 4 from by decide, show (6 : ℕ) ≠ 5 from by decide, ite_true, ite_false]
    simp only [selfPairNetValue, List.length_cons, List.length_nil, zero_add, pow_zero, one_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 6),
      Function.update_of_ne (by decide : (1 : ℕ) ≠ 6), Function.update_of_ne (by decide : (2 : ℕ) ≠ 6),
      Function.update_of_ne (by decide : (3 : ℕ) ≠ 6), Function.update_of_ne (by decide : (4 : ℕ) ≠ 6),
      Function.update_of_ne (by decide : (5 : ℕ) ≠ 6), Function.update_of_ne (by decide : (1 : ℕ) ≠ 5),
      Function.update_of_ne (by decide : (2 : ℕ) ≠ 5), Function.update_of_ne (by decide : (3 : ℕ) ≠ 5),
      Function.update_of_ne (by decide : (4 : ℕ) ≠ 5)]
    have hs : (∑ x, liftMoment L x (L.period + r) *
          (((L.order : ℂ) * if v 4 = v 1 then 1 else 0) ^ 1 * ((L.order : ℂ) * if v 3 = v 4 then 1 else 0) ^ 1 *
            L.core (v 2) (v 3) ^ 1 * L.core x (v 2) ^ (L.period - 1))) =
        ((L.order : ℂ) * if v 4 = v 1 then 1 else 0) ^ 1 * ((L.order : ℂ) * if v 3 = v 4 then 1 else 0) ^ 1 *
          L.core (v 2) (v 3) ^ 1 * ∑ x, liftMoment L x (L.period + r) * L.core x (v 2) ^ (L.period - 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [hs]
    ring
  · simp at hnm
    rcases hnm with rfl | rfl | rfl | rfl | rfl <;> simp [deg7]
    omega

/-- The class product of two odd letters on its contour `[y₂, C₂, y₁, C₁, C]`:
`[C₂ = C] [C₁ = C] S(C, y₁) (Σ_x S̄(y₁, x) W_x(r)) S(C, y₂) (Σ_x S̄(y₂, x) W_x(r))`. -/
def selfPairStarFn (r : ℕ) (p : Fin 5 → Fin L.order) : ℂ :=
  (if p 1 = p 4 ∧ p 3 = p 4 then 1 else 0) * L.core (p 4) (p 2) *
    (∑ x, star (L.core (p 2) x) * liftMoment L x r) * L.core (p 4) (p 0) *
      ∑ x, star (L.core (p 0) x) * liftMoment L x r

/-- **The class product of two odd letters lies in the class library** for an odd residue `r < h`. -/
theorem selfPairStar_mem (hdiag : ∀ a, L.core a a = 1) {r : ℕ} (hr : Odd r) (hrh : r < L.period) :
    selfPairStarFn L r ∈ (classLibrary L).values 5 := by
  have h := ClassNet.mem_classLibrary L (self_pair_net L hdiag r hr) (by
    intro i
    fin_cases i <;> simp [deg7])
  have hn : (L.order : ℂ) ≠ 0 := by exact_mod_cast L.order_pos.ne'
  have hmod : ∀ a, liftMoment L a (L.period + r) = liftMoment L a r := fun a => by
    rw [← liftMoment_mod L L.toPeriodicLift.rowPhase_pow_period a (L.period + r),
      Nat.add_mod_left, Nat.mod_eq_of_lt hrh]
  have e : selfPairStarFn L r = ((L.order : ℂ) ^ 2)⁻¹ •
      fun y => selfPairNetValue L r (namesOf L [0, 1, 2, 3, 4] y) := by
    funext y
    have n0 : namesOf L [0, 1, 2, 3, 4] y 0 = y 0 := by simp [namesOf]
    have n1 : namesOf L [0, 1, 2, 3, 4] y 1 = y 1 := by simp [namesOf]
    have n2 : namesOf L [0, 1, 2, 3, 4] y 2 = y 2 := by simp [namesOf]
    have n3 : namesOf L [0, 1, 2, 3, 4] y 3 = y 3 := by simp [namesOf]
    have n4 : namesOf L [0, 1, 2, 3, 4] y 4 = y 4 := by simp [namesOf]
    simp only [Pi.smul_apply, smul_eq_mul, selfPairNetValue, selfPairStarFn, n0, n1, n2, n3, n4, hmod,
      lift_core_pow_pred, pow_one]
    by_cases h41 : y 4 = y 1
    · by_cases h34 : y 3 = y 4
      · have hc : y 1 = y 4 ∧ y 3 = y 4 := ⟨h41.symm, h34⟩
        rw [ite_eq_left hc, ite_eq_left h41, ite_eq_left h34, h34, ← h41]
        have e2 : ∀ x, star (L.core x (y 2)) = star (L.core (y 2) x) := fun x => by
          rw [lift_core_symm L x (y 2)]
        have e0 : ∀ x, star (L.core x (y 0)) = star (L.core (y 0) x) := fun x => by
          rw [lift_core_symm L x (y 0)]
        simp only [e2, e0, lift_core_symm L (y 2) (y 4), lift_core_symm L (y 0) (y 4)]
        have s2 : ∑ x, liftMoment L x r * star (L.core (y 2) x) = ∑ x, star (L.core (y 2) x) * liftMoment L x r :=
          Finset.sum_congr rfl fun x _ => mul_comm _ _
        have s0 : ∑ x, liftMoment L x r * star (L.core (y 0) x) = ∑ x, star (L.core (y 0) x) * liftMoment L x r :=
          Finset.sum_congr rfl fun x _ => mul_comm _ _
        rw [s2, s0]
        field_simp
      · have hc : ¬ (y 1 = y 4 ∧ y 3 = y 4) := fun h => h34 h.2
        simp only [hc, h34, ite_false]; simp
    · have hc : ¬ (y 1 = y 4 ∧ y 3 = y 4) := fun h => h41 h.1.symm
      simp only [hc, h41, ite_false]; simp
  rw [e]
  exact classLibrary_smul L h (inv_ne_zero (pow_ne_zero _ hn))

end SymPlGH.Evaluation.Ordinary
