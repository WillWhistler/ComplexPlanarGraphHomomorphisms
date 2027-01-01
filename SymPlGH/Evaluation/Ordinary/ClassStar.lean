module

public import SymPlGH.Evaluation.Ordinary.ClassFieldState

/-!
# The split star in the class library

See Section 17. The tilde of the split on the odd strand,
read on its contour `[b, a, a', b', c]` (the inputs reversed, then the outputs), is the star around
one class vertex: `[a' = a] [c = a] S(a, b) φ̄(b) S̄(a, b') φ(b')` with the field vectors
`φ̄(b) ∝ Σ_x S̄(b, x) W_x(r)` and `φ(b') ∝ Σ_x S(b', x) conj W_x(r)`. It is the value of a plane class
net: two twin paths from `a` to `c`, the mark `b` inserted between them with one edge to `a` and a
hidden field vertex, the mark `a'` inserted between `a` and `c` with one twin path to `a`, the mark
`b'` between `a'` and `c` with `h − 1` edges to `a'` and a hidden field vertex, and loops at `c` and
`a'` (`split_star_net`, `splitStar_mem`).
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

/-- Degrees on the names `0, …, 6`, zero elsewhere. -/
def deg7 (e0 e1 e2 e3 e4 e5 e6 : ℕ) : ℕ → ℕ := fun nm =>
  if nm = 0 then e0 else if nm = 1 then e1 else if nm = 2 then e2 else if nm = 3 then e3
  else if nm = 4 then e4 else if nm = 5 then e5 else if nm = 6 then e6 else 0

/-- Closing a degree goal of the star nets. -/
macro "deg_close" : tactic => `(tactic| first
  | (simp [twinDeg, addDeg, deg7]; done)
  | (simp [twinDeg, addDeg, deg7]; omega))

/-- First stage: two twin paths between `a = 1` and `c = 4`. -/
theorem split_stage1 :
    ClassNet ι L [1, 4] (deg7 0 (2 * (L.period - 1)) 0 0 2 0 0)
      (fun v => ((L.order : ℂ) * if v 4 = v 1 then 1 else 0) ^ 2) := by
  have s0 : ClassNet ι L [1, 4] (fun _ => 0) (fun v => L.core (v 1) (v 4) ^ 0) :=
    ClassNet.base (by decide) 0 rfl rfl
  have s1 := ClassNet.attach_twins (R := []) (z := 1) (l := 4) s0 (ms := [20, 21]) (by decide)
    (fun _ _ => rfl)
  refine (s1.congr fun v => by simp).congr_deg fun nm hnm => ?_
  simp at hnm
  rcases hnm with rfl | rfl <;> deg_close

/-- Second stage: the mark `b = 0` between `c` and `a`, one edge to `a`, and its hidden field
vertex `5` of degree `h + r`. -/
theorem split_stage2 (hdiag : ∀ a, L.core a a = 1) (r : ℕ) (hr : Odd r) :
    ClassNet ι L [0, 1, 4] (deg7 L.period (2 * L.period - 1) 0 0 2 0 0)
      (fun v => ((L.order : ℂ) * if v 4 = v 1 then 1 else 0) ^ 2 * L.core (v 0) (v 1) ^ 1 *
        ∑ a, liftMoment L a (L.period + r) * L.core a (v 0) ^ (L.period - 1)) := by
  have hp := L.toPeriodicLift.two_le_period
  have s1 := (split_stage1 L).prepend (u := 0) (by decide) (by simp [deg7])
  have s2 := s1.edge 1
  have s3 := s2.prepend (u := 5) (by decide) (by simp [addDeg, deg7])
  have s4 := s3.edge (L.period - 1)
  have s5 := ClassNet.loops hdiag (x := 5) (y := 7) (rest := [0, 1, 4]) (by decide) ((r + 1) / 2)
    s4 (by simp [addDeg, deg7])
  have s6 : ClassNet ι L [5, 0, 1, 4] (deg7 L.period (2 * L.period - 1) 0 0 2 (L.period + r) 0)
      (fun v => ((L.order : ℂ) * if v 4 = v 1 then 1 else 0) ^ 2 * L.core (v 0) (v 1) ^ 1 *
        L.core (v 5) (v 0) ^ (L.period - 1)) := by
    refine s5.congr_deg fun nm hnm => ?_
    simp at hnm
    obtain ⟨t, rfl⟩ := hr
    have : (2 * t + 1 + 1) / 2 = t + 1 := by omega
    rcases hnm with rfl | rfl | rfl | rfl <;> simp [addDeg, deg7, this] <;> omega
  have s7 := s6.hide_moment
  refine (s7.congr fun v => ?_).congr_deg fun nm hnm => ?_
  · simp only [deg7, ite_true, show (5 : ℕ) ≠ 0 from by decide, show (5 : ℕ) ≠ 1 from by decide,
      show (5 : ℕ) ≠ 2 from by decide, show (5 : ℕ) ≠ 3 from by decide,
      show (5 : ℕ) ≠ 4 from by decide, ite_false]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 5),
      Function.update_of_ne (by decide : (1 : ℕ) ≠ 5), Function.update_of_ne (by decide : (4 : ℕ) ≠ 5)]
    ring
  · simp at hnm
    rcases hnm with rfl | rfl | rfl <;> simp [deg7]


/-- The value of the split star net on its names. -/
def splitStarValue (r : ℕ) (v : ℕ → Fin L.order) : ℂ :=
  ((L.order : ℂ) * if v 4 = v 1 then 1 else 0) ^ 2 * L.core (v 0) (v 1) ^ 1 *
    (∑ a, liftMoment L a (L.period + r) * L.core a (v 0) ^ (L.period - 1)) *
      ((L.order : ℂ) * if v 1 = v 2 then 1 else 0) ^ 1 * L.core (v 2) (v 3) ^ (L.period - 1) *
        ∑ a, liftMoment L a (L.period - r) * L.core a (v 3) ^ 1

/-- Third stage: the mark `a' = 2` between `a` and `c` with one twin path to `a`, the mark
`b' = 3` between `a'` and `c` with `h − 1` edges to `a'`, and its hidden field vertex `6` of degree
`h − r`. -/
theorem split_stage3 (hdiag : ∀ a, L.core a a = 1) (r : ℕ) (hr : Odd r) (hrh : r < L.period) :
    ClassNet ι L [3, 4, 0, 1, 2]
      (deg7 L.period (2 * L.period) (2 * L.period - 2) L.period 2 0 0) (splitStarValue L r) := by
  have hp := L.toPeriodicLift.two_le_period
  have s0 := split_stage2 L hdiag r hr
  have t1 : ClassNet ι L [1, 4, 0] _ _ := s0.rotate
  have t2 : ClassNet ι L [4, 0, 1] _ _ := t1.rotate
  have t3 := t2.prepend (u := 2) (by decide) (by simp [deg7])
  have t4 := ClassNet.attach_twins (z := 2) (R := [4, 0]) (l := 1) t3 (ms := [30]) (by decide)
    (fun m hm => by simp at hm; subst hm; simp [deg7])
  have t5 : ClassNet ι L [4, 0, 1, 2] _ _ := t4.rotate
  have t6 := t5.prepend (u := 3) (by decide) (by simp [twinDeg, addDeg, deg7])
  have t7 : ClassNet ι L [2, 3, 4, 0, 1] _ _ := ((t6.rotate.rotate.rotate.rotate :
    ClassNet ι L ([2, 3] ++ [4, 0, 1]) _ _))
  have t8 := t7.edge (L.period - 1)
  have t9 : ClassNet ι L [3, 4, 0, 1, 2] _ _ := t8.rotate
  have t10 := t9.prepend (u := 6) (by decide) (by simp [twinDeg, addDeg, deg7])
  have t11 := t10.edge 1
  have t12 := ClassNet.loops hdiag (x := 6) (y := 7) (rest := [3, 4, 0, 1, 2]) (by decide)
    ((L.period - r - 1) / 2) t11 (by simp [twinDeg, addDeg, deg7])
  have hk : 1 + 2 * ((L.period - r - 1) / 2) = L.period - r := by
    obtain ⟨t, rfl⟩ := hr
    obtain ⟨m, hm⟩ : 2 ∣ L.period := L.toPeriodicLift.period_even.two_dvd
    omega
  have t13 : ClassNet ι L [6, 3, 4, 0, 1, 2]
      (deg7 L.period (2 * L.period) (2 * L.period - 2) L.period 2 0 (L.period - r))
      (fun v => ((((L.order : ℂ) * if v 4 = v 1 then 1 else 0) ^ 2 * L.core (v 0) (v 1) ^ 1 *
          (∑ a, liftMoment L a (L.period + r) * L.core a (v 0) ^ (L.period - 1))) *
            ((L.order : ℂ) * if v 1 = v 2 then 1 else 0) ^ [30].length) *
          L.core (v 2) (v 3) ^ (L.period - 1) * L.core (v 6) (v 3) ^ 1) := by
    refine t12.congr_deg fun nm hnm => ?_
    simp at hnm
    rcases hnm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [twinDeg, addDeg, deg7] <;> omega
  have t14 := t13.hide_moment
  refine (t14.congr fun v => ?_).congr_deg fun nm hnm => ?_
  · simp only [deg7, show (6 : ℕ) ≠ 0 from by decide, show (6 : ℕ) ≠ 1 from by decide,
      show (6 : ℕ) ≠ 2 from by decide, show (6 : ℕ) ≠ 3 from by decide,
      show (6 : ℕ) ≠ 4 from by decide, show (6 : ℕ) ≠ 5 from by decide, ite_true, ite_false]
    simp only [splitStarValue]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 6),
      Function.update_of_ne (by decide : (1 : ℕ) ≠ 6), Function.update_of_ne (by decide : (2 : ℕ) ≠ 6),
      Function.update_of_ne (by decide : (3 : ℕ) ≠ 6), Function.update_of_ne (by decide : (4 : ℕ) ≠ 6),
      Function.update_of_ne (by decide : (5 : ℕ) ≠ 6)]
    simp only [List.length_cons, List.length_nil, zero_add]
    ring
  · simp at hnm
    rcases hnm with rfl | rfl | rfl | rfl | rfl <;> simp [deg7]


/-- **The split star net**: all mark degrees multiples of the period, marks in contour order
`[b, a, a', b', c] = [0, 1, 2, 3, 4]`. -/
theorem split_star_net (hdiag : ∀ a, L.core a a = 1) (r : ℕ) (hr : Odd r) (hrh : r < L.period) :
    ClassNet ι L [0, 1, 2, 3, 4]
      (deg7 L.period (2 * L.period) (2 * L.period) L.period L.period 0 0) (splitStarValue L r) := by
  have hp := L.toPeriodicLift.two_le_period
  have u0 := split_stage3 L hdiag r hr hrh
  have u1 : ClassNet ι L [4, 0, 1, 2, 3] _ _ := u0.rotate
  have u2 := ClassNet.loops hdiag (x := 4) (y := 7) (rest := [0, 1, 2, 3]) (by decide)
    ((L.period - 2) / 2) u1 (by simp [deg7])
  have u3 : ClassNet ι L [2, 3, 4, 0, 1] _ _ := u2.rotate.rotate.rotate
  have u4 := ClassNet.loops hdiag (x := 2) (y := 7) (rest := [3, 4, 0, 1]) (by decide) 1 u3
    (by simp [deg7])
  have u5 : ClassNet ι L [0, 1, 2, 3, 4] _ _ := u4.rotate.rotate.rotate
  refine u5.congr_deg fun nm hnm => ?_
  obtain ⟨m, hm⟩ : 2 ∣ L.period := L.toPeriodicLift.period_even.two_dvd
  simp at hnm
  rcases hnm with rfl | rfl | rfl | rfl | rfl <;> simp [deg7] <;> omega

/-- The split star on its contour `[b, a, a', b', c]`:
`[a' = a] [c = a] S(a, b) (Σ_x S̄(b, x) W_x(r)) S̄(a, b') (Σ_x S(b', x) conj W_x(r))`. -/
def splitStarFn (r : ℕ) (p : Fin 5 → Fin L.order) : ℂ :=
  (if p 2 = p 1 ∧ p 4 = p 1 then 1 else 0) * L.core (p 1) (p 0) *
    (∑ x, star (L.core (p 0) x) * liftMoment L x r) * star (L.core (p 1) (p 3)) *
      ∑ x, L.core (p 3) x * star (liftMoment L x r)

/-- **The split star lies in the class library** for an odd residue `r < h`. -/
theorem splitStar_mem (hdiag : ∀ a, L.core a a = 1) {r : ℕ} (hr : Odd r) (hrh : r < L.period) :
    splitStarFn L r ∈ (classLibrary L).values 5 := by
  have h := ClassNet.mem_classLibrary L (split_star_net L hdiag r hr hrh) (by
    intro i
    fin_cases i <;> simp [deg7])
  have hn : (L.order : ℂ) ≠ 0 := by exact_mod_cast L.order_pos.ne'
  have hmod : ∀ a, liftMoment L a (L.period + r) = liftMoment L a r := fun a => by
    rw [← liftMoment_mod L L.toPeriodicLift.rowPhase_pow_period a (L.period + r),
      Nat.add_mod_left, Nat.mod_eq_of_lt hrh]
  have e : splitStarFn L r = ((L.order : ℂ) ^ 3)⁻¹ •
      fun y => splitStarValue L r (namesOf L [0, 1, 2, 3, 4] y) := by
    funext y
    have n0 : namesOf L [0, 1, 2, 3, 4] y 0 = y 0 := by simp [namesOf]
    have n1 : namesOf L [0, 1, 2, 3, 4] y 1 = y 1 := by simp [namesOf]
    have n2 : namesOf L [0, 1, 2, 3, 4] y 2 = y 2 := by simp [namesOf]
    have n3 : namesOf L [0, 1, 2, 3, 4] y 3 = y 3 := by simp [namesOf]
    have n4 : namesOf L [0, 1, 2, 3, 4] y 4 = y 4 := by simp [namesOf]
    simp only [Pi.smul_apply, smul_eq_mul, splitStarValue, splitStarFn, n0, n1, n2, n3, n4, hmod,
      lift_core_pow_pred, liftMoment_complement L hrh.le, pow_one]
    by_cases h41 : y 4 = y 1
    · by_cases h12 : y 1 = y 2
      · rw [← h12, h41]
        simp only [and_self, ite_true, one_pow, mul_one]
        have e1 : ∀ x, star (L.core x (y 0)) = star (L.core (y 0) x) := fun x => by
          rw [lift_core_symm L x (y 0)]
        have e2 : ∀ x, L.core x (y 3) = L.core (y 3) x := fun x => lift_core_symm L x (y 3)
        simp only [e1, e2, lift_core_symm L (y 0) (y 1)]
        simp only [Finset.mul_sum, Finset.sum_mul]
        field_simp
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      · have hc : ¬ (y 2 = y 1 ∧ y 4 = y 1) := fun h => h12 h.1.symm
        simp only [hc, h12, ite_false]; simp
    · have hc : ¬ (y 2 = y 1 ∧ y 4 = y 1) := fun h => h41 h.2
      simp only [hc, h41, ite_false]; simp
  rw [e]
  exact classLibrary_smul L h (inv_ne_zero (pow_ne_zero _ hn))


end SymPlGH.Evaluation.Ordinary
