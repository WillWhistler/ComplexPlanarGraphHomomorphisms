module

public import SymPlGH.Evaluation.Ordinary.ClassWeights
public import SymPlGH.Evaluation.Parity.ClassLoop
public import SymPlGH.Evaluation.Ordinary.Ranges

/-!
# The odd field state in the class library

See Section 17. For an odd residue `r` the host state of the odd field
`W(r)` is, up to a nonzero scale, the binary
`S̄(a, b) W_a(r) Σ_x S(b, x) conj W_x(r)`.
It is the value of a plane net with two marks: `h − 1` edges between the marks, a hidden class vertex
joined to the second mark by one edge and closed with `h − r − 1` further degree from loops (its
moment is `W(h − r) = conj W(r)`), a weight leaf of `r` twin paths at the first mark, and
`(1 + r) / 2` loops there. Both mark degrees are then multiples of the period (`oddFieldState_mem`).
With a leaf of residue `r'` in place of `r` the same net places the line state
`T* vec(W(r') W(r)*)` (`oddLineState_mem`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly
open scoped BigOperators

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : OrdinaryLift fun x y => ι (M x y)}

/-- **Loops at the first mark**: `k` loops add `2k` to its degree and keep the class value. -/
theorem ClassNet.loops (hdiag : ∀ a, L.core a a = 1) {x y : ℕ} {rest : List ℕ}
    (hy : y ∉ x :: rest) : ∀ (k : ℕ) {d : ℕ → ℕ} {g : (ℕ → Fin L.order) → ℂ},
    ClassNet ι L (x :: rest) d g → d y = 0 →
      ClassNet ι L (x :: rest) (fun nm => if nm = x then d x + 2 * k else d nm) g
  | 0, d, g, h, _ => h.congr_deg fun nm _ => by split_ifs with e <;> simp [e]
  | k + 1, d, g, h, hdy => by
    have hyx : y ≠ x := fun e => hy (e ▸ List.mem_cons_self)
    have h1 := ClassNet.loops hdiag hy k h hdy
    have h2 := h1.loop hdiag hy (by simp [hyx, hdy])
    exact h2.congr_deg fun nm _ => by
      by_cases e : nm = x
      · subst e; simp; ring
      · simp [e]

variable (L)

/-- The conjugate of a class moment is the moment of the complementary residue. -/
theorem liftMoment_complement {r : ℕ} (hr : r ≤ L.period) (a : Fin L.order) :
    liftMoment L a (L.period - r) = star (liftMoment L a r) := by
  unfold liftMoment
  rw [star_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs
  · have hu := phase_unit L x r
    have hp : L.rowPhase x ^ (L.period - r) * L.rowPhase x ^ r = 1 := by
      rw [← pow_add, Nat.sub_add_cancel hr, L.toPeriodicLift.rowPhase_pow_period]
    have hne : L.rowPhase x ^ r ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hp; exact zero_ne_one hp
    exact mul_right_cancel₀ hne (hp.trans hu.symm)
  · simp

/-- The base degrees of the field-state net: `h − 1` at both marks. -/
def fieldBaseDeg : ℕ → ℕ := fun nm => if nm = 0 ∨ nm = 1 then L.period - 1 else 0

/-- **The odd line state is a plane class net** (hidden residue `r`, leaf residue `r'`) with both
mark degrees multiples of the period. -/
theorem odd_line_net (hdiag : ∀ a, L.core a a = 1) (r : ℕ) {r' : ℕ} (hr' : Odd r') :
    ClassNet ι L [0, 1]
      (fun nm => if nm = 0 then L.period * (1 + r') else if nm = 1 then L.period else 0)
      (fun v => (∑ a, liftMoment L a (1 + 2 * ((L.period - r - 1) / 2)) *
          (L.core (v 1) (v 0) ^ (L.period - 1) * L.core a (v 1) ^ 1)) *
        ((L.order : ℂ) ^ (freshNames 10 r').length * liftMoment L (v 0) (freshNames 10 r').length)) := by
  have hp := L.toPeriodicLift.two_le_period
  have s0 : ClassNet ι L [1, 0] (fieldBaseDeg L) (fun v => L.core (v 1) (v 0) ^ (L.period - 1)) :=
    ClassNet.base (by decide) (L.period - 1) (by simp [fieldBaseDeg]) (by simp [fieldBaseDeg])
  have s1 := s0.prepend (u := 2) (by decide) (by simp [fieldBaseDeg])
  have s2 := s1.edge 1
  have s3 := ClassNet.loops hdiag (x := 2) (y := 5) (rest := [1, 0]) (by decide)
    ((L.period - r - 1) / 2) s2 (by simp [addDeg, fieldBaseDeg])
  have s4 := s3.hide_moment
  have s5 := s4.rotate
  have s5' : ClassNet ι L [0, 1] (fun nm => if nm = 0 then L.period - 1 else if nm = 1 then L.period else 0)
      (fun v => ∑ a, liftMoment L a (1 + 2 * ((L.period - r - 1) / 2)) *
        (L.core (v 1) (v 0) ^ (L.period - 1) * L.core a (v 1) ^ 1)) := by
    refine (s5.congr fun v => ?_).congr_deg fun nm hnm => ?_
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 2),
        Function.update_of_ne (by decide : (0 : ℕ) ≠ 2)]
      simp only [ite_true, addDeg, fieldBaseDeg]
      norm_num
    · simp at hnm
      rcases hnm with rfl | rfl
      · simp [addDeg, fieldBaseDeg]
      · simp [addDeg, fieldBaseDeg]; omega
  have hnd : (freshNames 10 r' ++ 3 :: 0 :: [1]).Nodup := by
    rw [List.nodup_append]
    refine ⟨freshNames_nodup _ _, by decide, ?_⟩
    intro a ha b hb
    have := (mem_freshNames ha).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> omega
  have hr1 : freshNames 10 r' ≠ [] := by
    intro e
    have := congrArg List.length e
    rw [freshNames_length] at this
    obtain ⟨t, rfl⟩ := hr'
    simp at this
  have s6 := s5'.weight_leaf (l := 3) (by simp) hnd (fun m hm => by
    have := (mem_freshNames hm).1
    split_ifs <;> omega) hr1
  have s7 := ClassNet.loops hdiag (x := 0) (y := 5) (rest := [1]) (by decide) ((1 + r') / 2) s6 (by
    rw [twinDeg_other (L := L) _ 0 3 (fun h => by have := (mem_freshNames h).1; omega)
      (by decide) (by decide)]
    simp)
  refine s7.congr_deg fun nm hnm => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hnm
  obtain ⟨t, rfl⟩ := hr'
  obtain ⟨m, hm⟩ : ∃ m, L.period = m + 1 := ⟨L.period - 1, by omega⟩
  rcases hnm with rfl | rfl
  · simp only [ite_true]
    rw [twinDeg_mark (L := L) _ (by decide) (fun h => by have := (mem_freshNames h).1; omega),
      freshNames_length]
    simp only [ite_true, hm, Nat.add_sub_cancel]
    have : (1 + (2 * t + 1)) / 2 = t + 1 := by omega
    rw [this]; ring
  · simp only [show (1 : ℕ) ≠ 0 from by decide, ite_false, ite_true]
    rw [twinDeg_other (L := L) _ 0 3 (fun h => by have := (mem_freshNames h).1; omega)
      (by decide) (by decide)]
    simp

/-- **The odd line state lies in the class library**: for odd residues `r, r'`,
`S̄(a, b) W_a(r') Σ_x S(b, x) conj W_x(r)`, the host state `T* vec(W(r') W(r)*)`. -/
theorem oddLineState_mem (hdiag : ∀ a, L.core a a = 1) {r r' : ℕ} (hr : Odd r) (hr' : Odd r')
    (hrh : r < L.period) :
    (fun y : Fin 2 → Fin L.order => star (L.core (y 0) (y 1)) * liftMoment L (y 0) r' *
      ∑ x, L.core (y 1) x * star (liftMoment L x r)) ∈ (classLibrary L).values 2 := by
  have h := ClassNet.mem_classLibrary L (odd_line_net L hdiag r hr') (by
    intro i
    fin_cases i
    · show L.period ∣ (if (0 : ℕ) = 0 then L.period * (1 + r') else _)
      simp
    · show L.period ∣ (if (1 : ℕ) = 0 then _ else if (1 : ℕ) = 1 then L.period else 0)
      simp)
  have hn : (L.order : ℂ) ≠ 0 := by exact_mod_cast L.order_pos.ne'
  have hk : 1 + 2 * ((L.period - r - 1) / 2) = L.period - r := by
    obtain ⟨t, rfl⟩ := hr
    have hev : 2 ∣ L.period := L.toPeriodicLift.period_even.two_dvd
    obtain ⟨m, hm⟩ := hev
    omega
  have e : (fun y : Fin 2 → Fin L.order => star (L.core (y 0) (y 1)) * liftMoment L (y 0) r' *
      ∑ x, L.core (y 1) x * star (liftMoment L x r)) =
      ((L.order : ℂ) ^ r')⁻¹ • fun y => (∑ a, liftMoment L a (1 + 2 * ((L.period - r - 1) / 2)) *
          (L.core (namesOf L [0, 1] y 1) (namesOf L [0, 1] y 0) ^ (L.period - 1) *
            L.core a (namesOf L [0, 1] y 1) ^ 1)) *
        ((L.order : ℂ) ^ (freshNames 10 r').length *
          liftMoment L (namesOf L [0, 1] y 0) (freshNames 10 r').length) := by
    funext y
    have n0 : namesOf L [0, 1] y 0 = y 0 := by simp [namesOf]
    have n1 : namesOf L [0, 1] y 1 = y 1 := by simp [namesOf]
    rw [Pi.smul_apply, smul_eq_mul, n0, n1, freshNames_length, hk, lift_core_pow_pred,
      lift_core_symm L (y 1) (y 0)]
    simp only [pow_one]
    simp only [liftMoment_complement L hrh.le, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [lift_core_symm L a (y 1)]
    field_simp
  rw [e]
  exact classLibrary_smul L h (inv_ne_zero (pow_ne_zero _ hn))

/-- **The odd field state lies in the class library**: for an odd residue `r`,
`S̄(a, b) W_a(r) Σ_x S(b, x) conj W_x(r)`, the host state `T* vec Q_f` of `f = W(r)` up to scale. -/
theorem oddFieldState_mem (hdiag : ∀ a, L.core a a = 1) {r : ℕ} (hr : Odd r)
    (hrh : r < L.period) :
    (fun y : Fin 2 → Fin L.order => star (L.core (y 0) (y 1)) * liftMoment L (y 0) r *
      ∑ x, L.core (y 1) x * star (liftMoment L x r)) ∈ (classLibrary L).values 2 :=
  oddLineState_mem L hdiag hr hr hrh

end SymPlGH.Evaluation.Ordinary
