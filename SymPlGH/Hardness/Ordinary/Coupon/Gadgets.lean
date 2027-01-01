module

public import SymPlGH.Hardness.Ordinary.Coupon.Lists
public import SymPlGH.Hardness.Ordinary.Coupon.Corr

@[expose] public section

attribute [local simp] Function.swap

/-!
# The basic gadgets of the coupon on lists of class labels

Lemma 38.1, Lemmas 37.1 and 38.2.

* `GList.edge`, `GList.conjEdge`, `GList.oInd`, `GList.loop`: the edge `S`
  (exponents one), the conjugate edge `S̄` (`period - 1` parallel edges),
  the `O`-indicator (an approximable even binary, taken as a hypothesis of
  the coupon) and a loop.
* `classMoment_period`: an inner vertex of exponent divisible by the period
  carries the class size.
* `GList.qo`: the odd passage `Q^o` of Lemma 37.1, the even four-cycle
  `S, S̄, S, S̄` with `O`-legs at the vertices `2, 4`, the chord `S` between
  the ports `1, 3` and loops at the port `1`, read on the word
  `[z₂, y₁, z₄, y₃]`; its value is
  `κ_Q γ(y₁) γ(y₃) [b(y₁) = b(y₃)] U(a₁, k) conj U(a₁, l) conj U(a₃, k) U(a₃, l)`
  with `k, l` the outer labels of `z₂, z₄` (`qoValue_eq`).
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Coupon

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary.NoPump
open scoped BigOperators ComplexConjugate

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

/-- The moment of an exponent divisible by the period is the class size. -/
theorem classMoment_period {n : ℕ} (hn : n % L.period = 0) (c : Fin L.order) :
    classMoment L n c = L.rowSize := by
  unfold classMoment
  have : ∀ x : Fin q, L.rowPhase x ^ n = 1 := fun x => by
    rw [phase_pow_mod P L x n, hn, pow_zero]
  simp only [this, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h := L.row_card c
  rw [Fintype.card_subtype] at h
  exact_mod_cast h

/-- The period of the lift is even. -/
theorem period_even : L.period % 2 = 0 := Nat.even_iff.mp L.toPeriodicLift.period_even

/-- `1 + (p - 1) = p` for the period `p`. -/
theorem period_sub_one_add : 1 + (L.period - 1) = L.period := by
  have := L.toPeriodicLift.two_le_period; omega

/-- A fixed class label, the default of list readings. -/
def c0 (L : OrdLift P) : Fin L.order := ⟨0, L.order_pos⟩

namespace GList

/-- A binary class tensor on two marks, read on lists. -/
def bin (F : Fin L.order → Fin L.order → ℂ) (l : List (Fin L.order)) : ℂ :=
  F (l.getD 0 (c0 L)) (l.getD 1 (c0 L))

/-- A graded approximable binary gives a graded list tensor with the same exponents. -/
theorem bin_mem {F : Fin L.order → Fin L.order → ℂ} {e : ℕ → ℕ}
    (h : (fun x : Fin 2 → Fin L.order => F (x 0) (x 1)) ∈ gradedApprox P L 2 (fun j => e j)) :
    bin F ∈ GList P L 2 e := by
  refine gradedApprox.congr h fun x => ?_
  simp [bin]

/-- The edge. -/
theorem edge : bin (fun a b => L.core a b) ∈ GList P L 2 (fun _ => 1) :=
  bin_mem (gradedActual.scaled gradedActual_edge)

/-- The conjugate edge. -/
theorem conjEdge : bin (fun a b => conj (L.core a b)) ∈ GList P L 2 (fun _ => L.period - 1) :=
  bin_mem (gradedActual.scaled gradedActual_conjEdge)

/-- An approximable even binary. -/
theorem even_bin {F : Fin L.order → Fin L.order → ℂ}
    (h : (fun x : Fin 2 → Fin L.order => F (x 0) (x 1)) ∈ ApproxEven P L 2) :
    bin F ∈ GList P L 2 (fun _ => 0) :=
  bin_mem ((gradedApprox_zero_iff _).mpr h)

/-- A loop at one mark. -/
theorem loop (hdiag : ∀ a, L.core a a = 1) :
    (fun _ : List (Fin L.order) => (1 : ℂ)) ∈ GList P L 1 (fun _ => 2) :=
  gradedActual.scaled (gradedActual_loop hdiag)

/-! ### Half of the four-cycle -/

variable (C : SeparatedChart P L X)

/-- The `O`-indicator as a binary. -/
def oIndF (C : SeparatedChart P L X) (a b : Fin L.order) : ℂ := if outer C a = outer C b then 1 else 0

/-- The half `S̄ S` of the four-cycle with the `O`-leg at the middle vertex,
on the word `[y₃, y₁, z]`. -/
def halfQ (l : List (Fin L.order)) : ℂ :=
  ∑ c, (L.rowSize : ℂ) * (L.core (l.getD 1 (c0 L)) c * conj (L.core c (l.getD 0 (c0 L)))) *
    oIndF C c (l.getD 2 (c0 L))

/-- With an approximable O-indicator, the half four-cycle is a graded list tensor with exponents `p
    - 1, 1, 0`. -/
theorem halfQ_mem (hO : (fun x : Fin 2 → Fin L.order => oIndF C (x 0) (x 1)) ∈ ApproxEven P L 2) :
    halfQ C ∈ GList P L 3 (fun j => if j = 0 then L.period - 1 else if j = 1 then 1 else 0) := by
  have s1 := juxt (edge (P := P) (L := L)) (conjEdge (P := P) (L := L))
  have s2 := rotateBy s1 (j := 1) (by omega)
  have s3 := mergeLast (a := 2) s2
  have s4 := juxt s3 (even_bin hO)
  have s5 := contract (m := 2) (k := 1) s4
  refine congr_exp (congr s5 fun l hl => ?_) fun j hj => ?_
  · match l, hl with
    | [a, b, z], _ =>
      have hp := period_sub_one_add (L := L)
      have hm : ∀ c, classMoment L (1 + (L.period - 1)) c = L.rowSize := fun c => by
        rw [hp]; exact classMoment_period (Nat.mod_self _) c
      simp [halfQ, bin, List.rotate, hm]
      exact Finset.sum_congr rfl fun x _ => by ring
  · interval_cases j <;> simp

/-- Loops at the last position: the value is unchanged and the exponent
grows by two per loop. -/
theorem addLoops (hdiag : ∀ a, L.core a a = 1) {a : ℕ} {ex : ℕ → ℕ} {g : List (Fin L.order) → ℂ}
    (h : g ∈ GList P L (a + 1) ex) :
    ∀ k : ℕ, g ∈ GList P L (a + 1) (fun j => if j < a then ex j else ex a + 2 * k)
  | 0 => congr_exp h fun j hj => by
    by_cases h1 : j < a
    · simp [h1]
    · have : j = a := by omega
      subst this; simp
  | k + 1 => by
    have h1 := juxt (addLoops hdiag h k) (loop (P := P) hdiag)
    have h2 := mergeLast (a := a) (cast h1 (show a + 1 + 1 = a + 2 by rfl))
    refine congr_exp (congr h2 fun l hl => ?_) fun j hj => ?_
    · have e : (l ++ l.drop a).take (a + 1) = l := by
        rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      simp only [e, mul_one]
    · by_cases h3 : j < a
      · simp [h3, show j < a + 1 by omega]
      · have : j = a := by omega
        subst this
        simp
        ring_nf

/-- **The odd passage** `Q^o` on the word `[z₂, y₁, z₄, y₃]`. -/
def qoF (l : List (Fin L.order)) : ℂ :=
  (L.rowSize : ℂ) ^ 2 *
    ((∑ c, L.core (l.getD 1 (c0 L)) c * conj (L.core c (l.getD 3 (c0 L))) *
        oIndF C c (l.getD 0 (c0 L))) *
      (∑ c, L.core (l.getD 3 (c0 L)) c * conj (L.core c (l.getD 1 (c0 L))) *
        oIndF C c (l.getD 2 (c0 L)))) *
    L.core (l.getD 3 (c0 L)) (l.getD 1 (c0 L))

/-- With unit core diagonal and an approximable O-indicator, the four-cycle `Q` is a graded list
    tensor with exponents `0, p - 1, 0, 1`. -/
theorem qoF_mem (hdiag : ∀ a, L.core a a = 1)
    (hO : (fun x : Fin 2 → Fin L.order => oIndF C (x 0) (x 1)) ∈ ApproxEven P L 2) :
    qoF C ∈ GList P L 4 (fun j => if j = 1 then L.period - 1 else if j = 3 then 1 else 0) := by
  have H := halfQ_mem C hO
  -- the half with the chord on the side opposite its leg: word [z₂, Y₃, Y₁]
  have a1 := rotateBy H (j := 2) (by omega)
  have a2 := juxt a1 (edge (P := P) (L := L))
  have a3 := mergeLast (a := 3) (rotateBy a2 (j := 1) (by omega))
  have a4 := mergeLast (a := 2) (rotateBy a3 (j := 2) (by omega))
  -- loops at Y₁
  have a5 := addLoops hdiag a4 (L.period / 2 - 1)
  -- the second half on the word [y₃, z₄, y₁]
  have b0 := rotateBy H (j := 2) (by omega)
  have b1 := juxt (rotateBy a5 (j := 1) (by omega)) b0
  have b2 := mergeLast (a := 4) (rotateBy b1 (j := 2) (by omega))
  have b3 := mergeLast (a := 3) (rotateBy b2 (j := 2) (by omega))
  have b4 := rotateBy (reverse b3) (j := 1) (by omega)
  refine congr_exp (congr b4 fun l hl => ?_) fun j hj => ?_
  · match l, hl with
    | [z2, y1, z4, y3], _ =>
      have hp := period_sub_one_add (L := L)
      simp [qoF, halfQ, bin, List.rotate]
      simp only [mul_assoc, ← Finset.mul_sum]
      ring
  · have hp2 := period_even (L := L)
    have hp := L.toPeriodicLift.two_le_period
    interval_cases j <;> simp
    · rw [show L.period - 1 + (2 + 2 * (L.period / 2 - 1)) = (L.period - 1) + L.period by omega,
        Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    · rw [show L.period - 1 + 1 + 1 = 1 + L.period by omega, Nat.add_mod_right]

/-- The core of the lift is symmetric. -/
alias core_symm := SymPlGH.Hardness.Ordinary.core_symm_apply

/-- Summing against the O-indicator sums over the outer class. -/
theorem sum_oInd (f : Fin L.order → ℂ) (z : Fin L.order) :
    ∑ c, f c * oIndF C c z = ∑ c ∈ Finset.univ.filter (fun c => outer C c = outer C z), f c := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold oIndF
  split_ifs <;> simp

/-- **The value of the odd passage** (Lemmas 37.1 and 38.2). -/
theorem qoF_eq (z2 y1 z4 y3 : Fin L.order) :
    qoF C [z2, y1, z4, y3] = if base C y1 = base C y3 then
      ((L.rowSize : ℂ) ^ 2 * ((C.h * C.s * 2 ^ C.e : ℕ) : ℂ) ^ 2) * C.gauge y1 * C.gauge y3 *
        (C.U (outer C y1) (hid C y1) (outer C z2) * conj (C.U (outer C y1) (hid C y3) (outer C z2)) *
          (C.U (outer C y1) (hid C y3) (outer C z4) * conj (C.U (outer C y1) (hid C y1) (outer C z4))))
      else 0 := by
  simp only [qoF, List.getD_cons_zero, List.getD_cons_succ]
  have h1 : ∑ c, L.core y1 c * conj (L.core c y3) * oIndF C c z2 =
      ∑ c ∈ Finset.univ.filter (fun c => outer C c = outer C z2), L.core c y1 * conj (L.core c y3) := by
    rw [sum_oInd]; simp only [core_symm y1]
  have h2 : ∑ c, L.core y3 c * conj (L.core c y1) * oIndF C c z4 =
      ∑ c ∈ Finset.univ.filter (fun c => outer C c = outer C z4), L.core c y3 * conj (L.core c y1) := by
    rw [sum_oInd]; simp only [core_symm y3]
  rw [h1, h2, oCorr, oCorr]
  by_cases hb : base C y1 = base C y3
  · have hb' : base C y3 = base C y1 := hb.symm
    have hi : outer C y3 = outer C y1 := (congrArg Prod.fst hb').trans rfl
    rw [iteT hb, iteT hb', iteT hb, core_of_base C hb', hi]
    have g1 := gauge_sq' C y1
    have g3 := gauge_sq' C y3
    linear_combination (((L.rowSize : ℂ) ^ 2 * ((C.h * C.s * 2 ^ C.e : ℕ) : ℂ) ^ 2) *
        (C.U (outer C y1) (hid C y1) (outer C z2) * conj (C.U (outer C y1) (hid C y3) (outer C z2)) *
          (C.U (outer C y1) (hid C y3) (outer C z4) * conj (C.U (outer C y1) (hid C y1) (outer C z4))))) *
      C.gauge y1 * C.gauge y3 * (C.gauge y3 * C.gauge y3 * g1 + g3)
  · rw [iteF hb, iteF hb]
    ring

/-- Contraction at an inner vertex of exponent divisible by the period: the
class size times the plain sum. -/
theorem contract0 {m k : ℕ} {ex : ℕ → ℕ} {g : List (Fin L.order) → ℂ}
    (h : g ∈ GList P L (m + 2 + k) ex) (h0 : (ex m + ex (m + 1)) % L.period = 0) :
    (fun l => (L.rowSize : ℂ) * ∑ z, g (l.take m ++ z :: z :: l.drop m)) ∈
      GList P L (m + k) (fun j => if j < m then ex j else ex (j + 2)) := by
  refine congr (contract h) fun l _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [classMoment_period h0]

end GList

end SymPlGH.Hardness.Ordinary.Coupon
