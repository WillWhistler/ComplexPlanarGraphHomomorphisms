module

public import SymPlGH.Hardness.Ordinary.QuadPhase
public import SymPlGH.Hardness.Ordinary.Chart.Walsh
public import SymPlGH.Hardness.Ordinary.GaussSum

/-!
# Quadratic phases from constant second differences

Lemma 37.4 and Theorem 35.1 (the group
`Q_e` of proper `ℤ/4` quadratic phases on `F₂^e`).

* `IsQuadPhase.div`, `IsQuadPhase.congr`: quotients and pointwise equal
  functions.
* `Moments.isQuadPhase_of_secondDiff` (the last step of Lemma 37.5): a function `q` on
  the cube with `q 0 = 1` whose second difference
  `q(s + b + c) q(s) / (q(s + b) q(s + c))` does not depend on `s` is a
  proper quadratic phase. The second quotient at `s = 0` is a bicharacter
  with values `±1` and `q⁴ = 1`; a reference phase with the same values on
  basis vectors and on sums of two basis vectors is built, and the quotient
  of `q` by it has trivial second difference and value one on all these
  vectors, hence is one everywhere (induction on the support).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Moments

open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Chart
open scoped BigOperators ComplexConjugate

variable {e : ℕ}

/-- The linear part `Σ_c l_c x_c` in `ℤ/4`. -/
def linPart (l : Fin e → ZMod 4) (x : Cube e) : ZMod 4 := ∑ c, l c * ((x c).val : ZMod 4)

/-- The quadratic part `Σ_{c,d} Q_{cd} x_c x_d` in `𝔽₂`. -/
def quadPart (Q : Fin e → Fin e → ZMod 2) (x : Cube e) : ZMod 2 := ∑ c, ∑ d, Q c d * x c * x d

/-- The sign `(-1)^b` of a bit. -/
def sgn (b : ZMod 2) : ℂ := (-1) ^ b.val

/-- Every element of `ZMod 2` is zero or one. -/
theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

/-- The sign of the one bit is minus one. -/
theorem sgn_one : sgn 1 = -1 := by
  show (-1 : ℂ) ^ ((1 : ZMod 2).val) = -1
  rw [show (1 : ZMod 2).val = 1 from rfl, pow_one]

/-- The sign of a sum of bits is the product of the signs. -/
theorem sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  have h0 : sgn 0 = 1 := by simp [sgn]
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · simp [h0]
  · simp [h0]
  · simp [h0]
  · rw [show (1 + 1 : ZMod 2) = 0 from rfl, h0, sgn_one]; ring

/-- The sign of the zero bit is one. -/
theorem sgn_zero : sgn 0 = 1 := by simp [sgn]

/-- Every bit sign is nonzero. -/
theorem sgn_ne_zero (a : ZMod 2) : sgn a ≠ 0 := by simp [sgn]

/-- A bit sign squares to one. -/
theorem sgn_sq (a : ZMod 2) : sgn a * sgn a = 1 := by
  rw [← sgn_add, show a + a = 0 by revert a; decide]; simp [sgn]

/-- Every power of `i` is nonzero. -/
theorem ipow_ne_zero (a : ZMod 4) : ipow a ≠ 0 := by
  simp [ipow, Complex.I_ne_zero]

/-- `i ^ 0 = 1`. -/
alias ipow_zero' := SymPlGH.Hardness.Ordinary.ipow_zero

/-- The reference phase `i^{l·x} (-1)^{Q(x)}`. -/
def refPhase (l : Fin e → ZMod 4) (Q : Fin e → Fin e → ZMod 2) (x : Cube e) : ℂ :=
  ipow (linPart l x) * sgn (quadPart Q x)

/-- Every reference phase value is nonzero. -/
theorem refPhase_ne_zero (l : Fin e → ZMod 4) (Q : Fin e → Fin e → ZMod 2) (x : Cube e) :
    refPhase l Q x ≠ 0 :=
  mul_ne_zero (ipow_ne_zero _) (sgn_ne_zero _)

/-! ### Second differences -/

/-- Constant second difference, multiplicatively:
`q(s+b+c) q(s) q(b) q(c) = q(b+c) q(s+b) q(s+c)`. -/
def SecondDiff (q : Cube e → ℂ) : Prop :=
  ∀ s b c : Cube e, q (s + b + c) * q s * (q b * q c) = q (b + c) * (q (s + b) * q (s + c))

/-- Every reference phase has constant second differences. -/
theorem secondDiff_refPhase (l : Fin e → ZMod 4) (Q : Fin e → Fin e → ZMod 2) :
    SecondDiff (refPhase l Q) := by
  intro s b c
  have hv : ∀ a1 a2 a3 : ZMod 2,
      (((a1 + a2 + a3).val : ZMod 4)) + (a1.val : ZMod 4) + ((a2.val : ZMod 4) + (a3.val : ZMod 4)) =
        ((a2 + a3).val : ZMod 4) + (((a1 + a2).val : ZMod 4) + ((a1 + a3).val : ZMod 4)) := by
    decide
  have hq : ∀ s1 s2 b1 b2 c1 c2 : ZMod 2,
      (s1 + b1 + c1) * (s2 + b2 + c2) + s1 * s2 + (b1 * b2 + c1 * c2) =
        (b1 + c1) * (b2 + c2) + ((s1 + b1) * (s2 + b2) + (s1 + c1) * (s2 + c2)) := by
    decide
  have hlin : linPart l (s + b + c) + linPart l s + (linPart l b + linPart l c) =
      linPart l (b + c) + (linPart l (s + b) + linPart l (s + c)) := by
    simp only [linPart, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [Pi.add_apply]
    linear_combination (l d) * hv (s d) (b d) (c d)
  have hquad : quadPart Q (s + b + c) + quadPart Q s + (quadPart Q b + quadPart Q c) =
      quadPart Q (b + c) + (quadPart Q (s + b) + quadPart Q (s + c)) := by
    simp only [quadPart, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun d' _ => ?_
    simp only [Pi.add_apply]
    linear_combination (Q d d') * hq (s d) (s d') (b d) (b d') (c d) (c d')
  have e1 : refPhase l Q (s + b + c) * refPhase l Q s * (refPhase l Q b * refPhase l Q c) =
      ipow (linPart l (s + b + c) + linPart l s + (linPart l b + linPart l c)) *
        sgn (quadPart Q (s + b + c) + quadPart Q s + (quadPart Q b + quadPart Q c)) := by
    simp only [refPhase, ipow_add, sgn_add]; ring
  have e2 : refPhase l Q (b + c) * (refPhase l Q (s + b) * refPhase l Q (s + c)) =
      ipow (linPart l (b + c) + (linPart l (s + b) + linPart l (s + c))) *
        sgn (quadPart Q (b + c) + (quadPart Q (s + b) + quadPart Q (s + c))) := by
    simp only [refPhase, ipow_add, sgn_add]; ring
  rw [e1, e2, hlin, hquad]

/-- The quotient of two functions with constant second differences has constant second differences. -/
theorem SecondDiff.div {q r : Cube e → ℂ} (hq : SecondDiff q) (hr : SecondDiff r) :
    SecondDiff fun x => q x * (r x)⁻¹ := by
  intro s b c
  have h1 := hq s b c
  have h2 := hr s b c
  calc q (s + b + c) * (r (s + b + c))⁻¹ * (q s * (r s)⁻¹) * (q b * (r b)⁻¹ * (q c * (r c)⁻¹))
      = (q (s + b + c) * q s * (q b * q c)) * (r (s + b + c) * r s * (r b * r c))⁻¹ := by
        simp only [mul_inv]; ring
    _ = (q (b + c) * (q (s + b) * q (s + c))) * (r (b + c) * (r (s + b) * r (s + c)))⁻¹ := by
        rw [h1, h2]
    _ = _ := by simp only [mul_inv]; ring

/-- Every point of the cube is the sum of the unit vectors of its support. -/
theorem eq_sum_unitVec (x : Cube e) :
    x = ∑ d ∈ Finset.univ.filter (fun d => x d ≠ 0), unitVec d := by
  funext c
  rw [Finset.sum_apply]
  simp only [unitVec, Pi.single_apply, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ,
    true_and]
  have : ∀ a : ZMod 2, a = if a ≠ 0 then 1 else 0 := by decide
  exact this (x c)

/-- A function with trivial second difference that is one at zero, at the
basis vectors and at the sums of two distinct basis vectors is one. -/
theorem eq_one_of_secondDiff {r : Cube e → ℂ} (hr : SecondDiff r) (h0 : r 0 = 1)
    (h1 : ∀ c, r (unitVec c) = 1) (h2 : ∀ c d, c ≠ d → r (unitVec c + unitVec d) = 1) :
    ∀ x, r x = 1 := by
  have h2' : ∀ c d, r (unitVec d + unitVec c) = 1 := by
    intro c d
    by_cases hcd : d = c
    · rw [hcd, cube_add_self, h0]
    · exact h2 d c hcd
  have key : ∀ S : Finset (Fin e), r (∑ d ∈ S, unitVec d) = 1 ∧
      ∀ c, r (∑ d ∈ S, unitVec d + unitVec c) = 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [h0, h1]
    | insert d S hd ih =>
      rw [Finset.sum_insert hd]
      refine ⟨by rw [add_comm]; exact ih.2 d, fun c => ?_⟩
      have h := hr (∑ d ∈ S, unitVec d) (unitVec d) (unitVec c)
      rw [ih.1, ih.2 d, ih.2 c, h1, h1, h2' c d] at h
      rw [show unitVec d + ∑ d ∈ S, unitVec d + unitVec c =
        ∑ d ∈ S, unitVec d + unitVec d + unitVec c by abel]
      simpa using h
  intro x
  rw [eq_sum_unitVec x]
  exact (key _).1

/-- A complex fourth root of unity is a power of `i`. -/
theorem exists_ipow_of_pow_four {z : ℂ} (hz : z ^ 4 = 1) : ∃ k : ZMod 4, z = ipow k := by
  have hf : (z - 1) * (z + 1) * (z - Complex.I) * (z + Complex.I) = 0 := by
    have : (z - 1) * (z + 1) * (z - Complex.I) * (z + Complex.I) = z ^ 4 - 1 := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [this, hz, sub_self]
  rcases mul_eq_zero.mp hf with h | h
  · rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact ⟨0, by simp [ipow]; linear_combination h⟩
      · exact ⟨2, by
          simp only [ipow, show (2 : ZMod 4).val = 2 from rfl, Complex.I_sq]
          linear_combination h⟩
    · exact ⟨1, by
        simp only [ipow, show (1 : ZMod 4).val = 1 from rfl, pow_one]
        linear_combination h⟩
  · have hI3 : Complex.I ^ 3 = -Complex.I := by
      rw [pow_succ, Complex.I_sq]; ring
    exact ⟨3, by
      simp only [ipow, show (3 : ZMod 4).val = 3 from rfl, hI3]
      linear_combination h⟩

/-- The linear part at `e_c` is `l_c`. -/
theorem linPart_unitVec (l : Fin e → ZMod 4) (c : Fin e) : linPart l (unitVec c) = l c := by
  simp only [linPart, unitVec, Pi.single_apply]
  rw [Finset.sum_eq_single c]
  · rw [ite_eq_left rfl, show (1 : ZMod 2).val = 1 from rfl, Nat.cast_one, mul_one]
  · intro d _ hd; simp [hd]
  · simp

/-- The quadratic part at `e_c` is `Q_cc`. -/
theorem quadPart_unitVec (Q : Fin e → Fin e → ZMod 2) (c : Fin e) :
    quadPart Q (unitVec c) = Q c c := by
  simp only [quadPart, unitVec, Pi.single_apply]
  rw [Finset.sum_eq_single c]
  · rw [Finset.sum_eq_single c]
    · simp
    · intro d _ hd; simp [hd]
    · simp
  · intro d _ hd; simp [hd]
  · simp

/-- For `c ≠ d`, the linear part at `e_c + e_d` is `l_c + l_d`. -/
theorem linPart_add_unitVec (l : Fin e → ZMod 4) {c d : Fin e} (hcd : c ≠ d) :
    linPart l (unitVec c + unitVec d) = l c + l d := by
  have hv : ∀ j, (((unitVec c + unitVec d : Cube e) j).val : ZMod 4) =
      (((unitVec c : Cube e) j).val : ZMod 4) + (((unitVec d : Cube e) j).val : ZMod 4) := by
    intro j
    simp only [Pi.add_apply, unitVec, Pi.single_apply]
    by_cases hj : j = c
    · subst hj; simp [hcd]
    · by_cases hj' : j = d
      · subst hj'; simp [hj]
      · simp [hj, hj']
  simp only [linPart, hv, mul_add, Finset.sum_add_distrib]
  rw [← linPart, ← linPart, linPart_unitVec, linPart_unitVec]

/-- For `c ≠ d`, the quadratic part at `e_c + e_d` is `Q_cc + Q_cd + Q_dc + Q_dd`. -/
theorem quadPart_add_unitVec (Q : Fin e → Fin e → ZMod 2) {c d : Fin e} (hcd : c ≠ d) :
    quadPart Q (unitVec c + unitVec d) = Q c c + Q c d + Q d c + Q d d := by
  set S : Finset (Fin e) := {c, d}
  have hx : ∀ j, (unitVec c + unitVec d : Cube e) j = if j ∈ S then 1 else 0 := by
    intro j
    by_cases hj : j = c
    · subst hj; simp [S, unitVec, hcd]
    · by_cases hj' : j = d
      · subst hj'; simp [S, unitVec, hj]
      · simp [S, unitVec, hj, hj']
  unfold quadPart
  calc ∑ a, ∑ b, Q a b * (unitVec c + unitVec d : Cube e) a * (unitVec c + unitVec d : Cube e) b
      = ∑ a ∈ S, ∑ b, Q a b * (unitVec c + unitVec d : Cube e) a *
          (unitVec c + unitVec d : Cube e) b :=
        (Finset.sum_subset (Finset.subset_univ S) fun a _ ha => by simp [hx, ha]).symm
    _ = ∑ a ∈ S, ∑ b ∈ S, Q a b := by
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [← Finset.sum_subset (Finset.subset_univ S) fun b _ hb => by simp [hx, hb]]
        exact Finset.sum_congr rfl fun b hb => by simp [hx, ha, hb]
    _ = Q c c + Q c d + Q d c + Q d d := by
        simp only [S, Finset.sum_pair hcd]; ring

/-- **Lemma 37.5, the last step**: a function on the cube with value one at zero and
constant second difference is a proper quadratic phase. -/
theorem isQuadPhase_of_secondDiff {q : Cube e → ℂ} (h0 : q 0 = 1) (hD : SecondDiff q) :
    IsQuadPhase q := by
  classical
  -- `q⁴ = 1`
  have h4 : ∀ b, q b ^ 4 = 1 := by
    intro b
    have h := hD b b b
    rw [cube_add_self, zero_add, h0] at h
    linear_combination h
  -- the second quotient squares to one
  have hB : ∀ b c, q (b + c) = q b * q c ∨ q (b + c) = -(q b * q c) := by
    intro b c
    have h := hD b b c
    rw [cube_add_self, zero_add, h0] at h
    have h' : q (b + c) ^ 2 = (q b * q c) ^ 2 := by linear_combination -h
    exact sq_eq_sq_iff_eq_or_eq_neg.mp h'
  choose l hl using fun c => exists_ipow_of_pow_four (h4 (unitVec c))
  let Q : Fin e → Fin e → ZMod 2 := fun c d =>
    if c < d ∧ q (unitVec c + unitVec d) = -(q (unitVec c) * q (unitVec d)) then 1 else 0
  have hQdiag : ∀ c, Q c c = 0 := fun c => by simp [Q]
  have href1 : ∀ c, refPhase l Q (unitVec c) = q (unitVec c) := by
    intro c
    simp only [refPhase, linPart_unitVec, quadPart_unitVec, hQdiag, sgn_zero, mul_one, hl]
  have hqne : ∀ x, q x ≠ 0 := by
    intro x h; have := h4 x; rw [h] at this; norm_num at this
  have href2 : ∀ c d, c < d → refPhase l Q (unitVec c + unitVec d) = q (unitVec c + unitVec d) := by
    intro c d hcd
    have hne : c ≠ d := ne_of_lt hcd
    have hdc : ¬ d < c := not_lt.mpr hcd.le
    have hQdc : Q d c = 0 := by simp [Q, hdc]
    have hQcd : Q c d = if q (unitVec c + unitVec d) = -(q (unitVec c) * q (unitVec d)) then 1
        else 0 := by simp only [Q, hcd, true_and]
    rw [show refPhase l Q (unitVec c + unitVec d) = q (unitVec c) * q (unitVec d) * sgn (Q c d) by
      simp only [refPhase, linPart_add_unitVec l hne, quadPart_add_unitVec Q hne, hQdiag, hQdc,
        add_zero, zero_add, ipow_add, hl]]
    rw [hQcd]
    rcases hB (unitVec c) (unitVec d) with h | h
    · have hn : ¬ q (unitVec c + unitVec d) = -(q (unitVec c) * q (unitVec d)) := by
        rw [h]; intro h'
        have : q (unitVec c) * q (unitVec d) = 0 := by linear_combination h' / 2
        exact mul_ne_zero (hqne _) (hqne _) this
      rw [ite_eq_right hn, sgn_zero, mul_one, h]
    · rw [ite_eq_left h, sgn_one, h]; ring
  -- the quotient
  let r : Cube e → ℂ := fun x => q x * (refPhase l Q x)⁻¹
  have hr : SecondDiff r := hD.div (secondDiff_refPhase l Q)
  have hr0 : r 0 = 1 := by
    simp only [r, h0, refPhase, linPart, quadPart, Pi.zero_apply]
    simp [ipow_zero', sgn_zero]
  have hr1 : ∀ c, r (unitVec c) = 1 := fun c => by
    simp only [r, ← href1 c]; exact mul_inv_cancel₀ (refPhase_ne_zero _ _ _)
  have hr2 : ∀ c d, c ≠ d → r (unitVec c + unitVec d) = 1 := by
    intro c d hcd
    rcases lt_or_gt_of_ne hcd with h | h
    · simp only [r, ← href2 c d h]; exact mul_inv_cancel₀ (refPhase_ne_zero _ _ _)
    · rw [add_comm]
      simp only [r, ← href2 d c h]; exact mul_inv_cancel₀ (refPhase_ne_zero _ _ _)
  have hr1' := eq_one_of_secondDiff hr hr0 hr1 hr2
  refine ⟨l, Q, fun x => ?_⟩
  have := hr1' x
  simp only [r] at this
  have hne := refPhase_ne_zero l Q x
  change q x = refPhase l Q x
  field_simp at this
  exact this

end SymPlGH.Hardness.Ordinary.Moments

namespace SymPlGH.Hardness.Ordinary

variable {e : ℕ}

/-- The quotient of two quadratic phases is a quadratic phase. -/
theorem IsQuadPhase.div {f g : Cube e → ℂ} (hf : IsQuadPhase f) (hg : IsQuadPhase g) :
    IsQuadPhase fun x => f x / g x := by
  simpa only [div_eq_mul_inv] using hf.mul hg.inv

/-- A function equal to a quadratic phase is a quadratic phase. -/
theorem IsQuadPhase.congr {f g : Cube e → ℂ} (hf : IsQuadPhase f) (h : ∀ x, f x = g x) :
    IsQuadPhase g := by
  obtain ⟨l, Q, hf⟩ := hf
  exact ⟨l, Q, fun x => (h x).symm.trans (hf x)⟩

end SymPlGH.Hardness.Ordinary
