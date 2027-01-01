module

public import SymPlGH.Hardness.Ordinary.MomentNetworks

/-!
# The shift of Lemma 35.11 in chart labels

See Section 35. The four-cycle `R_H` with two opposite legs
compressed onto the outer code `O`, at physical colours `u, u'` and outer
labels `l, l'` (`readerCycle`), is
`[u, u' on one base] h⁻¹ U_i(a, l) conj U_i(a, l') conj U_i(a', l) U_i(a', l')`
(`readerCycle_eq`): the hidden, residual and active sums at the two `O`-legs
are `h [i = i']`, `s [p = p']` and `2^e [x = x']`, and the phases of equal
bases cancel. Compressing also the two physical legs by `J_E` gives the
literal crossing `[b = b'] [l = l']` of an `E`-wire with an `O`-wire
(`readerCrossing_eq`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Moments

open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Chart
open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open scoped BigOperators ComplexConjugate

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  (C : SeparatedChart P L X)

/-- **The four-cycle with two legs compressed by `J_O`** (Lemma 35.11), with the
normalization `q⁻¹` of the four-cycle and `|O|^{-1/2}` per compressed leg. -/
def readerCycle (u u' : Fin L.order) (l l' : Fin C.h) : ℂ :=
  ((L.order : ℂ) * (C.h * C.s * 2 ^ C.e))⁻¹ *
    ∑ r, ∑ y, ∑ b, ∑ r', ∑ y', ∑ b',
      gcore C u (colour C l r y b) * gcore C u' (colour C l' r' y' b') *
        conj (gcore C u (colour C l' r' y' b')) * conj (gcore C u' (colour C l r y b))

/-- The rows of each residual factor are orthogonal with squared norm `s`. -/
theorem a_row_orth (i j : Fin C.h) (p p' : Fin C.s) :
    ∑ r, C.A i j p r * conj (C.A i j p' r) = if p = p' then (C.s : ℂ) else 0 := by
  have h := congrFun (congrFun (C.A_hadamard i j) p) p'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero] at h
  exact h

/-- A sixfold sum of a product of six single-variable factors factors. -/
theorem sum6_factor {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (f₁ g₁ : α → ℂ) (f₂ g₂ : β → ℂ) (f₃ g₃ : γ → ℂ) (K : ℂ) :
    ∑ r, ∑ y, ∑ b, ∑ r', ∑ y', ∑ b', K * (f₁ r * f₂ y * f₃ b) * (g₁ r' * g₂ y' * g₃ b') =
      K * ((∑ r, f₁ r) * (∑ y, f₂ y) * (∑ b, f₃ b)) * ((∑ r, g₁ r) * (∑ y, g₂ y) * (∑ b, g₃ b)) := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

/-- The permuted pairing signs are orthogonal, with squared norm `2 ^ e`. -/
theorem sum_sgn_pair {e : ℕ} (π : Equiv.Perm (Fin e)) (x x' : Cube e) :
    ∑ y, sgn (permPairing π x y) * conj (sgn (permPairing π x' y)) =
      if x = x' then (2 : ℂ) ^ e else 0 := by
  simp only [conj_sgn, ← sgn_add, ← permPairing_add_left, sum_sgn_permPairing]
  have : x + x' = 0 ↔ x = x' := by
    constructor
    · intro h
      have := congrArg (· + x') h
      simpa [add_assoc, cube_add_self] using this
    · rintro rfl; exact cube_add_self x
  simp only [this]

/-- Every endpoint phase has unit modulus. -/
theorem α_mul_conj (i j : Fin C.h) (x : Cube C.e) : C.α i j x * conj (C.α i j x) = 1 := by
  rw [mul_comm]; exact C.α_unimodular i j x

/-- **Lemma 35.11**: the four-cycle with two legs compressed onto the outer code. -/
theorem readerCycle_eq (i : Fin C.h) (p : Fin C.s) (x : Cube C.e) (a : Fin C.h)
    (i' : Fin C.h) (p' : Fin C.s) (x' : Cube C.e) (a' : Fin C.h) (l l' : Fin C.h) :
    readerCycle C (colour C i p x a) (colour C i' p' x' a') l l' =
      if i = i' ∧ p = p' ∧ x = x' then
        (C.h : ℂ)⁻¹ * (C.U i a l * conj (C.U i a l') * conj (C.U i a' l) * C.U i a' l')
      else 0 := by
  have hterm : ∀ r y b r' y' b',
      gcore C (colour C i p x a) (colour C l r y b) * gcore C (colour C i' p' x' a') (colour C l' r' y' b') *
        conj (gcore C (colour C i p x a) (colour C l' r' y' b')) *
          conj (gcore C (colour C i' p' x' a') (colour C l r y b)) =
      (C.α i l x * conj (C.α i' l x') * C.U i a l * conj (C.U i' a' l) *
          (C.α i' l' x' * conj (C.α i l' x) * C.U i' a' l' * conj (C.U i a l'))) *
        ((C.A i l p r * conj (C.A i' l p' r)) *
          (C.α l i y * conj (C.α l i' y) *
            (sgn (permPairing (C.perm i l) x y) * conj (sgn (permPairing (C.perm i' l) x' y)))) *
          (C.U l b i * conj (C.U l b i'))) *
        ((C.A i' l' p' r' * conj (C.A i l' p r')) *
          (C.α l' i' y' * conj (C.α l' i y') *
            (sgn (permPairing (C.perm i' l') x' y') * conj (sgn (permPairing (C.perm i l') x y')))) *
          (C.U l' b' i' * conj (C.U l' b' i))) := by
    intro r y b r' y' b'
    simp only [gcore_colour, map_mul]
    ring
  unfold readerCycle
  simp only [hterm]
  rw [sum6_factor]
  have hb : ∑ b, C.U l b i * conj (C.U l b i') = if i' = i then (C.h : ℂ) else 0 := by
    rw [← U_col_orth]; exact Finset.sum_congr rfl fun b _ => by ring
  have hb' : ∑ b, C.U l' b i' * conj (C.U l' b i) = if i = i' then (C.h : ℂ) else 0 := by
    rw [← U_col_orth]; exact Finset.sum_congr rfl fun b _ => by ring
  rw [hb, hb']
  by_cases hi : i = i'
  swap
  · simp [hi, Ne.symm hi]
  subst hi
  simp only [ite_true, α_mul_conj, one_mul, a_row_orth, sum_sgn_pair]
  have hord := C.order_eq
  have hh := h_ne_zero C
  have hs : (C.s : ℂ) ≠ 0 := by exact_mod_cast C.s_pos.ne'
  have h2 : (2 : ℂ) ^ C.e ≠ 0 := pow_ne_zero _ two_ne_zero
  by_cases hp : p = p'
  swap
  · simp [hp, Ne.symm hp]
  subst hp
  by_cases hx : x = x'
  swap
  · simp [hx, Ne.symm hx]
  subst hx
  simp only [and_self, ite_true, α_mul_conj, one_mul]
  rw [hord]
  push_cast
  field_simp

/-- The passage with both physical legs also compressed by `J_E`
(normalization `h^{-1/2}` each). -/
def readerCrossing (i : Fin C.h) (p : Fin C.s) (x : Cube C.e) (i' : Fin C.h) (p' : Fin C.s)
    (x' : Cube C.e) (l l' : Fin C.h) : ℂ :=
  (C.h : ℂ)⁻¹ * ∑ a, ∑ a', readerCycle C (colour C i p x a) (colour C i' p' x' a') l l'

/-- **Lemma 35.5**: compressing the physical legs by `J_E` gives
the literal crossing `[b = b'] [l = l']` of an `E`-wire with an `O`-wire. -/
theorem readerCrossing_eq (i : Fin C.h) (p : Fin C.s) (x : Cube C.e) (i' : Fin C.h) (p' : Fin C.s)
    (x' : Cube C.e) (l l' : Fin C.h) :
    readerCrossing C i p x i' p' x' l l' = if i = i' ∧ p = p' ∧ x = x' ∧ l = l' then 1 else 0 := by
  unfold readerCrossing
  simp only [readerCycle_eq]
  by_cases hb : i = i' ∧ p = p' ∧ x = x'
  swap
  · simp only [hb, ite_false, Finset.sum_const_zero, mul_zero]
    rw [ite_eq_right_iff.mpr]
    intro h; exact absurd ⟨h.1, h.2.1, h.2.2.1⟩ hb
  obtain ⟨rfl, rfl, rfl⟩ := hb
  simp only [and_self, ite_true, true_and]
  have e : ∀ a a', (C.h : ℂ)⁻¹ * (C.U i a l * conj (C.U i a l') * conj (C.U i a' l) * C.U i a' l') =
      (C.h : ℂ)⁻¹ * ((conj (C.U i a l') * C.U i a l) * (conj (C.U i a' l) * C.U i a' l')) := by
    intro a a'; ring
  simp only [e, ← Finset.mul_sum, ← Finset.sum_mul, U_col_orth]
  have hh := h_ne_zero C
  by_cases hl : l = l'
  · subst hl; simp only [ite_true]; field_simp
  · simp [hl, Ne.symm hl]

end SymPlGH.Hardness.Ordinary.Moments
