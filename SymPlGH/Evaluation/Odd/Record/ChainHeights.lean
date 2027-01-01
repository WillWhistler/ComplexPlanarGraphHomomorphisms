module

public import SymPlGH.Evaluation.Odd.Record.PassHeights
public import SymPlGH.Evaluation.Odd.Record.ElemCombStep

/-!
# The heights of the flagged members of the chain of the prefixes

Theorem 15.20 (every saved matrix element of a test, comparison, restricted passage, action, inclusion,
generator product or projected input is an ambient contraction between such columns; this gives polynomial height
directly for all these matrix elements, including ones at intermediate intervals), the proof of Lemma 15.24.

A flagged member of level `k + 1` of the chain of the prefixes is the corner identity or the projected tensor
`𝔇 (z ⊗ x_g) 𝔇` of a flagged member `z` of level `k` with a member of the letter. Its action is
`𝔇 · A_{z ⊗ x_g} · 𝔇` (`ElemLaws.proj`), and the action of `z ⊗ x_g` has the bound of the action of `z` times
`c^{k+1}` in the denominator and `c^{2(k+1)}` in the numerator (`exists_sAct_sTen_bound`). When the corner projections
have bit size quadratic in the length of the prefix, each level adds a quadratic number of bits; hence the actions of
all flagged members are operators of the cubic budget (`exists_zN_opBounded`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Statement
open RecordDatum
open scoped BigOperators
open CombExt (pfx length_pfx)

namespace Height

/-- Products of quantities bounded by powers of two. -/
theorem mul_le_two_pow_add {x y a b : ℕ} (hx : x ≤ 2 ^ a) (hy : y ≤ 2 ^ b) : x * y ≤ 2 ^ (a + b) := by
  rw [pow_add]
  exact Nat.mul_le_mul hx hy

/-- Powers of a quantity bounded by a power of two. -/
theorem pow_le_two_pow_mul {x lam n : ℕ} (hx : x ≤ 2 ^ lam) : x ^ n ≤ 2 ^ (lam * n) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left hx n

/-- **The denominator of one step of the chain**: `𝔇 (A c^{k+1}) 𝔇` with the two products. -/
theorem chain_den_le {Dq D c s E Q lam k : ℕ} (hDq : Dq ≤ 2 ^ Q) (hD : D ≤ 2 ^ E) (hc : c ≤ 2 ^ lam)
    (hs : s ≤ 2 ^ lam) : Dq * (D * c ^ (k + 1)) * s * Dq * s ≤ 2 ^ (E + 2 * Q + lam * (4 * (k + 1) + 10)) := by
  have hck := pow_le_two_pow_mul (n := k + 1) hc
  have h := mul_le_two_pow_add (mul_le_two_pow_add (mul_le_two_pow_add (mul_le_two_pow_add hDq
    (mul_le_two_pow_add hD hck)) hs) hDq) hs
  exact h.trans (Nat.pow_le_pow_right (by norm_num) (by nlinarith))

/-- **The numerator of one step of the chain**: `𝔇 (A c^{2(k+1)}) 𝔇` with the two products over the coordinates of the
prefix of length `k + 1`. -/
theorem chain_num_le {cd dm Bq B c s E Q lam k : ℕ} (hcd : cd ≤ 2 ^ (lam * (k + 2))) (hdm : dm ≤ 2 ^ lam)
    (hBq : Bq ≤ 2 ^ Q) (hB : B ≤ 2 ^ E) (hc : c ≤ 2 ^ lam) (hs : s ≤ 2 ^ lam) :
    cd * (dm * dm * (cd * (dm * dm * Bq * (B * c ^ (2 * (k + 1))) * s)) * Bq * s) ≤
      2 ^ (E + 2 * Q + lam * (4 * (k + 1) + 10)) := by
  have hck := pow_le_two_pow_mul (n := 2 * (k + 1)) hc
  have h := mul_le_two_pow_add hcd (mul_le_two_pow_add (mul_le_two_pow_add (mul_le_two_pow_add
    (mul_le_two_pow_add hdm hdm) (mul_le_two_pow_add hcd (mul_le_two_pow_add (mul_le_two_pow_add
      (mul_le_two_pow_add (mul_le_two_pow_add hdm hdm) hBq) (mul_le_two_pow_add hB hck)) hs))) hBq) hs)
  exact h.trans (Nat.pow_le_pow_right (by norm_num) (by nlinarith))

/-- **The step of the chain on the exponents**: a level of the cubic budget with two factors of the quadratic budget
of the next level and `λ (4 (k + 1) + 10)` more bits stays within the cubic budget of the next level. -/
theorem chain_step_exp {Ko Kq lam k : ℕ} (hK : 2 * Kq + 14 * lam ≤ Ko) :
    Ko * (k + 1) ^ 3 + 2 * (Kq * (k + 1 + 1) ^ 2) + lam * (4 * (k + 1) + 10) ≤ Ko * (k + 1 + 1) ^ 3 := by
  have h1 : (k + 1 + 1) ^ 2 ≤ 3 * k ^ 2 + 9 * k + 7 := by nlinarith
  have h2 : 4 * (k + 1) + 10 ≤ 14 * (3 * k ^ 2 + 9 * k + 7) := by nlinarith
  have h3 : (k + 1 + 1) ^ 3 = (k + 1) ^ 3 + (3 * k ^ 2 + 9 * k + 7) := by ring
  have h4 : 2 * (Kq * (k + 1 + 1) ^ 2) + lam * (4 * (k + 1) + 10) ≤ (2 * Kq + 14 * lam) * (3 * k ^ 2 + 9 * k + 7) :=
    calc 2 * (Kq * (k + 1 + 1) ^ 2) + lam * (4 * (k + 1) + 10)
        ≤ 2 * (Kq * (3 * k ^ 2 + 9 * k + 7)) + lam * (14 * (3 * k ^ 2 + 9 * k + 7)) := by gcongr
      _ = (2 * Kq + 14 * lam) * (3 * k ^ 2 + 9 * k + 7) := by ring
  have h5 := Nat.mul_le_mul_right (3 * k ^ 2 + 9 * k + 7) hK
  rw [h3]
  nlinarith

/-- The zero matrix has every coordinate bound with denominator `1`. -/
theorem matBound_zero {L : ExactFieldPresentation} {m n : Type} : MatBound (recPres L) 1 0 (0 : Matrix m n L.K) :=
  ⟨Nat.one_pos, fun _ _ => (recPres L).coordinateBound_zero 1 0 Nat.one_pos⟩

end Height

namespace VerificationData

open SymPlGH.Evaluation.Odd.Record.Height

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
variable {V : VerificationData R laws}
variable {Fam : VerFamily V.toLetters} {i₀ : Fam.ι} {C : Type} [Fintype C] [DecidableEq C] {d : ℕ}

end VerificationData

end SymPlGH.Evaluation.Odd.Record
