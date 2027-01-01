module

public import SymPlGH.Hardness.Ordinary.Chart.Diagonal

/-!
# The diagonal blocks in the form of the separated chart

Lemma 35.2 and Theorem 35.1: on a diagonal block
the gauged core reads `V_i(p, r) α_ii(x) α_ii(y) (-1)^{x·y} U_i(a, i) U_i(b, i)`
with `α_ii(x) = i^{|x|}` and the identity coordinate permutation, which is the
`i = j` case of `SeparatedChart.separated` with `A_ii = V_i`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary
open scoped BigOperators Matrix

/-- `(-1) ^ d` for `d` in `ZMod 2` is the sign of `d`. -/
theorem neg_one_pow_val (d : ZMod 2) : (-1 : ℂ) ^ d.val = bitSign d := by
  fin_cases d
  · change (-1 : ℂ) ^ 0 = bitSign 0
    rw [bitSign_zero, pow_zero]
  · change (-1 : ℂ) ^ 1 = bitSign 1
    rw [bitSign_one, pow_one]

/-- A Walsh character is the sign of the identity pairing. -/
theorem walsh_eq_permPairing {e : ℕ} (x y : Cube e) :
    walsh x y = (-1 : ℂ) ^ (permPairing (1 : Equiv.Perm (Fin e)) x y).val := by
  rw [neg_one_pow_val]
  rfl

/-- `i^{|x+y|} = i^{|x|} i^{|y|} (-1)^{x·y}` in the notation of the separated
chart. -/
theorem i_pow_hamming_add {e : ℕ} (x y : Cube e) :
    Complex.I ^ hamming (x + y) = Complex.I ^ hamming x * Complex.I ^ hamming y *
      (-1 : ℂ) ^ (permPairing (1 : Equiv.Perm (Fin e)) x y).val := by
  rw [← walsh_eq_permPairing, i_pow_hamming_mul_walsh]

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

end SymPlGH.Hardness.Ordinary.Chart
