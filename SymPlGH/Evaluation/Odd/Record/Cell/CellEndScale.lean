module

public import SymPlGH.Evaluation.Odd.Codes.PlaceGramEndMoment

/-!
# The scale of the end-cut moment (Lemma 15.17)

See Lemma 15.17.

* `endScale n T b s = n T / (b s)`: the eigenvalue `k = n T / a` of the whole marginal, `a = b s`, `s = s_T s_F`
  the scale of the vacuum, `b = d_B`, `n` the scaled Gram of the comparison code and
  `T = |S| |T|`; it is real (`endScale_star`), nonzero (`endScale_ne_zero`) and `k b s = n T` (`endScale_mul`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record


/-- **The eigenvalue of the whole marginal from the end cut**: `k = n T / (b s)`. -/
def endScale (n T b s : ℕ) : ℂ := (n : ℂ) * T / ((b : ℂ) * s)

/-- The end scale times `b s` is `n T`. -/
theorem endScale_mul {n T b s : ℕ} (hb : 0 < b) (hs : 0 < s) :
    endScale n T b s * ((b : ℂ) * s) = (n : ℂ) * T := by
  have h : (b : ℂ) * s ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hb.ne') (Nat.cast_ne_zero.mpr hs.ne')
  unfold endScale
  exact div_mul_cancel₀ _ h

/-- The end scale is nonzero for positive arguments. -/
theorem endScale_ne_zero {n T b s : ℕ} (hn : 0 < n) (hT : 0 < T) (hb : 0 < b) (hs : 0 < s) :
    endScale n T b s ≠ 0 := by
  unfold endScale
  exact div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (Nat.cast_ne_zero.mpr hT.ne'))
    (mul_ne_zero (Nat.cast_ne_zero.mpr hb.ne') (Nat.cast_ne_zero.mpr hs.ne'))

/-- The end scale is real. -/
theorem endScale_star (n T b s : ℕ) : star (endScale n T b s) = endScale n T b s := by
  unfold endScale
  rw [star_div₀, star_mul', star_mul', star_natCast, star_natCast, star_natCast, star_natCast]

end SymPlGH.Evaluation.Odd.Record
