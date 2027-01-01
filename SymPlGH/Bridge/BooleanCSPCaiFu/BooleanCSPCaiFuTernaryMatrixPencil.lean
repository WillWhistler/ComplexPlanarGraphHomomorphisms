module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTernaryDeterminantQuadratic

/-!
# Rank-one matrix pencils in Cai–Fu Lemma 7.3

The three determinant coefficients of the first-port contraction
vanish precisely when the two binary slice matrices form a pencil
whose every member is singular. If the first slice has a nonzero
top-left entry, the two slices share a row factor or a column
factor. This is the algebraic split used after (7.44).
-/

@[expose] public section

namespace SymPlGH.Bridge

variable {K : Type} [Field K]

/-- Two singular two-by-two matrices with zero mixed determinant
share a row or column factor, expressed without division. The
nonzero corner chooses a common projective frame. -/
theorem caiFuRankOnePencil_commonFactor_of_corner
    (a b c d e f g h : K)
    (ha : a ≠ 0)
    (hfirst : a * d - b * c = 0)
    (hmixed : a * h + e * d - b * g - f * c = 0)
    (hsecond : e * h - f * g = 0) :
    (a * f = b * e ∧ a * h = b * g) ∨
      (a * g = c * e ∧ a * h = c * f) := by
  have hproduct :
      (a * f - b * e) * (a * g - c * e) = 0 := by
    have hsecond' : f * g - e * h = 0 := by
      linear_combination -hsecond
    calc
      _ = a ^ 2 * (f * g - e * h) +
          a * e * (a * h + e * d - b * g - f * c) -
          e ^ 2 * (a * d - b * c) := by ring
      _ = 0 := by rw [hsecond', hmixed, hfirst]; ring
  rcases mul_eq_zero.mp hproduct with hrow | hcolumn
  · left
    have hcorner : a * (a * h - b * g) = 0 := by
      calc
        _ = a * (a * h + e * d - b * g - f * c) -
            e * (a * d - b * c) +
            c * (a * f - b * e) := by ring
        _ = 0 := by rw [hmixed, hfirst, hrow]; ring
    exact ⟨sub_eq_zero.mp hrow,
      sub_eq_zero.mp ((mul_eq_zero.mp hcorner).resolve_left ha)⟩
  · right
    have hcorner : a * (a * h - c * f) = 0 := by
      calc
        _ = a * (a * h + e * d - b * g - f * c) -
            e * (a * d - b * c) +
            b * (a * g - c * e) := by ring
        _ = 0 := by rw [hmixed, hfirst, hcolumn]; ring
    exact ⟨sub_eq_zero.mp hcolumn,
      sub_eq_zero.mp ((mul_eq_zero.mp hcorner).resolve_left ha)⟩

end SymPlGH.Bridge
