module

public import SymPlGH.Paper.PlainLengths.PaperInstance

/-!
# The memberships of a generator at the printed lengths (Table 45.bounds, rows 22, 24, 25)

The membership length of the lengths `paperLengthsP` of the proof of Theorem 44.4 at the alphabet of
chain length `2n′ + 2`, for a generator of `t` wires, is at most `max {l_fix, l_cj t}`: the inner
term of the function `G` of row 25 (`memPaper_le_fix`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Decision.Loops.Cut

/-- The plain wires of a conjugate at the alphabet of chain length `2q + 2` are `l_cj`. -/
theorem wrapLen_eq_conjLen (k c q : ℕ) : 2 * gradeWireLen k c + (2 * q + 2) + 1 = conjLen k c q := by
  unfold conjLen
  omega

/-- **The memberships of a generator of `t` wires have at most `max {l_fix, l_cj t}` plain wires**
(Table 45.bounds, rows 24 and 25): the normal wires, the overlaps and the carried wires are within
`l_fix`, and the wraps of the generator within `l_cj t`. -/
theorem memPaper_le_fix (k c q p t : ℕ) :
    memPaper k c (2 * q + 2) t ≤ max (fixLenClosed k c q p) (conjLen k c q * t) := by
  unfold memPaper
  rw [wrapLen_eq_conjLen]
  obtain ⟨-, h2, -, h4, -⟩ := membership_le_fixLen k c q p (derLen k c (inStrLen k c)) (inStrLen k c)
  have h3 : 2 * (1 + redB (2 * ordLen k c)) * relLenClosed k c * conjLen k c q ^ (2 * ordLen k c) ≤
      fixLenClosed k c q p := by
    unfold fixLenClosed fixLen relLenClosed
    exact (le_max_left _ _).trans (le_max_right _ _)
  have h2' : 2 * relLenClosed k c + 2 * conjLen k c q ^ ordLen k c ≤ fixLenClosed k c q p := h2
  have h4' : 2 * relLenClosed k c + conjLen k c q ^ inStrLen k c ≤ fixLenClosed k c q p := h4
  exact max_le (max_le (h2'.trans (le_max_left _ _)) (h3.trans (le_max_left _ _)))
    (max_le (h4'.trans (le_max_left _ _)) (le_max_right _ _))

end SymPlGH.Decision.Loops.Cut
