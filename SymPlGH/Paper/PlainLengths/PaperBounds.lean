module

public import SymPlGH.Paper.PlainLengths.PaperInstance

/-!
# The printed lengths of Theorem 44.4 at the plain lengths

At plain wires of chain length `2q + 2` (`alphabetCL_detector_le`), the integers of the plain chain at
`paperLengthsP` are the printed lengths of Step 4 and Step 5 of the proof of Theorem 44.4:

* `paperLengthsP_wrapLenP_conjLen`: the wraps have at most `l_cj` plain wires;
* `paperLengthsP_oddWP`: the presented objects have at most `W₀ = max l_cj l_rel` plain wires;
* `ansLenPaper_eq_fixLen_answer`: the answer row is the third term of `l_fix`;
* `fixLen_le_memPaper_ans`: `max l_fix (l_cj t)` is within the membership length and the answer row.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Loops.Cut

/-- At plain wires of chain length `2q + 2`, the wraps have at most `l_cj` plain wires. -/
theorem paperLengthsP_wrapLenP_conjLen (k c q : ℕ) :
    wrapLenP paperLengthsP.toOddLengths k c (2 * q + 2) = conjLen k c q := by
  rw [paperLengthsP_wrapLenP]
  unfold conjLen
  omega

/-- At plain wires of chain length `2q + 2`, the presented objects have at most `W₀ = max l_cj l_rel` plain wires. -/
theorem paperLengthsP_oddWP (k c q : ℕ) :
    oddWP paperLengthsP.toOddLengths k c (2 * q + 2) = max (conjLen k c q) (relLenClosed k c) := by
  unfold oddWP
  rw [paperLengthsP_wrapLenP_conjLen, ← paperLengthsP_rel]

/-- **The answer row of `l_fix` is `ansLenPaper`** at `l_pre = p`, `l_gw = inStrLen` and `W₀ = max l_cj l_rel`. -/
theorem ansLenPaper_eq_fixLen_answer (k c q p : ℕ) :
    SymPlGH.Decision.Compile.Bal.OddCol.ansLenPaper p (inStrLen k c) (max (conjLen k c q) (relLenClosed k c)) =
      (p + 4) * (2 + redB (answerLetters p (inStrLen k c))) *
        (max (conjLen k c q) (relLenClosed k c) + 2) ^ (answerLetters p (inStrLen k c) + 2) := rfl

/-- **The printed `l_fix` is within the membership length and the answer row**: at plain wires of chain length
`2q + 2`, `max l_fix (l_cj t)` is at most the larger of `memPaper` and the answer row at `l_pre = p`. -/
theorem fixLen_le_memPaper_ans (k c q p t : ℕ) :
    max (fixLenClosed k c q p) (conjLen k c q * t) ≤
      max (memPaper k c (2 * q + 2) t)
        (SymPlGH.Decision.Compile.Bal.OddCol.ansLenPaper p (inStrLen k c) (max (conjLen k c q) (relLenClosed k c))) :=
            by
  have hcj : 2 * gradeWireLen k c + (2 * q + 2) + 1 = conjLen k c q := by unfold conjLen; omega
  rw [ansLenPaper_eq_fixLen_answer]
  unfold fixLenClosed fixLen memPaper
  rw [hcj]
  unfold relLenClosed
  omega

end SymPlGH.Decision.Loops.Cut
