module

public import SymPlGH.Paper.PlainLengths.SheetSupply
public import SymPlGH.Paper.PlainLengths.PaperBounds

/-!
# Theorem 44.4 with the printed membership bound

At the lengths `paperLengthsP`, the membership bound of the chain is the printed bound of Step 5 of the proof of
Theorem 44.4:

* `memLen_eq_printed`: the larger of the answer row and the membership length `memPaper` is `max l_fix (l_cj t)`;
* `detDFP_paper_eq`, `detD0P_paper_eq`: at the integers of a code, with `q = q_in^4`, the cutoff `ℓ`, `l_pre = 3u`
  and plain wires of chain length `2q + 2`, the word length of the memberships at generators of at most `t` wires
  is `max l_fix (l_cj t)`, in particular at the bound `detMgP` on the generators;
* `sortedOdd_soundComplete`: **Theorem 44.4**, the bounded specification of the sorted odd branch at the integers of
  `paperLengthsP` is sound and complete.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Loops.Cut

open SymPlGH.Decision.Compile.Bal.OddCol (ansLenPaper)

/-- **The membership bound is the printed one**: the answer row together with the membership length `memPaper` at
plain wires of chain length `2q + 2` is `max l_fix (l_cj t)`. -/
theorem memLen_eq_printed (k c q p t : ℕ) :
    max (ansLenPaper p (inStrLen k c) (max (conjLen k c q) (relLenClosed k c))) (memPaper k c (2 * q + 2) t) =
      max (fixLenClosed k c q p) (conjLen k c q * t) := by
  refine le_antisymm (max_le ?_ (memPaper_le_fixLen k c q p t)) ?_
  · rw [ansLenPaper_eq_fixLen_answer]
    unfold fixLenClosed fixLen relLenClosed
    exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  · exact (fixLen_le_memPaper_ans k c q p t).trans (max_comm _ _).le

end SymPlGH.Decision.Loops.Cut

namespace SymPlGH.Decision.Compile.Bal.OddCol

open SymPlGH.Decision.Loops.Cut

/-- **The word length of the memberships at the integers of a code is the printed bound**: at `paperLengthsP`, with
the answer row as the fixed bound, at generators of at most `t` wires it is `max l_fix (l_cj t)` at `q = q_in^4`,
the cutoff `ℓ`, the reference dimension `k` and `l_pre = 3u`. -/
theorem detDFP_paper_eq (x : OddInts) (t : ℕ) :
    detDFP paperLengthsP (oddTableK (oddTableQ x.1 x.2.1))
        (max 4 ((oddWordLen (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1 + 2) * (2 * oddTableK (oddTableQ x.1 x.2.1) - 1)))
        (2 * oddTableQ x.1 x.2.1 + 2) (ansRowP paperLengthsP x) t =
      max (fixLenClosed (oddTableK (oddTableQ x.1 x.2.1))
          (max 4 ((oddWordLen (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1 + 2) * (2 * oddTableK (oddTableQ x.1 x.2.1) - 1)))
          (oddTableQ x.1 x.2.1) (3 * oddTableU (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1))
        (conjLen (oddTableK (oddTableQ x.1 x.2.1))
          (max 4 ((oddWordLen (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1 + 2) * (2 * oddTableK (oddTableQ x.1 x.2.1) - 1)))
          (oddTableQ x.1 x.2.1) * t) := by
  unfold detDFP ansRowP
  rw [paperLengthsP_oddWP]
  exact memLen_eq_printed _ _ _ _ t

/-- **The bound of the memberships at the sum of the corners is the printed bound** `max l_fix (l_cj mg)` at the
bound `mg = detMgP` on the generators. -/
theorem detD0P_paper_eq (x : OddInts) :
    detD0P paperLengthsP (2 * oddTableQ x.1 x.2.1) (oddDimP (oddTableQ x.1 x.2.1)) (oddTableK (oddTableQ x.1 x.2.1))
        (max 4 ((oddWordLen (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1 + 2) * (2 * oddTableK (oddTableQ x.1 x.2.1) - 1)))
        (2 * oddTableQ x.1 x.2.1 + 2) (ansRowP paperLengthsP x) =
      max (fixLenClosed (oddTableK (oddTableQ x.1 x.2.1))
          (max 4 ((oddWordLen (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1 + 2) * (2 * oddTableK (oddTableQ x.1 x.2.1) - 1)))
          (oddTableQ x.1 x.2.1) (3 * oddTableU (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1))
        (conjLen (oddTableK (oddTableQ x.1 x.2.1))
          (max 4 ((oddWordLen (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1 + 2) * (2 * oddTableK (oddTableQ x.1 x.2.1) - 1)))
          (oddTableQ x.1 x.2.1) *
          detMgP paperLengthsP (2 * oddTableQ x.1 x.2.1) (oddDimP (oddTableQ x.1 x.2.1))
            (oddTableK (oddTableQ x.1 x.2.1))
            (max 4 ((oddWordLen (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1 + 2) * (2 * oddTableK (oddTableQ x.1 x.2.1) - 1)))
            (2 * oddTableQ x.1 x.2.1 + 2) (ansRowP paperLengthsP x)) :=
  detDFP_paper_eq x _

end SymPlGH.Decision.Compile.Bal.OddCol

namespace SymPlGH.Paper.PlainLengths

open SymPlGH.Decision.Loops.Cut SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Compile.Bal.OddCol

/-- **Theorem 44.4** (shapes): the bounded specification of the sorted odd branch at the integers `oddIntsP` and the
size bound `oddGBP` of the grading part of the lengths `paperLengthsP` of Steps 4 and 5 of its proof, with the
memberships within `reqLenP`, is sound and complete. Its memberships are checked at the printed bound `max l_fix (l_cj mg)` (`detD0P_paper_eq`). -/
theorem sortedOdd_soundComplete :
    SymPlGH.Decision.Bounded.BranchSoundBP (fun _ => oddGSpec oddMoreW oddMoreW_computable
        (oddCSizeP paperLengthsP (oddIntsP paperLengthsP) (fun c => reqLenP paperLengthsP (oddIntsP paperLengthsP c))
          fun c => oddGBP paperLengthsP (oddIntsP paperLengthsP c))
        (oddCSizeP_computable paperLengthsP_valid paperLengthsP_memValid
          (oddIntsP_computable paperLengthsP_valid paperLengthsP_memValid)
          (reqLenP_oddIntsP_computable paperLengthsP_valid paperLengthsP_memValid)
          (oddGBP_oddIntsP_computable paperLengthsP_valid paperLengthsP_memValid)))
      .sortedOdd ∧
    SymPlGH.Decision.Bounded.BranchCompleteB (fun _ => oddGSpec oddMoreW oddMoreW_computable
        (oddCSizeP paperLengthsP (oddIntsP paperLengthsP) (fun c => reqLenP paperLengthsP (oddIntsP paperLengthsP c))
          fun c => oddGBP paperLengthsP (oddIntsP paperLengthsP c))
        (oddCSizeP_computable paperLengthsP_valid paperLengthsP_memValid
          (oddIntsP_computable paperLengthsP_valid paperLengthsP_memValid)
          (reqLenP_oddIntsP_computable paperLengthsP_valid paperLengthsP_memValid)
          (oddGBP_oddIntsP_computable paperLengthsP_valid paperLengthsP_memValid)))
      .sortedOdd :=
  SymPlGH.Evaluation.Odd.Record.sortedOdd_soundComplete_paper

end SymPlGH.Paper.PlainLengths
