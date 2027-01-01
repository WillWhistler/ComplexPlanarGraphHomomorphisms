module

public import SymPlGH.Paper.Section44CandidateSize
public import SymPlGH.Paper.Section44MembershipLength

/-!
# The lengths of the memberships grow with the cutoff (Table 45.bounds, rows 22, 24)

`l_cj = conjLen k c q` and `l_fix = fixLenClosed k c q p` grow with the cutoff `c ≥ 1` and with
`p` (`conjLen_le_cut`, `fixLenClosed_le_cut`); hence the memberships of a generator of `t` wires at
a cutoff `ℓ ≤ ℓ′` have at most `max {l_fix, l_cj t}` plain wires computed at `ℓ′`
(`memPaper_le_fix_cut`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Paper.CandidateSize

open SymPlGH.Decision.Loops.Cut

variable {k c c' : ℕ} (hcc : c ≤ c') (hc : 1 ≤ c)
include hcc hc

omit hc in
theorem conjLen_le_cut (q : ℕ) : conjLen k c q ≤ conjLen k c' q := by
  unfold conjLen
  have := gradeWireLen_le (k := k) le_rfl hcc
  omega

theorem fixLenClosed_le_cut (q : ℕ) {p p' : ℕ} (hp : p ≤ p') : fixLenClosed k c q p ≤ fixLenClosed k c' q p' := by
  unfold fixLenClosed fixLen answerLetters
  have hI := inStrLen_le (k := k) le_rfl hcc
  have hd := derLen_le (k := k) le_rfl hcc hc hI
  have hr := relLen_le (k := k) le_rfl hcc hc hd hI
  have hj := conjLen_le_cut hcc (k := k) q
  have ho := ordLen_le (k := k) le_rfl hcc hc
  have h0 : 0 < conjLen k c q := by unfold conjLen; omega
  have p1 := pow_le_pow_of_pos h0 hj ho
  have p2 := pow_le_pow_of_pos h0 hj (show 2 * ordLen k c ≤ 2 * ordLen k c' by omega)
  have r1 := redB_mono (show 2 * ordLen k c ≤ 2 * ordLen k c' by omega)
  have hA : (p + 4) * (inStrLen k c + 2) ≤ (p' + 4) * (inStrLen k c' + 2) := by gcongr
  have r2 := redB_mono hA
  have hM : max (conjLen k c q) (relLen k c (derLen k c (inStrLen k c)) (inStrLen k c)) + 2 ≤
      max (conjLen k c' q) (relLen k c' (derLen k c' (inStrLen k c')) (inStrLen k c')) + 2 := by
    have := max_le_max hj hr
    omega
  have p3 := pow_le_pow_of_pos (Nat.succ_pos _) hM (Nat.add_le_add_right hA 2)
  gcongr

/-- **The memberships of a generator of `t` wires at the cutoff `c` are within `max {l_fix, l_cj t}` at
any larger cutoff `c′`** (and any `p`). -/
theorem memPaper_le_fix_cut (q p t : ℕ) :
    memPaper k c (2 * q + 2) t ≤ max (fixLenClosed k c' q p) (conjLen k c' q * t) :=
  (memPaper_le_fix k c q p t).trans (max_le_max (fixLenClosed_le_cut hcc hc q le_rfl)
    (Nat.mul_le_mul_right _ (conjLen_le_cut hcc q)))

end SymPlGH.Paper.CandidateSize
