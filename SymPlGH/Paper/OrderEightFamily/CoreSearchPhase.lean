module

public import SymPlGH.Paper.OrderEightFamily.CoreSearchPhaseEight

/-!
# The searches over cores with a parity form

The staged search of `CoreSearch` for every order `n ≤ 8` and every parity form of dimension
`k ≥ 1` with `2ᵏ` dividing `n`, the parity class of the colour `x` being `x mod 2ᵏ`: every core of
this shape whose rows are orthogonal or equal is one of the twelve cores after a renumbering of
the colours fixing `0`, or fails the path with a loop. Each case is one kernel evaluation.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEightFamily.Cores

theorem phaseSearch_two_one :
    search (blockBase 1 0) keepAll (phaseLeaf 2) 1 1 (start 2) = true := by
  decide +kernel

theorem phaseSearch_four_one :
    search (blockBase 1 0) keepAll (phaseLeaf 4) 3 1 (start 4) = true := by
  decide +kernel

theorem phaseSearch_four_hyp :
    search (blockBase 2 0) keepAll (phaseLeaf 4) 3 1 (start 4) = true := by
  decide +kernel

theorem phaseSearch_four_two :
    search (blockBase 2 1) keepAll (phaseLeaf 4) 3 1 (start 4) = true := by
  decide +kernel

theorem phaseSearch_six_one :
    search (blockBase 1 0) keepAll (phaseLeaf 6) 5 1 (start 6) = true := by
  decide +kernel

theorem phaseSearch_eight_hyp :
    search (blockBase 2 0) keepAll (phaseLeaf 8) 7 1 (start 8) = true := by
  decide +kernel

theorem phaseSearch_eight_two :
    search (blockBase 2 1) keepAll (phaseLeaf 8) 7 1 (start 8) = true := by
  decide +kernel

theorem phaseSearch_eight_three :
    search (blockBase 3 0) keepAll (phaseLeaf 8) 7 1 (start 8) = true := by
  decide +kernel

/-- The searches over cores with a parity form succeed. -/
theorem phase_search {n kp form : ℕ} (h1 : 1 ≤ n) (h8 : n ≤ 8) (hkp : kp ∈ [1, 2, 3]) (hform : form ∈ formsOf kp)
    (hdvd : n % 2 ^ kp = 0) :
    search (blockBase kp form) keepAll (phaseLeaf n) (n - 1) 1 (start n) = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hkp
  rcases hkp with rfl | rfl | rfl
  · simp only [formsOf, List.mem_singleton] at hform
    subst hform
    interval_cases n <;> simp at hdvd
    exacts [phaseSearch_two_one, phaseSearch_four_one, phaseSearch_six_one, phaseSearch_eight_one]
  · simp only [formsOf, List.mem_cons, List.not_mem_nil, or_false] at hform
    interval_cases n <;> simp at hdvd <;> rcases hform with rfl | rfl
    exacts [phaseSearch_four_hyp, phaseSearch_four_two, phaseSearch_eight_hyp,
      phaseSearch_eight_two]
  · simp only [formsOf, List.mem_singleton] at hform
    subst hform
    interval_cases n <;> simp at hdvd
    exact phaseSearch_eight_three

end SymPlGH.Paper.OrderEightFamily.Cores
