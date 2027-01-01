module

public import SymPlGH.Paper.OrderEightFamily.CoreSearch

/-!
# The search over real cores of order at most eight

The staged search of `CoreSearch` with all base exponents `0` (real cores), row `1` sorted from
column `2` on, succeeds at every order `n ≤ 8`: every real core of order `n` whose rows are
orthogonal or equal, row `1` sorted, is a nondegenerate symmetric bilinear form in normal form on
its twin classes, after a renumbering of the colours fixing `0`. Each order is one kernel
evaluation.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEightFamily.Cores

theorem realSearch_one : search (fun _ _ => 0) keepSorted (realLeaf 1) 0 1 (start 1) = true := by
  decide +kernel

theorem realSearch_two : search (fun _ _ => 0) keepSorted (realLeaf 2) 1 1 (start 2) = true := by
  decide +kernel

theorem realSearch_three :
    search (fun _ _ => 0) keepSorted (realLeaf 3) 2 1 (start 3) = true := by
  decide +kernel

theorem realSearch_four :
    search (fun _ _ => 0) keepSorted (realLeaf 4) 3 1 (start 4) = true := by
  decide +kernel

theorem realSearch_five :
    search (fun _ _ => 0) keepSorted (realLeaf 5) 4 1 (start 5) = true := by
  decide +kernel

theorem realSearch_six :
    search (fun _ _ => 0) keepSorted (realLeaf 6) 5 1 (start 6) = true := by
  decide +kernel

theorem realSearch_seven :
    search (fun _ _ => 0) keepSorted (realLeaf 7) 6 1 (start 7) = true := by
  decide +kernel

theorem realSearch_eight :
    search (fun _ _ => 0) keepSorted (realLeaf 8) 7 1 (start 8) = true := by
  decide +kernel

/-- The search over real cores succeeds at every order from `1` to `8`. -/
theorem real_search {n : ℕ} (h1 : 1 ≤ n) (h8 : n ≤ 8) :
    search (fun _ _ => 0) keepSorted (realLeaf n) (n - 1) 1 (start n) = true := by
  interval_cases n
  exacts [realSearch_one, realSearch_two, realSearch_three, realSearch_four, realSearch_five,
    realSearch_six, realSearch_seven, realSearch_eight]

end SymPlGH.Paper.OrderEightFamily.Cores
