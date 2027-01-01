module

public import SymPlGH.Decision.Branch.Rel
public import SymPlGH.Decision.RealTest.FixedTablesComplex

/-!
# A sorted code extending the numbers of a code

Lemma 45.1(c) (the reduction on codes). For the
completeness of the reduction, the sorted matrix of Lemma 45.1 at FRT is written as a
code `c'` whose descriptions extend those of `c`: after the descriptions of `c`
come zeros up to an even index `E` beyond every variable used by `c`, then the
real and imaginary parts of the prescribed algebraic numbers `z 0, z 1, …`, the
entry `(x, α)` of `c'` being the complex unknown `E/2 + x n + α` and `ν` the
unknown `E/2 + q n` (`exists_extCode`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Branch

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest

/-- The real coordinates of the numbers `z 0, …, z (k-1)`. -/
def coords (z : ℕ → ℂ) (k : ℕ) : List ℝ :=
  List.ofFn fun i : Fin (2 * k) => if i.val % 2 = 0 then (z (i.val / 2)).re else (z (i.val / 2)).im

end SymPlGH.Decision.Branch
