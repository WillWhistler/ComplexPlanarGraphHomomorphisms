module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixCableCode

/-!
# Source-paid size of fixed-width cable CSP codes

The public graph encoding charges linearly for declared vertices and
edge occurrences. The printed `2*k`-port CSP words have a quadratic
source-paid envelope at each fixed cable width `k`.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Problem
open SymPlGH.Problem.CSP

private theorem natBitEncoding_size_le_self (index : ℕ) :
    natBitEncoding.size index ≤ index := by
  induction index with
  | zero =>
      rw [natBitEncoding_size_eq_natSize]
      decide
  | succ index ih =>
      have h := natBitEncoding_size_succ_le index
      omega

end SymPlGH.Problem.GraphMatrix
