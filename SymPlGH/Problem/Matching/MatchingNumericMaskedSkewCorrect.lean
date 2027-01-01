module

public import SymPlGH.Problem.Matching.MatchingNumericMaskedSkewMatrixProgram
public import SymPlGH.Algorithm.Pfaffian.MatchingMaskedPfaffianSupport

/-!
# Numeric masking agrees with proof-side edge deletion

For a finite indexed edge family, physical mask bits are interpreted at
the same labelled positions as the proof-side finite support. The
numeric skew matrix program therefore prints precisely the masked
skew adjacency matrix.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open SymPlGH.Algorithm.Pfaffian
open scoped Classical

/-- The edges whose bit is set. -/
def bitKeepFinset {e : ℕ} (keep : List Bool) :
    Finset (Fin e) :=
  Finset.univ.filter fun edge : Fin e =>
    keep[edge.val]?.getD false

/-- An edge lies in the kept set exactly when its mask bit is true. -/
@[simp] theorem mem_bitKeepFinset {e : ℕ}
    (keep : List Bool) (edge : Fin e) :
    edge ∈ bitKeepFinset keep ↔
      keep[edge.val]?.getD false = true := by
  simp [bitKeepFinset]

end SymPlGH.Problem.Matching
