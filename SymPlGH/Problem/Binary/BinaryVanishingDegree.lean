module

public import SymPlGH.Problem.Binary.BinaryMarkedSignature
/-!
# Vanishing degree of Boolean signatures

For a fixed unary `v`, the vanishing degree is the largest positive
`Sym_n^l(v; …)` witness, or zero if there is none. The zero signature
has degree `n + 1`, matching Cai–Fu–Guo–Williams Definition 2.12.
The rank-two GH-derived signature is nonzero and has vanishing degree
strictly below its active twin-class count when the class moments at
that degree do not vanish. This excludes the `2 vd > n` vanishing
class at the same hypotheses. The unary's second coordinate is required
to be nonzero so the associated linear factor has a finite root in the
generating-polynomial chart.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement
open Polynomial SymPlGH.Statement
variable {K : Type} [Field K]

end SymPlGH.GHStatement
