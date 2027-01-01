module

public import SymPlGH.Problem.SupportedSchurFeature
public import SymPlGH.Core.PositiveHadamardPowerClosureCompatibility
public import SymPlGH.Core.MonoidCharacterClassTransfer

/-!
# Native Hadamard closure of an integer Schur feature

Normalize the source by its nonzero reference entry. Monomials with
the same nonzero normalized value have the same specialized value.
Positive moments recover this monomial identity even on zero support.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.SupportedSchurFeature

open SymPlGH
open scoped Classical BigOperators

variable {I K : Type} [Fintype I] [Field K] {A : I → K}
    (F : SupportedSchurFeature A)

/-- An actual table's scalar normalization is another representative
of that actual table. It puts every supported entry in the ratio group. -/
def normalized (i : I) : K := A i / (F.reference : K)

end SymPlGH.TwoSorted.SupportedSchurFeature
