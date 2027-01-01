module

public import SymPlGH.Paper.Section13NumberedWires

/-!
# A name in plain letters for the exchange of numbered label wires (Lemma 13.19)

`numberedBeta2_exchange` is `numberedBeta₂_exchange`: passing two label wires through each other
exchanges their numbers, `β_{ij} (1 ⊗ P) = β_{ji}` with the self-passage `P` of the code.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.NumberedWires

/-- **Passing two label wires through each other exchanges their numbers** (Lemma 13.19):
`β_{ij} (1 ⊗ P) = β_{ji}` with the self-passage `P` of the code. -/
alias numberedBeta2_exchange := numberedBeta₂_exchange

end SymPlGH.Paper.NumberedWires
