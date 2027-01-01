module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWRecursiveActualTransfer

/-!
# Planar recursive binary starter chains

For a two-left-port starter B and a standard one-wire transfer T, each
recursive step joins the non-fixed starter port to T's right port. This
retains two left boundary ports and a literal outer-plane certificate.
The ordered value is `T^m * B`; in the degree-three/four instances,
`T = Bₖ * G` with Bₖ the checked parallel-path factor. The spectral
condition and costed source printer are separate obligations.
-/

@[expose] public section

namespace SymPlGH.Bridge
open SymPlGH.Statement
open scoped Matrix
variable {K : Type} [Field K] {palette : Palette K 2}

/-- The matrix of the transfer `T`. -/
def guoWilliamsActualStarterTMatrix
    (T : PaletteFormalBoundary palette (PaletteFlagGadget.standardColour 1 1)) :
    Matrix (Fin 2) (Fin 2) K :=
  fun row column => T.sourceValue ![column,row]

end SymPlGH.Bridge
