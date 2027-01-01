module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTheorem57SparseCrossSignAlgebra
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualSelectedPortSign
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTheorem57SparseCrossDiagonal
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgatePairSquareResources

/-!
# Actual sparse crossed sign correction

Dress port zero when the `1010` coefficient is negative, and port one
when the `0101` coefficient is negative. Each attachment uses the
supplied right sign, the named left binary equality for its shore
transfer, and a supplied unit right equality for the actual wire.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu

variable {K : Type} [Field K] {palette : Palette K 2}

/-- The physical sign attachments, in original clockwise order. -/
noncomputable def caiFuSparseCrossSignPorts (beta gamma : K) : List (Fin 4) := by
  classical
  exact (if gamma = 1 then [] else [0]) ++
    (if beta = 1 then [] else [1])

end SymPlGH.Bridge
