module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTheorem57SparseCrossZeroTop
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBinaryCoreSubstitution
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTheorem57SparseCrossDirect

/-!
# Paying for the sparse-cross unit-top boundary

The literal four-port crossing can be adjoined as one fixed right
signature and then eliminated by the checked scalar-corrected
substitution query. This records the exact paid boundary; any
nonplanar-to-planar source reduction using the crossing is separate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu

/-- The clockwise Boolean crossing relation, with ports zero/two
and one/three on the same wire. -/
def caiFuSparseCrossingSignature {K : Type} [Field K] :
    Statement.Signature K 2 where
  arity := 4
  table bits := caiFuSparseCrossTopTable 1 bits

end SymPlGH.Bridge
