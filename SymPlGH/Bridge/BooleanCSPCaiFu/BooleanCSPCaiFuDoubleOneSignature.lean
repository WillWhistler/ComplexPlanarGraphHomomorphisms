module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTwoPinNumericProgram
/-!
# One right binary resource for a paired one-bit normalization

The paper's even-mask step uses a single named right binary tensor
supported only at `(1,1)`. Its scalar enters once per physical pair.
The pointwise factorization below connects its semantic contribution
to the checked two-unary XOR calculation without identifying their
different physical planar codes.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {F : Type} [Field F]

/-- The one physical right binary double-one tensor. -/
def caiFuScaledDoubleOneSignature (scalar : F) :
    Statement.Signature F 2 where
  arity := 2
  table bits :=
    if bits 0 = 1 ∧ bits 1 = 1 then scalar else 0

end SymPlGH.Bridge
