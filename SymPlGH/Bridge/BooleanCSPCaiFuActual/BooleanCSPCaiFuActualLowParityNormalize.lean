module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualLowParityExtension
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualDSquaredBinaryReturn

/-!
# Even-vacuum normalization over the removable parity extension

The three named low-arity parity resources are available in a fixed
extension of the original presentation. Every source boundary lifts
with the same physical code and value. The resulting normalized
boundary therefore has the exact original source table and scalar;
the extension itself has a costed elimination query.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.GHStatement (binaryXor)

/-- Lift one actual boundary through the three fixed low-parity
signature extensions without changing its physical diagram or
coefficient table. -/
def PaletteFormalBoundary.toCaiFuLowParity
    (P : Presentation 2) {n : ℕ} {word : Fin n → Bool}
    (diagram : PaletteFormalBoundary P.palette word) :
    PaletteFormalBoundary (caiFuLowParityPresentation P).palette word :=
  (((diagram.extend [caiFuEvenParitySignature (F := P.K) 1] []).extend
    [caiFuEvenParitySignature (F := P.K) 2] []).extend
    [caiFuEvenParitySignature (F := P.K) 3] [])

/-- Moving a boundary to the low-parity palette keeps its source value. -/
@[simp] theorem PaletteFormalBoundary.toCaiFuLowParity_sourceValue
    (P : Presentation 2) {n : ℕ} {word : Fin n → Bool}
    (diagram : PaletteFormalBoundary P.palette word) :
    (diagram.toCaiFuLowParity P).sourceValue = diagram.sourceValue := rfl

end SymPlGH.Bridge
