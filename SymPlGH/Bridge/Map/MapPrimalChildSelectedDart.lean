module

public import SymPlGH.Bridge.Map.MapPrimalRootNumericScan
public import SymPlGH.Complexity.Structured.NumericSelectedChild
public import SymPlGH.Source.Numeric.NumericSelectedChildTourProgram
public import SymPlGH.Source.Numeric.NumericMapVertexRepresentativesProgram
public import SymPlGH.Source.Numeric.NumericSelectedChildRowsProgram

/-!
# Selected-dart test for physical primal children

On an incident vertex row, a dart contributes a child precisely when
its opposite endpoint is not the root and that endpoint selected the
dart as its parent edge. The parent-vertex comparison then follows
from the tree certificate. This removes one lookup from the numeric
child-row printer while retaining the physical cyclic order.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.Structured

variable {code : MapCode} {hwell : code.WellFormed}
    (certificate : MapTreeCotreeCertificate code hwell)

/-- The physical pairing row, in public dart order. -/
def _root_.SymPlGH.Source.MapCode.pairingIdentifiers
    (code : MapCode) : List ℕ :=
  List.ofFn fun dart : Fin code.dartCount =>
    (code.pairing dart).val

/-- The selected parent dart at the canonical identifier of every
primal vertex. Entries at noncanonical dart indices are harmless. -/
def MapTreeCotreeCertificate.primalSelectedDartIdentifiers : List ℕ :=
  List.ofFn fun dart : Fin code.dartCount =>
    (certificate.primalDart
      (numericVertexBefore code hwell dart)).val

end SymPlGH.Bridge
