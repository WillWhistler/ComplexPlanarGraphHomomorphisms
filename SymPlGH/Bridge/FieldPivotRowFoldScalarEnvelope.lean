module

public import SymPlGH.Bridge.FieldPivotRowFoldCorrect
public import SymPlGH.Complexity.PolynomialBound

/-!
# Scalar envelope for the physical stored-pivot row fold

The exact fixed-field row step is already a standard TM2. Iterating
it needs a bound on the *complete intermediate row*, not merely a
one-step bit-cost theorem. A pointwise original-input polynomial
bound on every prefix field entry, together with the proved constant
physical row length, supplies the threaded host's prefix-state
contract. The scalar envelope for the compact feature-basis rows is not
established here.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

variable {d : ℕ} (P : Presentation d)

private noncomputable abbrev rowEncoding :=
  listBitEncoding P.bitEncoding

private noncomputable abbrev pivotRowEncoding :=
  prodBitEncoding natBitEncoding (rowEncoding P)

end SymPlGH.Bridge
