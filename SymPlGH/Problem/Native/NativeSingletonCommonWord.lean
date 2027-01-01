module

public import SymPlGH.Problem.Native.NativeSquareWordTransport
public import SymPlGH.Problem.SingletonSquareColours
public import SymPlGH.Problem.NativeField.NativeFieldDecoderFactor

/-!
# A common ordered right word for the singleton square carriers

The left word changes shore through the actual inverse square source
at every slot. The right word preserves its colour. Both reads use
the original coefficient field and carry their original input current.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.Envelope SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix BigOperators

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

local notation "Left[" n "]" => (fun _ : Fin n => false)
local notation "Right[" n "]" => (fun _ : Fin n => true)

end SymPlGH.TwoSorted.FieldReaderCycle
