module

public import SymPlGH.Paper.Section14RecordStepInterface

/-!
# The inverse of the rotation on a dart code (proof of Lemma 14.23)

`DartCode.Linv c i` is the dart that the rotation `L` of the dart code `c` carries to `i` (the dart itself where no
dart is carried to it).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

namespace DartCode

variable (c : DartCode)

/-- The inverse of the rotation (the dart itself where no dart is rotated onto it). -/
def Linv (i : ℕ) : ℕ := ((List.range c.count).find? fun j => decide (c.L j = i)).getD i

end DartCode

end SymPlGH.Paper.Section14Record
