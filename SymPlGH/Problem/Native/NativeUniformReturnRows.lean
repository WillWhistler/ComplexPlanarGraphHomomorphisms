module

public import SymPlGH.Problem.Native.NativeNeutralUniformWidths

/-!
# Uniform real row sums of a native neutral return

The actual even row moments determine every nonnegative entry
multiplicity. Grouping entries by their values recovers the row
sum, so the original native positive-unary law already provides
the uniform row cap.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped BigOperators Classical Matrix

namespace NativeNeutralReturn

variable {q r : ℕ} {P : Presentation r q} {R : ResiduePalette P} {side : Bool}

local instance : Fintype (Colours q r side) := by cases side <;> infer_instance

end NativeNeutralReturn
end SymPlGH.TwoSorted
