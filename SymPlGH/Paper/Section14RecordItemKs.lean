module

public import SymPlGH.Paper.Section14RecordInterface

/-!
# The key and the side of an item (proof of Lemma 14.23)

An item of a reading is told apart from the others by its key and its side (`RItem.ks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

/-- The key and the side of an item. -/
def RItem.ks (it : RItem) : ℕ × Option Bool := (it.key, it.side)

end SymPlGH.Paper.Section14Record
