module

public import SymPlGH.FiniteType.ReturnExport
public import SymPlGH.Structure.Rectangular.SortedUnaryTest

/-!
# Corollary 26.8 (infinite type: hard, or a pump), as printed

If a sheet has infinite type, its problem is `#P`-hard or it has a pump: an exact two-terminal
value at the period whose complex image is a nonzero multiple of a real pump matrix. The unary
test at one terminal (Theorem 26.1) is discharged by `unaryTestOfNonhard`. Stated for every
sheet, and in the two forms read by the ordinary and the sorted necessity theorems.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace SymPlGH.Paper.Section26

open SymPlGH.Assembly SymPlGH.Hardness.Ordinary SymPlGH.Structure.Rectangular

/-- **Corollary 26.8**: for every sheet that is not `#P`-hard and fails finite type there is a
neutral pump; likewise in the ordinary and the sorted forms, at the period of every lift. -/
theorem corollary_26_8 : ReturnTheorem ∧ OrdinaryNeutralPump ∧ SortedNeutralPump :=
  ⟨returnTheorem unaryTestOfNonhard, ordinaryNeutralPump_of_unaryTest unaryTestOfNonhard,
    sortedNeutralPump_of_unaryTest unaryTestOfNonhard⟩

end SymPlGH.Paper.Section26
