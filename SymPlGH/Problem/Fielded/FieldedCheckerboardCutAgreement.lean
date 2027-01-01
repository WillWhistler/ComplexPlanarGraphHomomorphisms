module

public import SymPlGH.Problem.Fielded.FieldedRootRosterReplay

/-!
# The map and original labels read from a single checkerboard row

The printed live row fixes the current map, its original names and
its face colours. A contour proof read at that row can use any
certificate of the same numbered cut.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record.FieldedCheckerboardCutRead

open SymPlGH.Source SymPlGH.Source.MapCode

variable {source : MapCode} {well : source.WellFormed} {step : FieldedCheckerboardStep}
  (C N : FieldedCheckerboardCutRead source well step)

/-- Both maps are read from the same printed rotation and pairing tables. -/
theorem current_eq : C.current = N.current :=
  checkerboardMoveRows_injective (C.rows.symm.trans N.rows)

/-- The current dart numeral is identical in both reads of this row. -/
def dartEquiv : Fin C.current.dartCount ≃ Fin N.current.dartCount :=
  finCongr (congrArg MapCode.dartCount (C.current_eq N))

/-- The dart equivalence keeps dart numbers. -/
@[simp] theorem dartEquiv_val (d : Fin C.current.dartCount) : (C.dartEquiv N d).val = d.val := rfl

end SymPlGH.Record.FieldedCheckerboardCutRead
