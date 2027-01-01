module

public import SymPlGH.Paper.Section15CentreRelationsAt
public import SymPlGH.Paper.Section15CentreCornerTrace

/-!
# The relations of the corner at the centre wire of a component

`FineCut.centreCornerRelationsAt`: the relations of the corner at the centre wire of a component, with the trace law
`FineCut.chainCorner_trace`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Fine SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  {d : FineCodeData X CR CL} (c : SymPlGH.Evaluation.Odd.Fine.FineCut d)

/-- **The relations of the corner at the centre wire of a component.** -/
theorem FineCut.centreCornerRelationsAt : CentreCornerRelations (FineCut.centreWire c) :=
  FineCut.centreCornerRelations (FineCut.chainCorner_trace c)

end SymPlGH.Paper.Section15
