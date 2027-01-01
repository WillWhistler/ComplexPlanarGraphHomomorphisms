module

public import SymPlGH.Assembly.CellsJEndMomentWired
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPadCutClose

/-!
# The data of the end-cut moment at every cell (Lemma 15.17)

See Lemma 15.17.

The leaf `hfk` of `cellsJOneColumn_of_endMoment` (`cellsJEndMomentData`): `cellsJEndMomentData_wired` with the trace
of the block at the copied point pair of the cut end cut equal to the trace of the carrier end cut
(`RNatCell.cellsJ_hbr_cut`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Assembly.OuterJoin

/-- **The data of the end-cut moment at every cell**: the leaf `hfk` of
`cellsJOneColumn_of_endMoment`. -/
theorem cellsJEndMomentData :
    type_of% (@cellsJEndMomentData_wired fun {q P Rp D s} C hs finite roots pair _ _ S cell =>
      SymPlGH.Evaluation.Odd.Record.RNatCell.cellsJ_hbr_cut cell) :=
  @cellsJEndMomentData_wired fun {q P Rp D s} C hs finite roots pair _ _ S cell =>
    SymPlGH.Evaluation.Odd.Record.RNatCell.cellsJ_hbr_cut cell

end SymPlGH.Assembly.OuterJoin
