module

public import SymPlGH.Evaluation.Odd.Record.Cell.NotationBase

/-!
# Shared notations of `SymPlGH/Evaluation/Odd/Record/CellCopy`

Notations that several files of `SymPlGH/Evaluation/Odd/Record/CellCopy` declare with the same text. Each one is
declared with `hygiene false`, so the names in it are resolved where it is used, as for the local notation it
replaces. Each notation, or each set of notations that the files always declare together, is scoped in its own
namespace under `SymPlGH.Evaluation.Odd.Record.RNatCell.Notation`; a file opens with `open scoped` exactly the ones it
uses, at the place where it declared them. The notations these files share with `SymPlGH/Evaluation/Odd/Record/Cell`
come from `SymPlGH.Evaluation.Odd.Record.Cell.NotationBase`.
-/

@[expose] public section

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FEWY

set_option hygiene false in
/-- `FEWY` abbreviates a term built from `ReadWords.Words`. -/
scoped notation "FEWY" => ReadWords.Words (ReadWords.extRead (pairAct Y.M Y.xfer Y.O (corner_one Y.O.res)
  (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots C finite)
  (Y.M.pairFam Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
    (cpass_whole Y.O.res Y.M.DR) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.AR)
    (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv)).toShores.read)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.FEWY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.UcY

set_option hygiene false in
/-- `UcY[ c , U ]` abbreviates `copyWordAt Y c U`. -/
scoped notation "UcY[" c ", " U "]" => copyWordAt Y c U

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.UcY

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.GWd

set_option hygiene false in
/-- `GWd` abbreviates `cellWordAtPair Y.M Y.O d Y.gradeWord`. -/
scoped notation "GWd" => cellWordAtPair Y.M Y.O d Y.gradeWord

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.GWd

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.K0

set_option hygiene false in
/-- `K0` abbreviates `cellLiftSide Y.M Y.O (cellPair₀ Y) x`. -/
scoped notation "K0" => cellLiftSide Y.M Y.O (cellPair₀ Y) x

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.K0

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EDagY_cellCopy

set_option hygiene false in
/-- `EDagY` abbreviates a term built from `ReadWords.dagger`. -/
scoped notation "EDagY" => ReadWords.dagger (ReadWords.extRead (pairAct Y.M Y.xfer Y.O (corner_one Y.O.res)
  (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots C finite)
  (Y.M.pairFam Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
    (cpass_whole Y.O.res Y.M.DR) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.AR)
    (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv)).toShores.read)
  (BimCat.bimMonoidalDagger (F := cornerRefFrobenius (corner_one Y.O.res)))

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EDagY_cellCopy

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Wq

set_option hygiene false in
/-- `Wq` abbreviates `WordIdx X.base.letterDim (X.pairOf j)`. -/
scoped notation "Wq" => WordIdx X.base.letterDim (X.pairOf j)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Wq

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PtLR

set_option hygiene false in
/-- `PtLR` abbreviates a term built from `openedNewCodes`. -/
scoped notation "PtLR" => ((openedNewCodes Dt L).family.code (Sum.inl false)).H ×
  ((openedNewCodes Dt L).family.code (Sum.inl true)).H

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PtLR

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.AXD

set_option hygiene false in
/-- `AXD` abbreviates `Y.O.res.α (cellExch Y d)`. -/
scoped notation "AXD" => Y.O.res.α (cellExch Y d)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.AXD

