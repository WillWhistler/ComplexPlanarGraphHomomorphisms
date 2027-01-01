module

/-!
# Shared notations of `SymPlGH/Evaluation/Odd/Record/CellC2`

Notations that several files of `SymPlGH/Evaluation/Odd/Record/CellC2` declare with the same text. Each one is
declared with `hygiene false`, so the names in it are resolved where it is used, as for the local notation it
replaces. Each notation, or each set of notations that the files always declare together, is scoped in its own
namespace under `SymPlGH.Evaluation.Odd.Record.RNatCell.Notation`; a file opens with `open scoped` exactly the ones it
uses, at the place where it declared them.
-/

@[expose] public section

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EActY_cellC2

set_option hygiene false in
/-- `EActY` abbreviates a term built from `cellEAct`. -/
scoped notation "EActY" => cellEAct Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EActY_cellC2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CPT

set_option hygiene false in
/-- `CPT` abbreviates `S.outer.compPass (N.newCodeCarrier t) Y.O.sort Y.O.res.ι`. -/
scoped notation "CPT" => S.outer.compPass (N.newCodeCarrier t) Y.O.sort Y.O.res.ι

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CPT

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EActY_2_cellC2

set_option hygiene false in
/-- `EActY` abbreviates a term built from `cellEAct`. -/
scoped notation "EActY" => cellEAct Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EActY_2_cellC2

namespace SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EActZ

set_option hygiene false in
/-- `EActZ` abbreviates a term built from `cellEAct`. -/
scoped notation "EActZ" => cellEAct Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EActZ
