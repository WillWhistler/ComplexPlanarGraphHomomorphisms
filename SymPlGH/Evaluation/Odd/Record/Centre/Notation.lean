module

/-!
# Shared notations of `SymPlGH/Evaluation/Odd/Record/Centre`

Notations that several files of `SymPlGH/Evaluation/Odd/Record/Centre` declare with the same text. Each one is
declared with `hygiene false`, so the names in it are resolved where it is used, as for the local notation it
replaces. Each notation, or each set of notations that the files always declare together, is scoped in its own
namespace under `SymPlGH.Evaluation.Odd.Record.Notation`; a file opens with `open scoped` exactly the ones it uses, at
the place where it declared them.
-/

@[expose] public section

namespace SymPlGH.Evaluation.Odd.Record.Notation.CentreNY

set_option hygiene false in
/-- `CentreNY` abbreviates a term built from `cellLastCentreN`. -/
scoped notation "CentreNY" => cellLastCentreN Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm

end SymPlGH.Evaluation.Odd.Record.Notation.CentreNY

namespace SymPlGH.Evaluation.Odd.Record.Notation.CentreY

set_option hygiene false in
/-- `CentreY` abbreviates a term built from `cellCentreLift`. -/
scoped notation "CentreY" => cellCentreLift Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm

end SymPlGH.Evaluation.Odd.Record.Notation.CentreY

namespace SymPlGH.Evaluation.Odd.Record.Notation.CRY

set_option hygiene false in
/-- `CRY` abbreviates a term built from `cellLastRead`. -/
scoped notation "CRY" => cellLastRead Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)

end SymPlGH.Evaluation.Odd.Record.Notation.CRY

namespace SymPlGH.Evaluation.Odd.Record.Notation.KJ_centre

set_option hygiene false in
/-- `KJ a` abbreviates `(openedNewCodes Dt L).family.code ((srtJ (L := L)) a)`. -/
scoped notation "KJ" a:max => (openedNewCodes Dt L).family.code ((srtJ (L := L)) a)

end SymPlGH.Evaluation.Odd.Record.Notation.KJ_centre

namespace SymPlGH.Evaluation.Odd.Record.Notation.ZH

set_option hygiene false in
/-- `ZH a` abbreviates `ResolvedChargedData.centreHostAction Dt L A a`. -/
scoped notation "ZH" a:max => ResolvedChargedData.centreHostAction Dt L A a

end SymPlGH.Evaluation.Odd.Record.Notation.ZH

namespace SymPlGH.Evaluation.Odd.Record.Notation.IJ

set_option hygiene false in
/-- `IJ i` abbreviates `(i : Fin (Fintype.card (Cd.X ((srtJ (L := L)) a))))`. -/
scoped notation "IJ" i:max => (i : Fin (Fintype.card (Cd.X ((srtJ (L := L)) a))))

end SymPlGH.Evaluation.Odd.Record.Notation.IJ

namespace SymPlGH.Evaluation.Odd.Record.Notation.ℓY

set_option hygiene false in
open scoped «CentreY» in
/-- `ℓY` abbreviates `centreTurn Y (CentreY).e`. -/
scoped notation "ℓY" => centreTurn Y (CentreY).e

end SymPlGH.Evaluation.Odd.Record.Notation.ℓY

namespace SymPlGH.Evaluation.Odd.Record.Notation.ZA

set_option hygiene false in
/-- `ZA j` abbreviates `ResolvedChargedData.centreHostAction Dt L A j`. -/
scoped notation "ZA" j:max => ResolvedChargedData.centreHostAction Dt L A j

end SymPlGH.Evaluation.Odd.Record.Notation.ZA

namespace SymPlGH.Evaluation.Odd.Record.Notation.WX

set_option hygiene false in
/-- `WX a` abbreviates `WordIdx X.base.letterDim (X.pairOf a)`. -/
scoped notation "WX" a:max => WordIdx X.base.letterDim (X.pairOf a)

end SymPlGH.Evaluation.Odd.Record.Notation.WX

namespace SymPlGH.Evaluation.Odd.Record.Notation.LObjY

set_option hygiene false in
/-- `LObjY` abbreviates a term built from `cellLObj`. -/
scoped notation "LObjY" => cellLObj Y.M Y.xfer Y.O (SymPlGH.Evaluation.Odd.Fine.corner_one Y.O.res)
  (SymPlGH.Evaluation.Odd.Fine.one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.Notation.LObjY
