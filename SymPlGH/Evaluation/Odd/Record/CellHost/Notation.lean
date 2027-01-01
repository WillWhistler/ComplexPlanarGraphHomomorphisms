module

public import Mathlib.CategoryTheory.Monoidal.Category
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.Meta.UnusedNames
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Tactic.Alias
public import Batteries.Tactic.SeqFocus
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.GRewrite

/-!
# Shared notations of `SymPlGH/Evaluation/Odd/Record/CellHost`

Notations that several files of `SymPlGH/Evaluation/Odd/Record/CellHost` declare with the same text. Each one is
declared with `hygiene false`, so the names in it are resolved where it is used, as for the local notation it
replaces. Each notation, or each set of notations that the files always declare together, is scoped in its own
namespace under `SymPlGH.Evaluation.Odd.Record.Notation`; a file opens with `open scoped` exactly the ones it uses, at
the place where it declared them.
-/

@[expose] public section

namespace SymPlGH.Evaluation.Odd.Record.Notation.crWord

set_option hygiene false in
/-- `crWord` abbreviates a term built from `cell_wordObj_coiso`. -/
scoped notation "crWord" => cell_wordObj_coiso Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.Notation.crWord

namespace SymPlGH.Evaluation.Odd.Record.Notation.VIn

set_option hygiene false in
/-- `VIn` abbreviates a term built from `cellJVacIncl`. -/
scoped notation "VIn" => cellJVacIncl M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
    r₀
  hr₀ hw

end SymPlGH.Evaluation.Odd.Record.Notation.VIn

namespace SymPlGH.Evaluation.Odd.Record.Notation.VCab

set_option hygiene false in
/-- `VCab` abbreviates a term built from `cellJVacCable`. -/
scoped notation "VCab" => cellJVacCable M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
  r₀ hr₀ hw h_vv lxfer

end SymPlGH.Evaluation.Odd.Record.Notation.VCab

namespace SymPlGH.Evaluation.Odd.Record.Notation.PMulC

set_option hygiene false in
/-- `PMulC` abbreviates a term built from `cellProbeMul`. -/
scoped notation "PMulC" => cellProbeMul M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
    r₀
  hr₀ hw

end SymPlGH.Evaluation.Odd.Record.Notation.PMulC

namespace SymPlGH.Evaluation.Odd.Record.Notation.PUnC

set_option hygiene false in
/-- `PUnC` abbreviates a term built from `cellProbeUnit`. -/
scoped notation "PUnC" => cellProbeUnit M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
  r₀ hr₀ hw

end SymPlGH.Evaluation.Odd.Record.Notation.PUnC

namespace SymPlGH.Evaluation.Odd.Record.Notation.incT

set_option hygiene false in
/-- `incT` abbreviates a term built from `cellVacIncC_reads_true`. -/
scoped notation "incT" => cellVacIncC_reads_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
  roots d l₀ hl₀ r₀ hr₀ hw

end SymPlGH.Evaluation.Odd.Record.Notation.incT

namespace SymPlGH.Evaluation.Odd.Record.Notation.incF

set_option hygiene false in
/-- `incF` abbreviates a term built from `cellVacIncC_reads_false`. -/
scoped notation "incF" => cellVacIncC_reads_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
  roots d l₀ hl₀ r₀ hr₀ hw

end SymPlGH.Evaluation.Odd.Record.Notation.incF

namespace SymPlGH.Evaluation.Odd.Record.Notation.VIr

set_option hygiene false in
/-- `VIr` abbreviates a term built from `cellJVacIncl_reads`. -/
scoped notation "VIr" => cellJVacIncl_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
  hl₀ r₀ hr₀ hw

end SymPlGH.Evaluation.Odd.Record.Notation.VIr

namespace SymPlGH.Evaluation.Odd.Record.Notation.CXc

set_option hygiene false in
/-- `CXc b` abbreviates a term built from `FineProbeLabel`. -/
scoped notation "CXc" b:max => (⟨FineProbeLabel pair.rightSupport pair.leftSupport b⟩ : SymPlGH.Evaluation.Frames.Coord)

end SymPlGH.Evaluation.Odd.Record.Notation.CXc

namespace SymPlGH.Evaluation.Odd.Record.Notation.isoT

set_option hygiene false in
/-- `isoT` abbreviates a term built from `cellVacUρ_iso_true`. -/
scoped notation "isoT" => cellVacUρ_iso_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d
  l₀ hl₀ r₀ hr₀ hw

end SymPlGH.Evaluation.Odd.Record.Notation.isoT

namespace SymPlGH.Evaluation.Odd.Record.Notation.isoF

set_option hygiene false in
/-- `isoF` abbreviates a term built from `cellVacUρ_iso_false`. -/
scoped notation "isoF" => cellVacUρ_iso_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d
  l₀ hl₀ r₀ hr₀ hw

end SymPlGH.Evaluation.Odd.Record.Notation.isoF

namespace SymPlGH.Evaluation.Odd.Record.Notation.AXd

set_option hygiene false in
/-- `AXd d` abbreviates `Y.O.res.α (cellExch Y d)`. -/
scoped notation "AXd" d:max => Y.O.res.α (cellExch Y d)

end SymPlGH.Evaluation.Odd.Record.Notation.AXd

namespace SymPlGH.Evaluation.Odd.Record.Notation.ULY

set_option hygiene false in
/-- `ULY[ g ]` abbreviates a term built from `famLetterTwist`. -/
scoped notation "ULY[" g "]" => famLetterTwist Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw (copyUnit_hVV Y)
  (cellPair₀ Y) g

end SymPlGH.Evaluation.Odd.Record.Notation.ULY

namespace SymPlGH.Evaluation.Odd.Record.Notation.crLetter

set_option hygiene false in
/-- `crLetter` abbreviates a term built from `cell_letter_coiso`. -/
scoped notation "crLetter" => cell_letter_coiso Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

end SymPlGH.Evaluation.Odd.Record.Notation.crLetter

namespace SymPlGH.Evaluation.Odd.Record.Notation.PFL

set_option hygiene false in
/-- `PFL[ l ]` abbreviates `cellLetterAtPair Y.M Y.O (cellPair₀ Y) l`. -/
scoped notation "PFL[" l "]" => cellLetterAtPair Y.M Y.O (cellPair₀ Y) l

end SymPlGH.Evaluation.Odd.Record.Notation.PFL

namespace SymPlGH.Evaluation.Odd.Record.Notation.GC

set_option hygiene false in
/-- `GC` abbreviates `Y.gradeSortCode Hz`. -/
scoped notation "GC" => Y.gradeSortCode Hz

end SymPlGH.Evaluation.Odd.Record.Notation.GC

namespace SymPlGH.Evaluation.Odd.Record.Notation.CTY

set_option hygiene false in
/-- `CTY` abbreviates a term built from `cellTransport`. -/
scoped macro "CTY" : term => `(cellTransport Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw)

end SymPlGH.Evaluation.Odd.Record.Notation.CTY

namespace SymPlGH.Evaluation.Odd.Record.Notation.XH

set_option hygiene false in
/-- `XH` abbreviates `hostWireCross Y (hostLetterPassesWhole Y)`. -/
scoped macro "XH" : term => `(hostWireCross Y (hostLetterPassesWhole Y))

end SymPlGH.Evaluation.Odd.Record.Notation.XH

namespace SymPlGH.Evaluation.Odd.Record.Notation.CentreN

set_option hygiene false in
/-- `CentreN` abbreviates a term built from `cellLastCentreN`. -/
scoped notation "CentreN" => cellLastCentreN M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d
    l₀
  hl₀ r₀ hr₀ hw vacLaw symm

end SymPlGH.Evaluation.Odd.Record.Notation.CentreN

namespace SymPlGH.Evaluation.Odd.Record.Notation.Incl

set_option hygiene false in
/-- `Incl` abbreviates a term built from `cellJVacIncl`. -/
scoped notation "Incl" => cellJVacIncl M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
    r₀
  hr₀ hw

end SymPlGH.Evaluation.Odd.Record.Notation.Incl

namespace SymPlGH.Evaluation.Odd.Record.Notation.PW_cellHost

set_option hygiene false in
/-- `PW` abbreviates a term built from `cellProbeWord`. -/
scoped notation "PW" => cellProbeWord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
    r₀
  hr₀ hw

end SymPlGH.Evaluation.Odd.Record.Notation.PW_cellHost

namespace SymPlGH.Evaluation.Odd.Record.Notation.ιU

set_option hygiene false in
/-- `ιU` abbreviates a term built from `cellHostIncl`. -/
scoped notation "ιU" => cellHostIncl M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
  hr₀ hw vacLaw symm

end SymPlGH.Evaluation.Odd.Record.Notation.ιU

namespace SymPlGH.Evaluation.Odd.Record.Notation.EvW

set_option hygiene false in
/-- `EvW` abbreviates a term built from `cellVacW`. -/
scoped notation "EvW" => cellVacW M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
  hr₀ hw

end SymPlGH.Evaluation.Odd.Record.Notation.EvW

namespace SymPlGH.Evaluation.Odd.Record.Notation.MulW

set_option hygiene false in
/-- `MulW` abbreviates a term built from `cellMulW`. -/
scoped notation "MulW" => cellMulW M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
  hr₀ hw hVe hpe hVz

end SymPlGH.Evaluation.Odd.Record.Notation.MulW

namespace SymPlGH.Evaluation.Odd.Record.Notation.T0W

set_option hygiene false in
/-- `T0W` abbreviates a term built from `cellT0W`. -/
scoped notation "T0W" => cellT0W M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
  hr₀ hw hVe hpe hVz

end SymPlGH.Evaluation.Odd.Record.Notation.T0W

namespace SymPlGH.Evaluation.Odd.Record.Notation.CentreL

set_option hygiene false in
/-- `CentreL` abbreviates a term built from `cellCentreLift`. -/
scoped notation "CentreL" => cellCentreLift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
  hl₀ r₀ hr₀ hw vacLaw symm

end SymPlGH.Evaluation.Odd.Record.Notation.CentreL

namespace SymPlGH.Evaluation.Odd.Record.Notation.cwW

set_option hygiene false in
/-- `cwW` abbreviates `cellWord Y N R' X E (wireLetterWord Y b)`. -/
scoped notation "cwW" => cellWord Y N R' X E (wireLetterWord Y b)

end SymPlGH.Evaluation.Odd.Record.Notation.cwW

namespace SymPlGH.Evaluation.Odd.Record.Notation.SX

set_option hygiene false in
open scoped CategoryTheory CategoryTheory.MonoidalCategory in
/-- `SX` abbreviates `(e ⊗ₘ e) ≫ S ≫ (e ⊗ₘ e)`. -/
scoped notation "SX" => (e ⊗ₘ e) ≫ S ≫ (e ⊗ₘ e)

end SymPlGH.Evaluation.Odd.Record.Notation.SX

namespace SymPlGH.Evaluation.Odd.Record.Notation.HW8_CP8

set_option hygiene false in
/-- `CP8` abbreviates a term built from `chargedPair`. -/
scoped notation "CP8" => (chargedPair period 0 ++ (chargedPair period 0 ++ (chargedPair period 0 ++
  chargedPair period 0)))

set_option hygiene false in
/-- `HW8` abbreviates a term built from `RecordDatum.wireDual`. -/
scoped notation "HW8" => ([RecordDatum.wireDual, RecordDatum.wire] ++ ([RecordDatum.wireDual, RecordDatum.wire] ++
  ([RecordDatum.wireDual, RecordDatum.wire] ++ [RecordDatum.wireDual, RecordDatum.wire])) :
    List (Fin (X.bendWireDatum E false).letters))

end SymPlGH.Evaluation.Odd.Record.Notation.HW8_CP8

namespace SymPlGH.Evaluation.Odd.Record.Notation.BraidedNY

set_option hygiene false in
/-- `BraidedNY` abbreviates a term built from `cellLastBraidedN`. -/
scoped notation "BraidedNY" => cellLastBraidedN Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm

end SymPlGH.Evaluation.Odd.Record.Notation.BraidedNY

namespace SymPlGH.Evaluation.Odd.Record.Notation.aK

set_option hygiene false in
/-- `aK` abbreviates `X.ι K.a_field.choose`. -/
scoped notation "aK" => X.ι K.a_field.choose

end SymPlGH.Evaluation.Odd.Record.Notation.aK

namespace SymPlGH.Evaluation.Odd.Record.Notation.srcI

set_option hygiene false in
/-- `srcI` abbreviates `passSrcIdx Y N R' X E U b`. -/
scoped notation "srcI" => passSrcIdx Y N R' X E U b

end SymPlGH.Evaluation.Odd.Record.Notation.srcI

namespace SymPlGH.Evaluation.Odd.Record.Notation.tgtI

set_option hygiene false in
/-- `tgtI` abbreviates `passTgtIdx Y N R' X E U b`. -/
scoped notation "tgtI" => passTgtIdx Y N R' X E U b

end SymPlGH.Evaluation.Odd.Record.Notation.tgtI

namespace SymPlGH.Evaluation.Odd.Record.Notation.Rn

set_option hygiene false in
/-- `Rn` abbreviates `X.adjoinWireDatum E false`. -/
scoped macro "Rn" : term => `(X.adjoinWireDatum E false)

end SymPlGH.Evaluation.Odd.Record.Notation.Rn

namespace SymPlGH.Evaluation.Odd.Record.Notation.RLaws

set_option hygiene false in
/-- `RLaws` abbreviates `X.adjoinWireDatum_laws E false`. -/
scoped macro "RLaws" : term => `(X.adjoinWireDatum_laws E false)

end SymPlGH.Evaluation.Odd.Record.Notation.RLaws
