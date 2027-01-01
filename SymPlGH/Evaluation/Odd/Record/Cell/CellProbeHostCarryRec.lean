module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellProbeHostCarry
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyProbe
public import SymPlGH.Evaluation.Odd.Record.WordCategory
public import SymPlGH.Evaluation.Odd.Structure.StatePassCable
public import SymPlGH.Evaluation.Odd.Structure.StatePassCarry
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The copies of the centre carried to the probes pass the word of the two probes in the opened words (Lemma 15.17)

Lemma 15.17 (the copies of the centre carried to the host by the inclusion of the vacuum
letters), Lemma 15.16 (the copies pass the letters of the wire), Lemma 13.19.

At the cell, for the code `Z` of the centre with the passages of the host, the host code on the word of the two probes
with the passages of the probes (`probeLetterPasses`), and `g = e_Z ι` the centre projection followed by the inclusion
of the vacuum letters:

* `centreIncl_cellPassMap`: `(g ⊗ 1) p_probe = p_host (1 ⊗ g)` for the cut passages, as maps of words;
* `centreIncl_wirePass`: the same law for the realized passages in the opened words;
* `centreIncl_statePasses`, `centreIncl_statePasses_word`: **a state of the host word passing the realized passages of
  the host passes, carried by the realization of `g`, the realized passages of the word of the two probes through each
  letter of the wire and their cable through the word of the two probes**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws Notation.Cfc Notation.YB Notation.RngY Notation.ExtCY_2 Notation.WAY
  Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.EDagY Notation.EWY Notation.cw
  Notation.ιP Notation.CHPY

set_option hygiene false in
local notation "gZ" => ((zWordCode Y).eOf ≫ (ιP))

open scoped Notation.HostCY

set_option hygiene false in
local notation "PPm" b:max => cellPassMap Y (U := Y.probeWordY) (e := Y.probeHost.e)
  (mu := InducedCategory.homMk (HostCY).mul) (u := InducedCategory.homMk (HostCY).unit) (Y.probeLetterPasses) b

set_option hygiene false in
local notation "HNY" => (cellLastHostN Y.M Y.xfer Y.O (corner_one Y.O.res)
      (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm).obj

open scoped Notation.wR

/-- The centre projection followed by the inclusion of the vacuum letters is actual. -/
theorem centreIncl_actual : (gZ).hom ∈ (EActY).actual :=
  (EActY).comp_mem (CellWordCode.he (zWordCode Y)) (cellHostIncl_actual_Y Y)

open scoped Notation.cwW

set_option hygiene false in
local notation "HPZ" => cellHostWirePass Y N R' X E hK hO (zWordCode Y) (centreLetterPasses Y) b

set_option hygiene false in
local notation "HPP" => cellHostWirePass Y N R' X E hK hO (probeHostCode Y) (Y.probeLetterPasses) b

set_option hygiene false in
local notation "RNg" => realNat Y N R' X E hK hO (gZ) (centreIncl_actual Y)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
