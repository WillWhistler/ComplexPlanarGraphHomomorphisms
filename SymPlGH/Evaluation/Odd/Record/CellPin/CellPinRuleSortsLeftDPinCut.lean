module

public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinRuleSortsLeftD
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinCarrier
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinCopyParts
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinCopyScalar
public import SymPlGH.Evaluation.Odd.Record.Wire.WirePinCutChain
public import SymPlGH.Evaluation.Odd.Structure.OuterMergeCopy
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinCopyJ
public import SymPlGH.Evaluation.Odd.Record.SortedTailRtensor
public import SymPlGH.Evaluation.Odd.Record.SortedCopyPinHId
public import SymPlGH.Evaluation.Odd.Record.SortedMergedProj
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinStateLeft
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinCopyDmHom
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation
public import SymPlGH.Evaluation.Odd.Record.CellPin.Notation

/-!
# The rule of the partial merge at the codes with the pin-summed comparison sub-codes, at the cut caps of the pins
(Lemma 15.17)

Lemma 15.17.

* `cellPinCopy_sortedRule_sortsLeftD_pinCut`: **the rule of `cellPinCopy_sortedRule_sortsLeftD` at the word `U` of the
  pins of the D points beside the copy word** (`cellPinU`), with `Q` the carrier of the labels of the D points, the pin
  `dPinPow`, `e`, `hc`, `hbank` from the regrouping of `U`, `hDs`, `hDD` from the presentation `hD0` of the merged
  projections, and `hId` from the pinned merges `hN` (`sortedCopy_eq_pinCompress`), which the old cable through
  `U` carries (the cut caps after `T(1_X)`, and the interchange law).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 1024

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
  (hper : 2 < period) (sc : RNatSort → CellSortCode Y) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Y (sc (.comp j)).K (sc (.comp j)).Pw (kc j))
  (L : CrossLaws (cellCodes Y (Y.sortsLeftD hper sc kc Dd)))
  {Cd : (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame ((openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).letterSort c)}
  {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame
    (R'.carrierLetters (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).charged)
    (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).letterSort (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

open scoped Notation.NYD Notation.eID_embD_etc Notation.DL Notation.AlphY Notation.Eb Notation.Rn_2 Notation.RLaws_2
  Notation.Rb_2 Notation.lawsb_2 Notation.YB Notation.PcY Notation.LObjY Notation.CBaseY Notation.TAY Notation.Xc
  Notation.Wv Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY Notation.FAlphY
  Notation.FObjY Notation.FFixY Notation.FHutY Notation.FLawY Notation.FFamY Notation.FEWY Notation.FBWY Notation.FJCY
  Notation.FWAY Notation.FBaseY Notation.FCTY Notation.FYw Notation.FXl Notation.passcY_2 Notation.BBY
  Notation.jFY_FDagY_etc

set_option hygiene false in
local notation "KJ" => adjoinedSort S.outer Y.O (Fintype.card (Σ t, Cd.X (Sum.inr t)))

open scoped Notation.KB Notation.XL_AD_etc Notation.ExtCY_2 Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2
  Notation.HutY_2 Notation.StrandY_2 Notation.GW Notation.FId Notation.SwD_pD_etc Notation.V0 Notation.PrX_NN_etc

end RNatCell

end SymPlGH.Evaluation.Odd.Record
