module

public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinSortedRule
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinLiftLaws
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinLiftRight
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# The rule of the partial merge of the copies at the bundle pairs at the codes with the pin-summed comparison
sub-codes (Lemma 15.17)

Lemma 15.17.

* `cellPinCopy_sortedRule_sortsLeftD`: at the codes with the pin-summed comparison sub-codes, for coordinates ranking
  the comparison codes positively and a full-power representative `G` at the record word of a word `V` of the wire,
  **the partial merge over the points of rank `> 0` of the copies of the single-lift cable at the bundle pairs `cB` is
  natural for the summand at `cB` of the lift**, given the identification of the partial merge with the old cable
  through a word `U` compressed by `Vw = (pin ⊗ 1) D` (`hId`), the support of the lift on `D`, the membership and the
  fixed range of the summand: `cellPinCopy_sortedRule_proj` with the laws of the lift from the full-power
  representative (`sortsLeftD_lift_tailConst`, `sortsLeftD_lift_sorted_iota`, `sortsLeftD_lift_sorted_idem`) and its
  right actions through the compressed passage (`sortsLeftD_lift_sorted_rightCompress`).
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

open scoped Notation.KB Notation.XL_AD_etc

end RNatCell

end SymPlGH.Evaluation.Odd.Record
