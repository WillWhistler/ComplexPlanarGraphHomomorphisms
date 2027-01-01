module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireProjRuleBend
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinSLMerge
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodePairRelations
public import SymPlGH.Evaluation.Odd.Record.Wire.WireCellIncidence
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The projection rule for the host of the cell at its own codes and the unit incidence (Lemma 15.16)

Lemmas 13.27, 15.16, 15.17 and 17.24.

At the new codes of the cell (`openedNewCodes` of the codes given at their left letters) and the realized host of the
cell on the word of its host detector, with the passages through the letters of the bent datum (`cellWirePass₀`), the
crossing at the base pair (`cellWireCross₀`) and the unit incidence:

* `wireLetter_exists_cellWireLetter`: the wire letters `wire`, `wireDual` are the letters of the wire of the cell;
* `cellWireCellUnit_projRule`: **the vacua of the host satisfy the projection rule on the wire letters for the maps
  realized at the member frame placement of the bend datum** (`cellWireCell_projRule`), the pair relations (`hm`) and
  the isometries of the codes (`hemb`) being those of the cell, the passages through the wire letters the realized cut
  passages (`cellWirePass₀_cellWireLetter`), and the rule of the single-lift cables coming from the rule of their copies
  (`cellPinRule_of_copyRule`).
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
  (sc : RNatSort → CellSortCode Y) (hper : 2 < period)
  (L : CrossLaws (cellCodes Y fun t => (sc t).leftCode hper))
  {Cd : (openedNewCodes (cellCodes Y fun t => (sc t).leftCode hper) L).family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (Np : (openedNewCodes (cellCodes Y fun t => (sc t).leftCode hper) L).Placement)
  {Yp : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ Yp.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ Yp.palette.rightOrder}
  (xfer : FineToLocal D period Yp hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (X : ResolvedChargedData D period R'.toSlotFrame
    (R'.carrierLetters (openedNewCodes (cellCodes Y fun t => (sc t).leftCode hper) L).charged)
    (openedNewCodes (cellCodes Y fun t => (sc t).leftCode hper) L).letterSort
    (pointReaders R'.toSlotFrame ((openedNewCodes (cellCodes Y fun t => (sc t).leftCode hper) L).points R')
      ((openedNewCodes (cellCodes Y fun t => (sc t).leftCode hper) L).readers R')))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (openedNewCodes (cellCodes Y fun t => (sc t).leftCode hper) L).G
    (openedNewCodes (cellCodes Y fun t => (sc t).leftCode hper) L).mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.NY_2 Notation.Eb Notation.Rn_2 Notation.RLaws_2 Notation.Cfc_cwe_etc Notation.YB Notation.RngY
  Notation.ExtCY_2 Notation.WAY Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.EDagY
  Notation.EWY Notation.cw_2 Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2
  Notation.VacY Notation.BraidedY Notation.rw

set_option hygiene false in
local notation "RA" => realNatAt Y (NY) R' X (Eb) hK hO


open scoped Notation.Rb_2 Notation.lawsb_2


section Rule

variable {e : (BraidedY).hostDetector.obj ⟶ (BraidedY).hostDetector.obj}
  {mu : (BraidedY).hostDetector.obj ⊗ (BraidedY).hostDetector.obj ⟶ (BraidedY).hostDetector.obj}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ (BraidedY).hostDetector.obj}

open scoped Notation.WFPB_2 Notation.hWY_5

end Rule

end RNatCell

end SymPlGH.Evaluation.Odd.Record
