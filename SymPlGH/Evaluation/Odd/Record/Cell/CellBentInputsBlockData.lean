module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentCellDataOwn
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentBlockPassLaws
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentBlockPhys
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedFusedExterior
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentCentreCopies
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Util.KernelParts
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The block data of the host of the cell at a record frame (Lemmas 15.16, 15.17 and 15.19)

Lemmas 15.16, 15.17 and 15.19.

At a record frame, for the host of the cell given by the facts of the copies of the centre (`CellBentRest`):

* `RNatCell.cellBentInputsBP`: **the block data of every vacuum**: the passages through `W` and `Wᵛ`, the slot twists
  of the realized block passages, and the slot twists of the realized charts of the blocks into the middle pair (the
  field `bp` of `CellBentInputs`);
* `RNatCell.cellBentInputsBP_obimod`, `RNatCell.cellBentInputsBP_passes`: they are bimodule maps passed by every
  vacuum (the fields `hbp`, `hbpw`), when the passages of the strands through the letters of the wire are natural for
  the passages of the extra words and the charts are natural;
* `RNatCell.ophys_bentChart`, `RNatCell.ophys_bentDualCap`: the charts of the blocks and the cap of the dual of the
  block letter are realized physically with their adjoints at the physical frame of the bend datum.
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.OrderedCoordinateMatrix

without_info_trees
open scoped RNatCell.Notation.Eb

without_info_trees
open scoped RNatCell.Notation.Rb_2

without_info_trees
open scoped RNatCell.Notation.lawsb_2

without_info_trees
open scoped RNatCell.Notation.Cfc

without_info_trees
open scoped RNatCell.Notation.srcD

without_info_trees
open scoped RNatCell.Notation.HostY

without_info_trees
open scoped RNatCell.Notation.LObjY

without_info_trees
open scoped RNatCell.Notation.AlphY

without_info_trees
open scoped RNatCell.Notation.CTY

without_info_trees
open scoped RNatCell.Notation.KW

without_info_trees
open scoped RNatCell.Notation.PW

without_info_trees
open scoped RNatCell.Notation.hWW

without_info_trees
open scoped RNatCell.Notation.eH

without_info_trees
open scoped RNatCell.Notation.mH

without_info_trees
open scoped RNatCell.Notation.uH

without_info_trees
open scoped RNatCell.Notation.Rn_2

without_info_trees
open scoped RNatCell.Notation.TPk

without_info_trees
open scoped RNatCell.Notation.W0

without_info_trees
open scoped RNatCell.Notation.UL₀

without_info_trees
open scoped RNatCell.Notation.p₀

without_info_trees
open scoped RNatCell.Notation.X₀

without_info_trees
open scoped RNatCell.Notation.c₀b

without_info_trees
open scoped RNatCell.Notation.rH

without_info_trees
open scoped RNatCell.Notation.s₀b

without_info_trees
open scoped RNatCell.Notation.Ob

without_info_trees
open scoped RNatCell.Notation.Ab

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "CuI" => (kappr% (cellWireCell Y N R' X (Eb) hK hO (KW) hNe hNm hNu) (Ob) (Ab) (p₀) (X₀) (c₀b) (s₀b) Unit
  (Rb).unitIncZ (hostDB Y) (cellBlockRoot Y X) (Rb).unitSlotInc ⊤
  (obimod_cellWirePass₀ Y N R' X (Eb) hK hO (KW) (PW) (UL₀) hN hper (cellSrcU_hom Y Np hper)
    (cellSrcU_dual_hom Y Np hper) (cellSrcUL_emb Y X))
  (obimod_cellWireCross₀ Y N R' X (Eb) hK hO (KW) (PW) (UL₀) hN hper (cellSrcU_hom Y Np hper)
    (cellSrcU_dual_hom Y Np hper) (cellSrcUL_emb Y X) hNe) rest.hcd rest.hQs
  (RecordDatum.unitIncZ_central (lawsb)) (RecordDatum.unitIncZ_star (lawsb)) (RecordDatum.unitIncZ_idem (lawsb))
  (RecordDatum.unitIncZ_letter (lawsb)) (cellBlockRoot_spec Y X) (bent_hstabm Y N R' (KW) X (Eb) hK hO)
  (bent_hstabc Y N R' (zWordCode Y) zs hZ X (Eb) hK hO hF (cellBlockRoot Y X))
  (bent_hstabs_host Y Np R' X E hK hO (zWordCode Y) zs hZ hF)
  (RecordDatum.slotAction_unitIncZ (lawsb) ⊤) (RecordDatum.unitSlotInc_surj (R := Rb) ⊤))

section Bent

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell


without_info_trees
variable (Y : RNatCell S C finite) {N : FrobNewCodes S} (Np : N.Placement) {Cd : N.family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders) (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
  (hδ : (Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).FusedReadersActual Cd R' X E rd)
  (hK : MatOverL X.L (Cfc).K) (hO : MatOverL X.L Y.O.res.ι)
  (hN : ∀ b, CellNatural Y N R' X (Eb) (cellPassMap Y (PW) b)) (hper : 1 < period)
  (hNe : CellNatural Y N R' X (Eb) (CellWordCode.eOf (KW))) (hNm : CellNatural Y N R' X (Eb) (CellWordCode.muOf (KW)))
  (hNu : CellNatural Y N R' X (Eb) (CellWordCode.uOf (KW))) (zs : N.τ) (hZ : N.G.code zs = (zWordCode Y).codeR)
  (hF : CentreCopyField Y N R' (zWordCode Y) zs hZ X) (rest : CellBentRest Y Np R' X E hK hO zs hZ hF)

/-- **The block data of the host of the cell at a record frame** (the field `bp` of `CellBentInputs`): at each
position the slot twists of the realized passages of the blocks through `W` and `Wᵛ` and of their realized charts into
the middle pair. -/
def cellBentInputsBP :
    (CuI).vacua.BlockLetterActs (RecordDatum.wireDual (R := X.fusedDatum (Eb)) : Fin (Rb).letters) :=
  (kappr% (cellBentLetterActs Y N R' X (Eb) hK hO (UL₀)) hN hper (cellSrcU_hom Y Np hper) (cellSrcU_dual_hom Y Np hper)
    (cellSrcUL_emb Y X) hNe hNm hNu (Ob) (Ab) (c₀b) (s₀b) Unit (Rb).unitIncZ (hostDB Y) (cellBlockRoot Y X)
    (Rb).unitSlotInc ⊤ rest.hcd rest.hQs (RecordDatum.unitIncZ_central (lawsb)) (RecordDatum.unitIncZ_star (lawsb))
    (RecordDatum.unitIncZ_idem (lawsb)) (RecordDatum.unitIncZ_letter (lawsb)) (cellBlockRoot_spec Y X)
    (bent_hstabm Y N R' (KW) X (Eb) hK hO) (bent_hstabc Y N R' (zWordCode Y) zs hZ X (Eb) hK hO hF (cellBlockRoot Y X))
    (bent_hstabs_host Y Np R' X E hK hO (zWordCode Y) zs hZ hF) (RecordDatum.slotAction_unitIncZ (lawsb) ⊤)
    (RecordDatum.unitSlotInc_surj (R := Rb) ⊤))

/-- **The block data at a record frame are bimodule maps** (the field `hbp`), when the passages of the strands
through the letters of the wire are natural for the passages of the extra words (`cellNatural_strandPass`). -/
theorem cellBentInputsBP_obimod (hNB : ∀ b x, CellNatural Y N R' X (Eb) (blockPassMap Y b x))
    (hNC : ∀ b, CellNatural Y N R' X (Eb) (cellChart Y b)) :
    (cellBentInputsBP Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest).Obimod :=
  ⟨fun p b => kcast% (kappr% (obimod_bentPassD Y N R' X (Eb) hK hO (Ob)) p b (hNB b true)),
    fun p b => kcast% (kappr% (obimod_bentPassDv Y N R' X (Eb) hK hO (Ob)) p b (hNB b false)),
    fun p b => kcast% (kappr% (obimod_bentChart Y N R' X (Eb) hK hO (Ob)) p b (hNC b))⟩

/-- **Every vacuum passes the block data at a record frame** (the field `hbpw`, Lemma 15.16), when the charts of
the blocks are natural and their slot twists are natural for the base cable. -/
theorem cellBentInputsBP_passes (hNB : ∀ b x, CellNatural Y N R' X (Eb) (blockPassMap Y b x))
    (hNC : ∀ b, CellNatural Y N R' X (Eb) (cellChart Y b))
    (hnat : ∀ (b : Bool) (k : (Rn).Perms), RecordDatum.CabNat (laws := X.adjoinWireDatum_laws (Eb) false)
      (h := (⟨hWW⟩ : RecordDatum.WordCat (X.adjoinWireDatum_laws (Eb) false)))
      (RecordDatum.wordRd (X.adjoinWireDatum_laws (Eb) false) (eH))
      (fun c => RecordDatum.wordRd (X.adjoinWireDatum_laws (Eb) false) ((p₀) c))
      (RecordDatum.wordRd (X.adjoinWireDatum_laws (Eb) false)
        (RecordDatum.otwist (X.adjoinWireDatum_laws (Eb) false) k (cellChartRec Y N R' X (Eb) hK hO b))))
    (w : (Ob).V) : (cellBentInputsBP Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest).Passes w :=
  ⟨fun p b => kcast% (kappr% (vpasses_bentPassD Y N R' X (Eb) hK hO (UL₀)) hN hper (cellSrcU_hom Y Np hper)
    (cellSrcU_dual_hom Y Np hper)
    (cellSrcUL_emb Y X) hNe hNm hNu (Ob) (Ab) (c₀b) (s₀b) Unit (Rb).unitIncZ (hostDB Y) (cellBlockRoot Y X)
    (Rb).unitSlotInc ⊤ rest.hcd rest.hQs (RecordDatum.unitIncZ_central (lawsb)) (RecordDatum.unitIncZ_star (lawsb))
    (RecordDatum.unitIncZ_idem (lawsb)) (RecordDatum.unitIncZ_letter (lawsb)) (cellBlockRoot_spec Y X)
    (bent_hstabm Y N R' (KW) X (Eb) hK hO) (bent_hstabc Y N R' (zWordCode Y) zs hZ X (Eb) hK hO hF (cellBlockRoot Y X))
    (bent_hstabs_host Y Np R' X E hK hO (zWordCode Y) zs hZ hF) (RecordDatum.slotAction_unitIncZ (lawsb) ⊤)
    (RecordDatum.unitSlotInc_surj (R := Rb) ⊤) b (hNB b true) w p),
    fun p b => kcast% (kappr% (vpasses_bentPassDv Y N R' X (Eb) hK hO (UL₀)) hN hper
    (cellSrcU_hom Y Np hper) (cellSrcU_dual_hom Y Np hper)
    (cellSrcUL_emb Y X) hNe hNm hNu (Ob) (Ab) (c₀b) (s₀b) Unit (Rb).unitIncZ (hostDB Y) (cellBlockRoot Y X)
    (Rb).unitSlotInc ⊤ rest.hcd rest.hQs (RecordDatum.unitIncZ_central (lawsb)) (RecordDatum.unitIncZ_star (lawsb))
    (RecordDatum.unitIncZ_idem (lawsb)) (RecordDatum.unitIncZ_letter (lawsb)) (cellBlockRoot_spec Y X)
    (bent_hstabm Y N R' (KW) X (Eb) hK hO) (bent_hstabc Y N R' (zWordCode Y) zs hZ X (Eb) hK hO hF (cellBlockRoot Y X))
    (bent_hstabs_host Y Np R' X E hK hO (zWordCode Y) zs hZ hF) (RecordDatum.slotAction_unitIncZ (lawsb) ⊤)
    (RecordDatum.unitSlotInc_surj (R := Rb) ⊤) b (hNB b false) w p),
    fun p b => kcast% (kappr% (vpasses_bentChart Y N R' X (Eb) hK hO (UL₀)) hN hper
    (cellSrcU_hom Y Np hper) (cellSrcU_dual_hom Y Np hper)
    (cellSrcUL_emb Y X) hNe hNm hNu (Ob) (Ab) (c₀b) (s₀b) Unit (Rb).unitIncZ (hostDB Y) (cellBlockRoot Y X)
    (Rb).unitSlotInc ⊤ rest.hcd rest.hQs (RecordDatum.unitIncZ_central (lawsb)) (RecordDatum.unitIncZ_star (lawsb))
    (RecordDatum.unitIncZ_idem (lawsb)) (RecordDatum.unitIncZ_letter (lawsb)) (cellBlockRoot_spec Y X)
    (bent_hstabm Y N R' (KW) X (Eb) hK hO) (bent_hstabc Y N R' (zWordCode Y) zs hZ X (Eb) hK hO hF (cellBlockRoot Y X))
    (bent_hstabs_host Y Np R' X E hK hO (zWordCode Y) zs hZ hF) (RecordDatum.slotAction_unitIncZ (lawsb) ⊤)
    (RecordDatum.unitSlotInc_surj (R := Rb) ⊤) b (hNC b) (hnat b) w p)⟩

include rd hδ in
/-- **The charts of the blocks are realized physically with their adjoints** at the physical frame of the bend
datum, at every position. -/
theorem ophys_bentChart (p : (Ob).V) (b : Bool)
    (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).rangeFrameAct Cd R') X.h)
    (hX : X.SupportRecord pair) (hNC : CellNatural Y N R' X (Eb) (cellChart Y b)) :
    OPhys (lawsb) (Np.bendWirePhysFrame R' Y.xfer Y.roots C Y.conj Y.keep X E false)
      (blockChartBent Y N R' X (Eb) hK hO (Ob) p b) := by
  have hwire := Np.wireCoactionActual Y.xfer Y.roots C Y.conj Y.keep finite false
  have hf := obimod_toBend N R' X (Eb) (obimod_realNat Y N R' X (Eb) hK hO (cellChart_actual Y b) hNC)
  have h := uRealized_realNat_adj_bend Y N R' X Np E hK hO (cellChart_actual Y b)
  exact Np.ophys_otwist_bendWire R' Y.xfer Y.roots C Y.conj Y.keep finite X E rd hδ hav hX false hwire hf h.1 h.2
    ((Ob).shift p)

include rd hδ in
/-- **The cap of the dual of the block letter is realized physically with its adjoint** at the physical frame of the
bend datum. -/
theorem ophys_bentDualCap
    (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).rangeFrameAct Cd R') X.h)
    (hX : X.SupportRecord pair) :
    OPhys (lawsb) (Np.bendWirePhysFrame R' Y.xfer Y.roots C Y.conj Y.keep X E false)
      (RecordDatum.ocap (lawsb) ((Rb).dual (RecordDatum.wireDual (R := X.fusedDatum (Eb)) : Fin (Rb).letters))) := by
  have hwire := Np.wireCoactionActual Y.xfer Y.roots C Y.conj Y.keep finite false
  have k2 := Np.bendWire_realized_ocap R' Y.xfer Y.roots C Y.conj Y.keep X E rd hδ hX false hwire
    ((Rb).dual (X.cellWireLetter R' E true))
  exact Np.ophys_of_oRealized_bendWire R' Y.xfer Y.roots C Y.conj Y.keep finite X E rd hδ hav hX false hwire
    (RecordDatum.obimod_ocap (lawsb) _) k2


end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
