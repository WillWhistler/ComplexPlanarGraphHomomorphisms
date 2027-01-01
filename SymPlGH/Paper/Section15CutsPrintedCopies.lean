module

public import SymPlGH.Paper.Section15CutsTestConjLift
public import SymPlGH.Paper.Section15CutsTestsProjRule
public import SymPlGH.Paper.Section15CutsTestTwists
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentPremises
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireCell
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCopyPhys

/-!
# Theorem 15.20 at the printed cuts: the copies of the centre and their copy cuts at the bend datum

At the member frame placement of the bend datum (`bendWireFramePlacement … false`):

* `RNatCell.oRealized_cellCentreCopy`: at the placement of the cell's own codes, with the code of the centre given at
  its left letters, **the copies of the centre and their adjoints are realized** (Lemmas 13.19 and 15.17): they
  commute with the left multiplications and their values at the unit are realized;
* `RNatCell.hostCell_oRealized_c₀`, `hostCell_oRealized_copyCutO`, `hostCell_oRealized_Q`: at the host of a cell in
  the form `HostCellForm`, whose copies have realized values at the unit, the copies, the copy cut of the product by
  each copy and **the copy cuts `Q v k` of the host at every position of the slot orbit are realized** (Lemmas 13.19,
  13.27 and 15.17);
* `RNatCell.hostCell_nat_Q`, `hostCell_nat_proj`: a test strand with the projection rule for the realized maps and
  the slot twists of the realized idempotents passes every copy cut `Q v k` and the range projection of every whole
  type (Lemma 15.17);
* `RNatCell.CellBentData.oRealized_Q`, `nat_Q`, `nat_proj`: the same at the data of the host of a cell;
* `RNatCell.hostCell_nat_unit`, `hostCell_nat_copyAt`: every test of the cuts passes the unit of the host at every
  position (with B2 at the unit of the code), and with that projection rule every copy of the centre at every position
  (Lemma 15.17).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Paper.Section15Steps
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.OrderedCoordinateMatrix

section Bent

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

/-! ### The copies of the centre at the placement of the cell's own codes -/

section CentreCopies

variable (Y : RNatCell S C finite) (Lc : RNatSort → LeftOpenedCode S) (L : CrossLaws (cellCodes Y Lc))
  {Cd : (openedNewCodes (cellCodes Y Lc) L).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes (cellCodes Y Lc) L).charged)
    (openedNewCodes (cellCodes Y Lc) L).letterSort
    (pointReaders R'.toSlotFrame ((openedNewCodes (cellCodes Y Lc) L).points R')
      ((openedNewCodes (cellCodes Y Lc) L).readers R')))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (openedNewCodes (cellCodes Y Lc) L).G
    (openedNewCodes (cellCodes Y Lc) L).mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.LObjY Notation.AlphY

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  {Pi : Detectors.Alpha.aread (AlphY).obj U ⟶ Detectors.Alpha.aread (AlphY).obj U}
  {Pw : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom} {hper : 2 < period} {Hd : CellLetterData Y K Pw}

/-- **The copies of the centre of the cell and their adjoints are realized at the member frame placement of the bend
datum** (Lemmas 13.19 and 15.17), at the placement of the cell's own codes with the code of the centre given at its
left letters: a copy commutes with the left multiplications and its value at the unit is realized, so it is realized;
so is its adjoint. -/
theorem oRealized_cellCentreCopy (hLc : Lc RNatSort.centre = cellLeftOpenedCode Y K Pw hper Hd)
    (hF : CentreCopyField Y (openedNewCodes (cellCodes Y Lc) L) R' K RNatSort.centre
      (cell_centre_code Y Lc L K hLc) X) (root : X.L.K)
    (i : Fin (Fintype.card (Cd.X (Sum.inr RNatSort.centre)))) :
    ((cellPlacement Y (cellCodes Y Lc) L).bendWireFramePlacement R' Y.xfer Y.roots C Y.conj Y.keep X E
        false).ORealized R'.ι (X.bendWireDatum_laws E false) (centreCopy E hK hO hF root i) ∧
      ((cellPlacement Y (cellCodes Y Lc) L).bendWireFramePlacement R' Y.xfer Y.roots C Y.conj Y.keep X E
        false).ORealized R'.ι (X.bendWireDatum_laws E false)
        (RecordDatum.oadj (X.bendWireDatum_laws E false) (centreCopy E hK hO hF root i)) := by
  have h := (cellPlacement Y (cellCodes Y Lc) L).oRealized_of_uRealized_bendWire R' Y.xfer Y.roots C Y.conj Y.keep X
    E false (leftComm_centreCopy Y (openedNewCodes (cellCodes Y Lc) L) R' K RNatSort.centre
      (cell_centre_code Y Lc L K hLc) X E hK hO hF root i)
    (uRealized_cellCentreCopy Y Lc L R' X E hK hO K hLc hF root i).1
  exact ⟨h, h.oadj R'.iso (fun h => local_adjoint C Y.conj Y.keep h)⟩

end CentreCopies

/-! ### The copy cuts of the host of a cell at the bend datum -/

section CopyCuts
variable (Y : RNatCell S C finite) (N : FrobNewCodes S) (Np : N.Placement) {Cd : N.family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders)

set_option hygiene false in
local notation "Nd" => N


set_option hygiene false in
local notation "Rb" => X.bendWireDatum E false

set_option hygiene false in
local notation "lawsb" => X.bendWireDatum_laws E false

set_option hygiene false in
local notation "WFPB" => Np.bendWireFramePlacement R' Y.xfer Y.roots C Y.conj Y.keep X E false

open scoped Notation.LObjY Notation.AlphY

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  {Pi : Detectors.Alpha.aread (AlphY).obj U ⟶ Detectors.Alpha.aread (AlphY).obj U}
  (Pp : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom) (UL : Matrix (Fin q) (Fin q) X.L.K)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (Nd).G (Nd).mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)
  (hN : ∀ b, CellNatural Y (Nd) R' X E (cellPassMap Y Pp b)) (hper : 1 < period)
  (h₁ : FrobCodeFamily.Carrier.Hom ((Nd).V' 1) ((Nd).W' 1) (OddSupportPair.ShoreMatrices.srcU D))
  (h₂ : FrobCodeFamily.Carrier.Hom ((Nd).V' (period - 1)) ((Nd).W' (period - 1))
    ((OddSupportPair.ShoreMatrices.srcU D).map star))
  (hUL : ∀ i j, X.L.complexEmbedding (UL i j) = OddSupportPair.ShoreMatrices.srcU D i j)
  (hNe : CellNatural Y (Nd) R' X E e) (hNm : CellNatural Y (Nd) R' X E mu) (hNu : CellNatural Y (Nd) R' X E u)
  (O : RecordDatum.SlotOrbit (Rb)) {ι : Type} (A : RecordDatum.LabelAction (Rb) ι)
  (c₀ : ι → (Rb).OMap [] (cellHostWord Y (Nd) R' X E U)) (s₀ : ι → (Rb).Reg → X.L.K) (dB : ℕ) (root : X.L.K)
  (hcd : ∀ i, RecordDatum.CopyCutData (lawsb) (cellHostE Y (Nd) R' X E hK hO K) (cellHostMul Y (Nd) R' X E hK hO K)
    (cellHostUnit Y (Nd) R' X E hK hO K) (cellWireCross₀ Y (Nd) R' X E hK hO K Pp UL) dB (c₀ i) (s₀ i))
  (hQs : ∀ i, RecordDatum.ocut (Rb) (s₀ i) (RecordDatum.copyCutO (lawsb) (cellHostMul Y (Nd) R' X E hK hO K) (c₀ i)) =
    RecordDatum.copyCutO (lawsb) (cellHostMul Y (Nd) R' X E hK hO K) (c₀ i))
  (root_spec : X.L.complexEmbedding root = ((Real.sqrt (dB : ℝ) : ℝ) : ℂ))
  (hstabm : ∀ k, O.act k O.base = O.base → RecordDatum.otwist (lawsb) k (cellHostMul Y (Nd) R' X E hK hO K) =
    cellHostMul Y (Nd) R' X E hK hO K)
  (hstabc : ∀ k, O.act k O.base = O.base → ∀ j, RecordDatum.otwist (lawsb) k (c₀ j) = c₀ (A.act k j))
  (hstabs : ∀ k, O.act k O.base = O.base → ∀ j, (Rb).slotAction k *ᵥ s₀ j = s₀ (A.act k j))

set_option hygiene false in
local notation "HC" => cellWireCell Y (Nd) R' X E hK hO K hNe hNm hNu O A (cellWirePass₀ Y (Nd) R' X E hK hO K Pp UL)
  (cellWireCross₀ Y (Nd) R' X E hK hO K Pp UL) c₀ s₀ Unit (X.bendWireDatum E false).unitIncZ dB root
  (X.bendWireDatum E false).unitSlotInc ⊤
  (obimod_cellWirePass₀ Y (Nd) R' X E hK hO K Pp UL hN hper h₁ h₂ hUL)
  (obimod_cellWireCross₀ Y (Nd) R' X E hK hO K Pp UL hN hper h₁ h₂ hUL hNe) hcd hQs
  (RecordDatum.unitIncZ_central (X.bendWireDatum_laws E false))
  (RecordDatum.unitIncZ_star (X.bendWireDatum_laws E false))
  (RecordDatum.unitIncZ_idem (X.bendWireDatum_laws E false))
  (RecordDatum.unitIncZ_letter (X.bendWireDatum_laws E false)) root_spec hstabm hstabc hstabs
  (RecordDatum.slotAction_unitIncZ (X.bendWireDatum_laws E false) ⊤)
  (RecordDatum.unitSlotInc_surj (R := X.bendWireDatum E false) ⊤)

variable (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
  (hδ : (Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).FusedReadersActual Cd R' X E rd)
  (hX : X.SupportRecord pair)
  (hc₀ : ∀ i, (WFPB).URealized R'.ι (lawsb) (c₀ i))

include hcd hc₀ in
/-- **The copies of the centre of the host of a cell are realized** at the member frame placement of the bend datum
(Lemmas 13.19 and 15.17), when their values at the unit are realized: they are bimodule maps, so they commute with the
left multiplications. -/
theorem hostCell_oRealized_c₀ (i : ι) : (WFPB).ORealized R'.ι (lawsb) (c₀ i) :=
  Np.oRealized_of_uRealized_bendWire R' Y.xfer Y.roots C Y.conj Y.keep X E false (hcd i).obimod_c.2.1 (hc₀ i)

include rd hδ hX hcd hc₀ hNm in
/-- **The copy cut of the product of the host of a cell by a copy of the centre is realized** at the member frame
placement of the bend datum (Lemmas 13.19 and 15.17). -/
theorem hostCell_oRealized_copyCutO (i : ι) :
    (WFPB).ORealized R'.ι (lawsb) (RecordDatum.copyCutO (lawsb) (cellHostMul Y (Nd) R' X E hK hO K) (c₀ i)) :=
  LinePlacement.ORealized.copyCutO
    (Np.bendWire_rootPieces R' Y.xfer Y.roots C Y.conj Y.keep X E rd hδ hX false
      (Np.wireCoactionActual Y.xfer Y.roots C Y.conj Y.keep finite false)) R'.iso
    (fun h => local_adjoint C Y.conj Y.keep h) (oRealized_cellHostMul_bend Y (Nd) R' X Np E hK hO K hNm)
    (hostCell_oRealized_c₀ Y N Np R' X E K Pp UL hK hO c₀ s₀ dB hcd hc₀ i)

include rd hδ hX hc₀ in
/-- **The copy cuts of the host of a cell are realized at every position of its slot orbit** at the member frame
placement of the bend datum (Lemmas 13.19, 13.27 and 15.17): the twists of the realized product and the realized
copies by the realized slot action. -/
theorem hostCell_oRealized_Q (v : (HC).V) (k : (HC).ι) : (WFPB).ORealized R'.ι (lawsb) ((HC).Q v k) :=
  LinePlacement.ORealized.cutAt
    (Np.bendWire_rootPieces R' Y.xfer Y.roots C Y.conj Y.keep X E rd hδ hX false
      (Np.wireCoactionActual Y.xfer Y.roots C Y.conj Y.keep finite false)) R'.iso
    (fun h => local_adjoint C Y.conj Y.keep h)
    (Np.bendWire_slotAction_realized R' Y.xfer Y.roots C Y.conj Y.keep X E false) O A
    (oRealized_cellHostMul_bend Y (Nd) R' X Np E hK hO K hNm)
    (hostCell_oRealized_c₀ Y N Np R' X E K Pp UL hK hO c₀ s₀ dB hcd hc₀) v k

section Nat

variable {T : Paper.Section15Steps.LiftTests (Rb) (lawsb)} {Q : Paper.Section15Steps.TestStrand T}
  (hPR : Q.ProjRule (fun {_} J => (WFPB).ORealized R'.ι (lawsb) J ∨ IdemTwist Y (Nd) R' X E hK hO J))

include rd hδ hX hc₀ hPR in
/-- **A test strand with the projection rule for the realized maps and the slot twists of the realized idempotents
passes every copy cut of the host of a cell** (Lemmas 15.16 and 15.17). -/
theorem hostCell_nat_Q (hC : (HC).Laws) (i : T.ι) (v : (HC).V) (k : (HC).ι) : Q.Nat i ((HC).Q v k) :=
  TestStrand.nat_wireCellQ hC i hPR v k (Or.inl (hostCell_oRealized_Q Y N Np R' X E K Pp UL hK hO hN hper h₁ h₂
    hUL hNe hNm hNu O A c₀ s₀ dB root hcd hQs root_spec hstabm hstabc hstabs rd hδ hX hc₀ v k))

include rd hδ hX hc₀ hPR in
/-- **Such a test strand passes the range projection of every whole type of the host of a cell** (Lemma 15.17). -/
theorem hostCell_nat_proj (hC : (HC).Laws) (i : T.ι) (t : (HC).vacua.WT) :
    Q.Nat i ((RecordDatum.WireCell.lifts (HC)).proj t) :=
  TestStrand.nat_wireCellProj i (fun v k => hostCell_nat_Q Y N Np R' X E K Pp UL hK hO hN hper h₁ h₂ hUL hNe hNm
    hNu O A c₀ s₀ dB root hcd hQs root_spec hstabm hstabc hstabs rd hδ hX hc₀ hPR hC i v k) t

end Nat

end CopyCuts

/-! ### At the data of the host of a cell -/

section CellBentDataForms

variable {Y : RNatCell S C finite} {N : FrobNewCodes S} {Np : N.Placement} {Cd : N.family.Coords} {k' : ℕ}
  {R' : Cd.FrameResolution k'}
  {X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R'))}
  {E : X.ExtendedReaders}

open scoped Notation.Eb Notation.Rb_2 Notation.lawsb_2 Notation.CuI

namespace CellBentData

variable (I : CellBentData Y Np R' X E)
  (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
  (hδ : (Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).FusedReadersActual Cd R' X E rd)
  (hX : X.SupportRecord pair)
  (hc₀ : ∀ i, (Np.bendWireFramePlacement R' Y.xfer Y.roots C Y.conj Y.keep X E false).URealized R'.ι (lawsb) (I.c₀ i))

include rd hδ hX hc₀

/-- **The copy cuts of the host of the data of a cell are realized at every position** (`hostCell_oRealized_Q`). -/
theorem oRealized_Q (v : (CuI).V) (k : (CuI).ι) :
    (Np.bendWireFramePlacement R' Y.xfer Y.roots C Y.conj Y.keep X E false).ORealized R'.ι (lawsb) ((CuI).Q v k) :=
  hostCell_oRealized_Q Y N Np R' X E I.K I.Pp I.UL I.hK I.hO I.hN I.hper I.h₁ I.h₂ I.hUL I.hNe I.hNm I.hNu I.O I.A
    I.c₀ I.s₀ I.dB I.root I.hcd I.hQs I.root_spec I.hstabm I.hstabc I.hstabs rd hδ hX hc₀ v k

variable {T : LiftTests (Rb) (lawsb)} {Q : TestStrand T}
  (hPR : Q.ProjRule (fun {_} J => (Np.bendWireFramePlacement R' Y.xfer Y.roots C Y.conj Y.keep X E false).ORealized
    R'.ι (lawsb) J ∨ IdemTwist Y N R' X E I.hK I.hO J))

include hPR

/-- **The test strand passes every copy cut of the host of the data of a cell** (`hostCell_nat_Q`). -/
theorem nat_Q (i : T.ι) (v : (CuI).V) (k : (CuI).ι) : Q.Nat i ((CuI).Q v k) :=
  hostCell_nat_Q Y N Np R' X E I.K I.Pp I.UL I.hK I.hO I.hN I.hper I.h₁ I.h₂ I.hUL I.hNe I.hNm I.hNu I.O I.A
    I.c₀ I.s₀ I.dB I.root I.hcd I.hQs I.root_spec I.hstabm I.hstabc I.hstabs rd hδ hX hc₀ hPR I.laws i v k

/-- **The test strand passes the range projection of every whole type of the host of the data of a cell**
(`hostCell_nat_proj`). -/
theorem nat_proj (i : T.ι) (t : (CuI).vacua.WT) : Q.Nat i ((RecordDatum.WireCell.lifts (CuI)).proj t) :=
  hostCell_nat_proj Y N Np R' X E I.K I.Pp I.UL I.hK I.hO I.hN I.hper I.h₁ I.h₂ I.hUL I.hNe I.hNm I.hNu I.O I.A
    I.c₀ I.s₀ I.dB I.root I.hcd I.hQs I.root_spec I.hstabm I.hstabc I.hstabs rd hδ hX hc₀ hPR I.laws i t

end CellBentData

end CellBentDataForms

/-! ### The tests of the cuts at the host of a cell -/

section CopyCutTests


variable (Y : RNatCell S C finite) {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S) (L : CrossLaws Dt)
  (Np : (openedNewCodes Dt L).Placement) {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
    (openedNewCodes Dt L).letterSort
    (pointReaders R'.toSlotFrame ((openedNewCodes Dt L).points R') ((openedNewCodes Dt L).readers R')))
  (E : X.ExtendedReaders)

set_option hygiene false in
local notation "Nd" => openedNewCodes Dt L

set_option hygiene false in
local notation "Rb" => X.bendWireDatum E false

set_option hygiene false in
local notation "lawsb" => X.bendWireDatum_laws E false

set_option hygiene false in
local notation "WFPB" => Np.bendWireFramePlacement R' Y.xfer Y.roots C Y.conj Y.keep X E false

open scoped Notation.LObjY Notation.AlphY

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  {Pi : Detectors.Alpha.aread (AlphY).obj U ⟶ Detectors.Alpha.aread (AlphY).obj U}
  (Pp : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom) (UL : Matrix (Fin q) (Fin q) X.L.K)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (Nd).G (Nd).mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)
  (hN : ∀ b, CellNatural Y (Nd) R' X E (cellPassMap Y Pp b)) (hper : 1 < period)
  (h₁ : FrobCodeFamily.Carrier.Hom ((Nd).V' 1) ((Nd).W' 1) (OddSupportPair.ShoreMatrices.srcU D))
  (h₂ : FrobCodeFamily.Carrier.Hom ((Nd).V' (period - 1)) ((Nd).W' (period - 1))
    ((OddSupportPair.ShoreMatrices.srcU D).map star))
  (hUL : ∀ i j, X.L.complexEmbedding (UL i j) = OddSupportPair.ShoreMatrices.srcU D i j)
  (hNe : CellNatural Y (Nd) R' X E e) (hNm : CellNatural Y (Nd) R' X E mu) (hNu : CellNatural Y (Nd) R' X E u)
  (O : RecordDatum.SlotOrbit (Rb)) {ι : Type} (A : RecordDatum.LabelAction (Rb) ι)
  (c₀ : ι → (Rb).OMap [] (cellHostWord Y (Nd) R' X E U)) (s₀ : ι → (Rb).Reg → X.L.K) (dB : ℕ) (root : X.L.K)
  (hcd : ∀ i, RecordDatum.CopyCutData (lawsb) (cellHostE Y (Nd) R' X E hK hO K) (cellHostMul Y (Nd) R' X E hK hO K)
    (cellHostUnit Y (Nd) R' X E hK hO K) (cellWireCross₀ Y (Nd) R' X E hK hO K Pp UL) dB (c₀ i) (s₀ i))
  (hQs : ∀ i, RecordDatum.ocut (Rb) (s₀ i) (RecordDatum.copyCutO (lawsb) (cellHostMul Y (Nd) R' X E hK hO K) (c₀ i)) =
    RecordDatum.copyCutO (lawsb) (cellHostMul Y (Nd) R' X E hK hO K) (c₀ i))
  (root_spec : X.L.complexEmbedding root = ((Real.sqrt (dB : ℝ) : ℝ) : ℂ))
  (hstabm : ∀ k, O.act k O.base = O.base → RecordDatum.otwist (lawsb) k (cellHostMul Y (Nd) R' X E hK hO K) =
    cellHostMul Y (Nd) R' X E hK hO K)
  (hstabc : ∀ k, O.act k O.base = O.base → ∀ j, RecordDatum.otwist (lawsb) k (c₀ j) = c₀ (A.act k j))
  (hstabs : ∀ k, O.act k O.base = O.base → ∀ j, (Rb).slotAction k *ᵥ s₀ j = s₀ (A.act k j))

set_option hygiene false in
local notation "HC" => cellWireCell Y (Nd) R' X E hK hO K hNe hNm hNu O A (cellWirePass₀ Y (Nd) R' X E hK hO K Pp UL)
  (cellWireCross₀ Y (Nd) R' X E hK hO K Pp UL) c₀ s₀ Unit (X.bendWireDatum E false).unitIncZ dB root
  (X.bendWireDatum E false).unitSlotInc ⊤
  (obimod_cellWirePass₀ Y (Nd) R' X E hK hO K Pp UL hN hper h₁ h₂ hUL)
  (obimod_cellWireCross₀ Y (Nd) R' X E hK hO K Pp UL hN hper h₁ h₂ hUL hNe) hcd hQs
  (RecordDatum.unitIncZ_central (X.bendWireDatum_laws E false))
  (RecordDatum.unitIncZ_star (X.bendWireDatum_laws E false))
  (RecordDatum.unitIncZ_idem (X.bendWireDatum_laws E false))
  (RecordDatum.unitIncZ_letter (X.bendWireDatum_laws E false)) root_spec hstabm hstabc hstabs
  (RecordDatum.slotAction_unitIncZ (X.bendWireDatum_laws E false) ⊤)
  (RecordDatum.unitSlotInc_surj (R := X.bendWireDatum E false) ⊤)

variable (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
  (hδ : (Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).FusedReadersActual Cd R' X E rd)
  (hX : X.SupportRecord pair)
  (hc₀ : ∀ i, (WFPB).URealized R'.ι (lawsb) (c₀ i))

section Tests

variable (Xr : ∀ t, RealizedCode (onePairRead Y) (Dt t)) (ULt : Matrix (Fin q) (Fin q) X.L.K)
  {Uc : Matrix (Fin q) (Fin q) ℂ} (h₁t : FrobCodeFamily.Carrier.Hom ((Nd).V' 1) ((Nd).W' 1) Uc)
  (h₂t : FrobCodeFamily.Carrier.Hom ((Nd).V' (period - 1)) ((Nd).W' (period - 1)) (Uc.map star))
  (hUt : Ucᴴ * Uc = 1 ∧ Uc * Ucᴴ = 1) (hULt : ∀ i j, X.L.complexEmbedding (ULt i j) = Uc i j)
  (hbr : ∀ t, RealizedBridge Y (Xr t)) (Ot : RecordDatum.SlotOrbit (Rb))

include hNu hper h₁t h₂t hUt hULt hbr in
/-- **Every test of the cuts passes the unit of the host of a cell at every position** (clause (T0), Lemmas 15.16 and
15.17): the unit at a position is a slot twist of a multiple of the realization of the unit of the code, an actual map
whose realization is an opened bimodule map, with B2. -/
theorem hostCell_nat_unit (hCu : ConjLiftForm (Y := Y) (Y.realizeWire u))
    (i : Ot.V × Bool) (v : (HC).V) :
    (Y.testStrand Dt L R' X E Xr hK hO ULt hper h₁t h₂t hUt hULt hbr Ot).Nat i ((HC).unit v) := by
  change (Y.testStrand Dt L R' X E Xr hK hO ULt hper h₁t h₂t hUt hULt hbr Ot).Nat i
    (RecordDatum.otwist (lawsb) (O.shift v)
      (X.ι K.b_field.choose • realNat Y (Nd) R' X E hK hO u (CellWordCode.hu K)))
  rw [RecordDatum.otwist_smul]
  exact TestStrand.nat_smul (Q := Y.testStrand Dt L R' X E Xr hK hO ULt hper h₁t h₂t hUt hULt hbr Ot) i _ (Y.testStrand_nat_otwist_realNat Dt L R' X E Xr hK hO ULt hper h₁t h₂t hUt hULt hbr
    Ot i (CellWordCode.hu K) hCu (obimod_realNat Y (Nd) R' X E hK hO (CellWordCode.hu K) hNu) (O.shift v))

include rd hδ hX hc₀ in
/-- **A test of the cuts with the projection rule for the realized maps and the slot twists of the realized
idempotents passes every copy of the centre at every position of the host of a cell** (Lemma 15.17): it passes the
copy cut and the unit there, and the copy cut takes the unit to the copy. -/
theorem hostCell_nat_copyAt (hC : (HC).Laws) (hCu : ConjLiftForm (Y := Y) (Y.realizeWire u))
    (hPR : (Y.testStrand Dt L R' X E Xr hK hO ULt hper h₁t h₂t hUt hULt hbr Ot).ProjRule
      (fun {_} J => (WFPB).ORealized R'.ι (lawsb) J ∨ IdemTwist Y (Nd) R' X E hK hO J))
    (i : Ot.V × Bool) (v : (HC).V) (k : (HC).ι) :
    (Y.testStrand Dt L R' X E Xr hK hO ULt hper h₁t h₂t hUt hULt hbr Ot).Nat i (O.copyAt (lawsb) A c₀ v k) :=
  TestStrand.nat_copyAt (Q := Y.testStrand Dt L R' X E Xr hK hO ULt hper h₁t h₂t hUt hULt hbr Ot) i O A (cellHost_openedHostLaws_bend Y (Nd) R' X E hK hO K hNe hNm hNu) hcd
    (obimod_cellWireCross₀ Y (Nd) R' X E hK hO K Pp UL hN hper h₁ h₂ hUL hNe) v k
    (hostCell_nat_Q Y (Nd) Np R' X E K Pp UL hK hO hN hper h₁ h₂ hUL hNe hNm hNu O A c₀ s₀ dB root hcd hQs root_spec
      hstabm hstabc hstabs rd hδ hX hc₀ hPR hC i v k)
    (hostCell_nat_unit Y Dt L R' X E K Pp UL hK hO hN hper h₁ h₂ hUL hNe hNm hNu O A c₀ s₀ dB root hcd hQs root_spec
      hstabm hstabc hstabs Xr ULt h₁t h₂t hUt hULt hbr Ot hCu i v)

end Tests

end CopyCutTests

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
