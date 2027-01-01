module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireLaws
public import SymPlGH.Evaluation.Odd.Record.Wire.WireCellIncidence
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeB2
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCabRealized
public import SymPlGH.Evaluation.Odd.Record.Bent.BentWirePlacement
public import SymPlGH.Evaluation.Odd.Record.PhysMemberUnit

/-!
# The host of the cell as a wire cell of the bent datum (Lemmas 15.16 and 15.17)

Lemmas 15.16 and 15.17.

A wire cell of the bent datum with the wire of the shore `false` has the form of the host of the cell
(`HostCellForm`) when it is the host of the cell (`cellWireCell`) of a code of the cell on a word with passages through
the letters, through the passages of the realized host through the letters (`cellWirePass₀`) and its crossing
(`cellWireCross₀`) at the source read in the record field with its unitary complex image, at the slot orbit of the base
pair with labelled copies of the centre, their supports, the block dimension and its square root, with the unit
incidence; with B2 at the unit of the code and the copies of the centre realized at the unit at the bend frame.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) (Np : N.Placement) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders)

open scoped _root_.SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LObjY
  _root_.SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.AlphY

/-- **The form of the host of the cell** (Lemmas 15.16 and 15.17): the wire cell `Cw` of the bent datum is the host of
the cell (`cellWireCell`) of a code `K` of the cell on a word with passages `Pp` through the letters, through the
passages of the realized host through the letters at a source `UL` read in the record field whose complex image is the
unitary source of the shores, at a slot orbit `O` of the base pair with labelled copies `c₀` of the centre, their
supports `s₀`, the block dimension `dB` and its square root, with the unit incidence; the realization of the unit
of the code carries its slot conjugates (B2 at the unit), and the copies of the centre and their adjoints are realized at
the unit at the bend frame of the placement `Np`. -/
def HostCellForm (Cw : RecordDatum.WireCell (X.bendWireDatum_laws E false)) : Prop :=
  ∃ (U : Detectors.Alpha.AWords (LObjY)) (e : U ⟶ U) (mu : U ⊗ U ⟶ U)
    (u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U) (K : CellWordCode Y U e mu u)
    (Pi : Detectors.Alpha.aread (AlphY).obj U ⟶ Detectors.Alpha.aread (AlphY).obj U)
    (Pp : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom) (UL : Matrix (Fin q) (Fin q) X.L.K)
    (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)
    (hN : ∀ b, CellNatural Y N R' X E (cellPassMap Y Pp b)) (hper : 1 < period)
    (h₁ : FrobCodeFamily.Carrier.Hom (N.V' 1) (N.W' 1) (OddSupportPair.ShoreMatrices.srcU D))
    (h₂ : FrobCodeFamily.Carrier.Hom (N.V' (period - 1)) (N.W' (period - 1))
      ((OddSupportPair.ShoreMatrices.srcU D).map star))
    (_hU : (OddSupportPair.ShoreMatrices.srcU D)ᴴ * OddSupportPair.ShoreMatrices.srcU D = 1 ∧
      OddSupportPair.ShoreMatrices.srcU D * (OddSupportPair.ShoreMatrices.srcU D)ᴴ = 1)
    (hUL : ∀ i j, X.L.complexEmbedding (UL i j) = OddSupportPair.ShoreMatrices.srcU D i j)
    (hNe : CellNatural Y N R' X E e) (hNm : CellNatural Y N R' X E mu) (hNu : CellNatural Y N R' X E u)
    (O : RecordDatum.SlotOrbit (X.bendWireDatum E false)) (ι : Type) (_hι : Fintype ι)
    (A : RecordDatum.LabelAction (X.bendWireDatum E false) ι)
    (c₀ : ι → (X.bendWireDatum E false).OMap [] (cellHostWord Y N R' X E U))
    (s₀ : ι → (X.bendWireDatum E false).Reg → X.L.K) (dB : ℕ) (root : X.L.K)
    (hcd : ∀ i, RecordDatum.CopyCutData (X.bendWireDatum_laws E false) (cellHostE Y N R' X E hK hO K)
      (cellHostMul Y N R' X E hK hO K) (cellHostUnit Y N R' X E hK hO K) (cellWireCross₀ Y N R' X E hK hO K Pp UL) dB
      (c₀ i) (s₀ i))
    (hQs : ∀ i, RecordDatum.ocut (X.bendWireDatum E false) (s₀ i)
        (RecordDatum.copyCutO (X.bendWireDatum_laws E false) (cellHostMul Y N R' X E hK hO K) (c₀ i)) =
      RecordDatum.copyCutO (X.bendWireDatum_laws E false) (cellHostMul Y N R' X E hK hO K) (c₀ i))
    (root_spec : X.L.complexEmbedding root = ((Real.sqrt (dB : ℝ) : ℝ) : ℂ))
    (hstabm : ∀ k, O.act k O.base = O.base → RecordDatum.otwist (X.bendWireDatum_laws E false) k
      (cellHostMul Y N R' X E hK hO K) = cellHostMul Y N R' X E hK hO K)
    (hstabc : ∀ k, O.act k O.base = O.base → ∀ j,
      RecordDatum.otwist (X.bendWireDatum_laws E false) k (c₀ j) = c₀ (A.act k j))
    (hstabs : ∀ k, O.act k O.base = O.base → ∀ j, (X.bendWireDatum E false).slotAction k *ᵥ s₀ j = s₀ (A.act k j)),
    Cw = cellWireCell Y N R' X E hK hO K hNe hNm hNu O A (cellWirePass₀ Y N R' X E hK hO K Pp UL)
      (cellWireCross₀ Y N R' X E hK hO K Pp UL) c₀ s₀ Unit (X.bendWireDatum E false).unitIncZ dB root
      (X.bendWireDatum E false).unitSlotInc ⊤
      (obimod_cellWirePass₀ Y N R' X E hK hO K Pp UL hN hper h₁ h₂ hUL)
      (obimod_cellWireCross₀ Y N R' X E hK hO K Pp UL hN hper h₁ h₂ hUL hNe) hcd hQs
      (RecordDatum.unitIncZ_central (X.bendWireDatum_laws E false))
      (RecordDatum.unitIncZ_star (X.bendWireDatum_laws E false))
      (RecordDatum.unitIncZ_idem (X.bendWireDatum_laws E false))
      (RecordDatum.unitIncZ_letter (X.bendWireDatum_laws E false)) root_spec hstabm hstabc hstabs
      (RecordDatum.slotAction_unitIncZ (X.bendWireDatum_laws E false) ⊤)
      (RecordDatum.unitSlotInc_surj (R := X.bendWireDatum E false) ⊤) ∧
    ConjLiftForm (Y := Y) (Y.realizeWire u) ∧
    ∀ i, (Np.bendWireFramePlacement R' Y.xfer Y.roots C Y.conj Y.keep X E false).URealized R'.ι
        (X.bendWireDatum_laws E false) (c₀ i) ∧
      (Np.bendWireFramePlacement R' Y.xfer Y.roots C Y.conj Y.keep X E false).URealized R'.ι
        (X.bendWireDatum_laws E false) (RecordDatum.oadj (X.bendWireDatum_laws E false) (c₀ i))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
