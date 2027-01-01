module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostOpenedLaws
public import SymPlGH.Evaluation.Odd.Record.Wire.WireCellOrbit
public import SymPlGH.Evaluation.Odd.Record.FrameCoupons
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRealizeStab
public import SymPlGH.Evaluation.Odd.Record.CouponsTransfer
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The host of the cell as record vacua at the bent datum with the wire (Lemmas 15.16 and 15.17)

Lemmas 15.16 and 15.17.

The bent datum with the wire (`bendWireDatum`) differs from the datum with the wire only in its coupons, so the opened
maps, their composites, tensor products, adjoints, twists, cuts and the bimodule property agree on the two data
(`obimod_bendDatum`). The realized host of a code at the base pair, its passages through the letters, the copies of the
centre with their supports and the incidences give the host of the cell at the positions of the slot orbit of the base
pair at the bent datum (`cellWireCell`, through `WireCell.ofOrbit`). At every position the projection, the product and
the unit are the slot twists of the realized host, so they satisfy the laws of a host of opened maps
(`cellWireCell_openedHostLaws`), whose readings are the algebra laws of `SuppVacLaws` (`wordRd_mul_assoc_of_omap`
and its companions).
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
  Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.EDagY Notation.EWY Notation.Rb_3
  Notation.lawsb_3

/-- **A bimodule map of the datum with the wire is a bimodule map of the bent datum**: the two data differ only in
their coupons. -/
theorem obimod_bendDatum {u v : List (Fin (Rn).letters)} {f : (Rn).OMap u v} (hf : (Rn).OBimod (RLaws) f) :
    (Rb).OBimod (lawsb) f :=
  X.bend_obimod E false hf

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  (hNe : CellNatural Y N R' X E e) (hNm : CellNatural Y N R' X E mu) (hNu : CellNatural Y N R' X E u)
  (O : RecordDatum.SlotOrbit (Rb)) {ι : Type} (A : RecordDatum.LabelAction (Rb) ι)
  (pass₀ : ∀ c : Fin (Rn).letters, (Rb).OMap (cellHostWord Y N R' X E U ++ [c]) ([c] ++ cellHostWord Y N R' X E U))
  (X₀ : (Rb).OMap (cellHostWord Y N R' X E U ++ cellHostWord Y N R' X E U)
    (cellHostWord Y N R' X E U ++ cellHostWord Y N R' X E U))
  (c₀ : ι → (Rb).OMap [] (cellHostWord Y N R' X E U)) (s₀ : ι → (Rb).Reg → X.L.K) (Inc : Type)
  (z : Inc → (Rb).Reg → X.L.K) (dB : ℕ) (root : X.L.K) (slotInc : (Rb).Perms → Inc → Inc)
  (slotGroup : Subgroup (Rb).Perms)
  (hp : ∀ c, (Rb).OBimod (lawsb) (pass₀ c)) (hX : (Rb).OBimod (lawsb) X₀)
  (hcd : ∀ i, RecordDatum.CopyCutData (lawsb) (cellHostE Y N R' X E hK hO K) (cellHostMul Y N R' X E hK hO K)
    (cellHostUnit Y N R' X E hK hO K) X₀ dB (c₀ i) (s₀ i))
  (hQs : ∀ i, RecordDatum.ocut (Rb) (s₀ i) (RecordDatum.copyCutO (lawsb) (cellHostMul Y N R' X E hK hO K) (c₀ i)) =
    RecordDatum.copyCutO (lawsb) (cellHostMul Y N R' X E hK hO K) (c₀ i))
  (z_central : ∀ d, (Rb).IsCentral (z d)) (z_star : ∀ d, (Rb).star (z d) = z d)
  (z_idem : ∀ d, (Rb).prod (z d) (z d) = z d)
  (z_letter : ∀ d c, RecordDatum.ocut (Rb) (z d) (RecordDatum.oid (lawsb) [c]) =
    RecordDatum.rcut (lawsb) (z d) (RecordDatum.oid (lawsb) [c]))
  (root_spec : X.L.complexEmbedding root = ((Real.sqrt (dB : ℝ) : ℝ) : ℂ))
  (hstabm : ∀ k, O.act k O.base = O.base → RecordDatum.otwist (lawsb) k (cellHostMul Y N R' X E hK hO K) =
    cellHostMul Y N R' X E hK hO K)
  (hstabc : ∀ k, O.act k O.base = O.base → ∀ j, RecordDatum.otwist (lawsb) k (c₀ j) = c₀ (A.act k j))
  (hstabs : ∀ k, O.act k O.base = O.base → ∀ j, (Rb).slotAction k *ᵥ s₀ j = s₀ (A.act k j))
  (slot_z : ∀ g ∈ slotGroup, ∀ d, (Rb).slotAction g *ᵥ z d = z (slotInc g d))
  (inc_surj : ∀ g ∈ slotGroup, ∀ d' : Inc, ∃ d, slotInc g d = d')

/-- **The host of the cell at the bent datum with the wire** (Lemmas 15.16 and 15.17): at the positions
of the slot orbit of the base pair, the slot twists of the realized host of the code at the base pair and of its
passages through the letters, the copy cuts of the labelled copies of the centre, their supports and the incidences. -/
def cellWireCell : RecordDatum.WireCell (lawsb) :=
  RecordDatum.WireCell.ofOrbit (lawsb) O A (cellHostE Y N R' X E hK hO K) (cellHostMul Y N R' X E hK hO K)
    (cellHostUnit Y N R' X E hK hO K) pass₀ X₀ c₀ s₀ Inc z dB root slotInc slotGroup
    (obimod_bendDatum N R' X E (obimod_cellHostE Y N R' X E hK hO K hNe))
    (obimod_bendDatum N R' X E (obimod_cellHostMul Y N R' X E hK hO K hNm))
    (obimod_bendDatum N R' X E (obimod_cellHostUnit Y N R' X E hK hO K hNu)) hp hX hcd hQs z_central z_star z_idem
    z_letter root_spec hstabm hstabc hstabs slot_z inc_surj

include hNe hNm hNu in
/-- **The realized host of the code is a host of opened maps of the bent datum.** -/
theorem cellHost_openedHostLaws_bend :
    RecordDatum.OpenedHostLaws (lawsb) (cellHostE Y N R' X E hK hO K) (cellHostMul Y N R' X E hK hO K)
      (cellHostUnit Y N R' X E hK hO K) :=
  X.bend_openedHostLaws E false (cellHost_openedHostLaws Y N R' X E hK hO K hNe hNm hNu)

include hNe hNm hNu in
/-- **At every position the projection, the product and the unit of the host of the cell satisfy the laws of a host
of opened maps** (Section 15): they are the slot twists of the realized host at the base pair. -/
theorem cellWireCell_openedHostLaws (v : O.V) :
    RecordDatum.OpenedHostLaws (lawsb) (RecordDatum.SlotOrbit.mapAt (lawsb) O (cellHostE Y N R' X E hK hO K) v)
      (RecordDatum.SlotOrbit.mapAt (lawsb) O (cellHostMul Y N R' X E hK hO K) v)
      (RecordDatum.SlotOrbit.mapAt (lawsb) O (cellHostUnit Y N R' X E hK hO K) v) :=
  (cellHost_openedHostLaws_bend Y N R' X E hK hO K hNe hNm hNu).twist (O.shift v)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
