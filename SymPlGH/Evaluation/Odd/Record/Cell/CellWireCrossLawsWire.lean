module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireCrossLaws
public import SymPlGH.Evaluation.Odd.Record.CouponsTransfer
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The crossing and letter laws of the host of the cell from the naturality at the datum with the wire

Lemmas 15.16 and 15.17.

The naturality of the base cable for the slot twists and the involutivity of the crossings at the base are produced
at the datum with the wire; the bent datum differs from it only in its coupons, so they hold at the bent datum
(`ResolvedChargedData.bend_cabNat`, `ResolvedChargedData.bend_hinvBase`), and the bimodule maps of the bent datum are
those of the datum with the wire (`ResolvedChargedData.unbend_obimod`). Hence the crossing and letter laws of the
host of the cell follow from the naturality at the datum with the wire and the two-pair symmetry on the word of the
realization list (`cellWireCell_crossLaws_of_wire`).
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

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) (n : ℕ)
  (cin cout : Fin n → List (Fin R.letters))
  (cp : ∀ k, Matrix (WordIdx R.letterDim (cout k)) (WordIdx R.letterDim (cin k)) L.K)

/-- **The bimodule maps of the datum with other coupons are those of the datum.** -/
theorem obimod_of_withCoupons {u v : List (Fin R.letters)} {f : R.OMap u v}
    (hf : (R.withCoupons n cin cout cp).OBimod (withCoupons_laws R n cin cout cp laws) f) : R.OBimod laws f := hf

end RecordDatum

namespace ResolvedChargedData

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
  {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort lrd) (E : X.ExtendedReaders) (s : Bool)

/-- **A bimodule map at the bent datum is a bimodule map at the datum with the wire.** -/
theorem unbend_obimod {u v : List (Fin (X.adjoinWireDatum E s).letters)} {f : (X.adjoinWireDatum E s).OMap u v}
    (hf : (X.bendWireDatum E s).OBimod (X.bendWireDatum_laws E s) f) :
    (X.adjoinWireDatum E s).OBimod (X.adjoinWireDatum_laws E s) f :=
  RecordDatum.obimod_of_withCoupons (X.adjoinWireDatum_laws E s) (X.bendWireDatum E s).coupons
    (X.bendWireDatum E s).couponIn (X.bendWireDatum E s).couponOut (X.bendWireDatum E s).coupon hf

end ResolvedChargedData

namespace RNatCell

open SymPlGH.Even.Record
open SymPlGH.Evaluation.Symmetric (sepMorW)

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

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  {Pi : Detectors.Alpha.aread (AlphY).obj U ⟶ Detectors.Alpha.aread (AlphY).obj U}
  (Pp : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom) (UL : Matrix (Fin q) (Fin q) X.L.K)

open scoped Notation.hW_2

variable (hN : ∀ b, CellNatural Y N R' X E (cellPassMap Y Pp b)) (hper : 1 < period) {Uc : Matrix (Fin q) (Fin q) ℂ}
  (h₁ : FrobCodeFamily.Carrier.Hom (N.V' 1) (N.W' 1) Uc)
  (h₂ : FrobCodeFamily.Carrier.Hom (N.V' (period - 1)) (N.W' (period - 1)) (Uc.map star))
  (hU : Ucᴴ * Uc = 1 ∧ Uc * Ucᴴ = 1) (hUL : ∀ i j, X.L.complexEmbedding (UL i j) = Uc i j)


variable (hNe : CellNatural Y N R' X E e) (hNm : CellNatural Y N R' X E mu) (hNu : CellNatural Y N R' X E u)
  (O : RecordDatum.SlotOrbit (Rb)) {ι : Type} (A : RecordDatum.LabelAction (Rb) ι)
  (c₀ : ι → (Rb).OMap [] (cellHostWord Y N R' X E U)) (s₀ : ι → (Rb).Reg → X.L.K) (Inc : Type)
  (z : Inc → (Rb).Reg → X.L.K) (dB : ℕ) (root : X.L.K) (slotInc : (Rb).Perms → Inc → Inc)
  (slotGroup : Subgroup (Rb).Perms)
  (hcd : ∀ i, RecordDatum.CopyCutData (lawsb) (cellHostE Y N R' X E hK hO K) (cellHostMul Y N R' X E hK hO K)
    (cellHostUnit Y N R' X E hK hO K) (cellWireCross₀ Y N R' X E hK hO K Pp UL) dB (c₀ i) (s₀ i))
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

open scoped Notation.Cc_2 Notation.CV Notation.wL Notation.TPk Notation.W0_2 Notation.NatW

set_option maxHeartbeats 750000 in
include hU in
/-- **The crossing laws and the letter laws of the host of the cell from the naturality at the datum with the wire**
(Lemma 15.16): the naturality of the base cable for the slot twists of the projection, the
product and the passages through the wire letters at the datum with the wire, and for each slot twist an old slot
move with the two-pair identity of the carried projection and the carried crossing. -/
theorem cellWireCell_crossLaws_of_wire
    (hcpass : ∀ c, CellWireLetters N R' X E c → ∀ i, RecordDatum.ocomp (lawsb)
      (cellWirePass₀ Y N R' X E hK hO K Pp UL c) (RecordDatum.otensor (lawsb) (c₀ i) (RecordDatum.oid (lawsb) [c])) =
        RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) [c]) (c₀ i))
    (hbE : ∀ k, NatW (RecordDatum.otwist (RLaws) k (cellHostE Y N R' X E hK hO K)))
    (hbM : ∀ k, NatW (RecordDatum.otwist (RLaws) k (cellHostMul Y N R' X E hK hO K)))
    (hbC : ∀ k i, RecordDatum.WireCell.BaseNat (C := Cc) (cellHostE Y N R' X E hK hO K)
      (cellWirePass₀ Y N R' X E hK hO K Pp UL) (RecordDatum.otwist (lawsb) k (c₀ i)))
    (hbW : ∀ k c, CellWireLetters N R' X E c →
      NatW (RecordDatum.otwist (RLaws) k (cellWirePass₀ Y N R' X E hK hO K Pp UL c)))
    (hsym : ∀ k : (Rn).Perms, ∃ g₀ : SlotPerm (S.outer.slotCount Y.O.sort),
      slotPerm Y.O.sort g₀ = FrameChain.oldSlotMove S.outer N.G N.mixed Cd Y.O ((TPk) k) ∧
      ((CTY) (wireProj Y (e := e) ▷ (W0)) * kronConj (Y.O.res.α g₀) ((CTY) ((W0) ◁ wireProj Y (e := e)))) *
          kronConj (Y.O.res.α g₀) ((CTY) (wireCross Y Pp)) *
          (kronConj (Y.O.res.α g₀) ((CTY) (wireProj Y (e := e) ▷ (W0))) * (CTY) ((W0) ◁ wireProj Y (e := e))) *
            (CTY) (wireCross Y Pp) *
            ((CTY) (wireProj Y (e := e) ▷ (W0)) * kronConj (Y.O.res.α g₀) ((CTY) ((W0) ◁ wireProj Y (e := e)))) =
        (CTY) (wireProj Y (e := e) ▷ (W0)) * kronConj (Y.O.res.α g₀) ((CTY) ((W0) ◁ wireProj Y (e := e)))) :
    (CV).CrossLaws ∧ (CV).LetterLaws := by
  have he := obimod_cellHostE Y N R' X E hK hO K hNe
  have hp : ∀ c, (Rn).OBimod (RLaws) (cellWirePass₀ Y N R' X E hK hO K Pp UL c) := fun c =>
    X.unbend_obimod E false (obimod_cellWirePass₀ Y N R' X E hK hO K Pp UL hN hper h₁ h₂ hUL c)
  refine cellWireCell_crossLaws Y N R' X E hK hO K Pp UL hN hper h₁ h₂ hU hUL hNe hNm hNu O A c₀ s₀ Inc z dB root
    slotInc slotGroup hcd hQs z_central z_star z_idem z_letter root_spec hstabm hstabc hstabs slot_z inc_surj hcpass
    (fun k => X.bend_cabNat E false he hp (RecordDatum.obimod_otwist (RLaws) k he) (hbE k))
    (fun k => X.bend_cabNat E false he hp
      (RecordDatum.obimod_otwist (RLaws) k (obimod_cellHostMul Y N R' X E hK hO K hNm)) (hbM k)) hbC
    (fun k c hc => X.bend_cabNat E false he hp (RecordDatum.obimod_otwist (RLaws) k (hp c)) (hbW k c hc))
    (fun k => X.bend_hinvBase E false
      (cellWire_hbase_of_wireSymm Y N R' X E hK hO K Pp UL he hsym k))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
