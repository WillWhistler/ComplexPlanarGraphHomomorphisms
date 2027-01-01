module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireCrossLawsWire
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireCorner
public import SymPlGH.Evaluation.Odd.Record.VacuaCableCopy
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The base cable of the host of the cell is natural for the twisted copies of the centre (Lemmas 15.16 and 15.17)

Lemmas 15.16 and 15.17.

The host word of the cell is a word of wire letters, and the passages of the realized host through the wire letters
pass the copies of the centre. So the base cable is natural for every slot twist of a copy
(`cellWire_hbC`, from `RecordDatum.baseNat_otwist_of_passState`), given the naturality of the base cable for the
twisted projection and the involutivity at the base for the inverse twist, which follows from the two-pair identity.
Hence the crossing and letter laws of the host of the cell follow without a separate naturality hypothesis for the
copies (`cellWireCell_crossLaws_of_pass`).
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

/-- **A passage passing a state with other coupons passes it at the datum.** -/
theorem passState_of_withCoupons {h : List (Fin R.letters)} {c : Fin R.letters} (p : R.OMap (h ++ [c]) ([c] ++ h))
    (x : R.OMap [] h)
    (hp : ocomp (withCoupons_laws R n cin cout cp laws) p
        (otensor (withCoupons_laws R n cin cout cp laws) x (oid (withCoupons_laws R n cin cout cp laws) [c])) =
      otensor (withCoupons_laws R n cin cout cp laws) (oid (withCoupons_laws R n cin cout cp laws) [c]) x) :
    ocomp laws p (otensor laws x (oid laws [c])) = otensor laws (oid laws [c]) x := by
  rw [ocomp_withCoupons laws n cin cout cp, otensor_withCoupons laws n cin cout cp x,
    otensor_withCoupons laws n cin cout cp _ x, oid_withCoupons laws n cin cout cp] at hp
  exact hp

/-- **A map on the range of a projection with other coupons lies on it at the datum.** -/
theorem ocomp_eq_of_withCoupons {u v : List (Fin R.letters)} (e : R.OMap v v) (x : R.OMap u v)
    (hx : ocomp (withCoupons_laws R n cin cout cp laws) e x = x) : ocomp laws e x = x :=
  (ocomp_withCoupons laws n cin cout cp e x).symm.trans hx

end RecordDatum

namespace ResolvedChargedData

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
  {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort lrd) (E : X.ExtendedReaders) (s : Bool)

/-- **A passage passing a state at the bent datum passes it at the datum with the wire.** -/
theorem unbend_passState {h : List (Fin (X.adjoinWireDatum E s).letters)} {c : Fin (X.adjoinWireDatum E s).letters}
    (p : (X.adjoinWireDatum E s).OMap (h ++ [c]) ([c] ++ h)) (x : (X.adjoinWireDatum E s).OMap [] h)
    (hp : RecordDatum.ocomp (X.bendWireDatum_laws E s) p (RecordDatum.otensor (X.bendWireDatum_laws E s) x
        (RecordDatum.oid (X.bendWireDatum_laws E s) [c])) =
      RecordDatum.otensor (X.bendWireDatum_laws E s) (RecordDatum.oid (X.bendWireDatum_laws E s) [c]) x) :
    RecordDatum.ocomp (X.adjoinWireDatum_laws E s) p (RecordDatum.otensor (X.adjoinWireDatum_laws E s) x
        (RecordDatum.oid (X.adjoinWireDatum_laws E s) [c])) =
      RecordDatum.otensor (X.adjoinWireDatum_laws E s) (RecordDatum.oid (X.adjoinWireDatum_laws E s) [c]) x :=
  RecordDatum.passState_of_withCoupons (X.adjoinWireDatum_laws E s) (X.bendWireDatum E s).coupons
    (X.bendWireDatum E s).couponIn (X.bendWireDatum E s).couponOut (X.bendWireDatum E s).coupon p x hp

/-- **A map on the range of a projection at the bent datum lies on it at the datum with the wire.** -/
theorem unbend_ocomp_eq {u v : List (Fin (X.adjoinWireDatum E s).letters)} (e : (X.adjoinWireDatum E s).OMap v v)
    (x : (X.adjoinWireDatum E s).OMap u v) (hx : RecordDatum.ocomp (X.bendWireDatum_laws E s) e x = x) :
    RecordDatum.ocomp (X.adjoinWireDatum_laws E s) e x = x :=
  RecordDatum.ocomp_eq_of_withCoupons (X.adjoinWireDatum_laws E s) (X.bendWireDatum E s).coupons
    (X.bendWireDatum E s).couponIn (X.bendWireDatum E s).couponOut (X.bendWireDatum E s).coupon e x hx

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


set_option hygiene false in
local notation "hsymT" => ∀ k : (Rn).Perms, ∃ g₀ : SlotPerm (S.outer.slotCount Y.O.sort),
      slotPerm Y.O.sort g₀ = FrameChain.oldSlotMove S.outer N.G N.mixed Cd Y.O ((TPk) k) ∧
      ((CTY) (wireProj Y (e := e) ▷ (W0)) * kronConj (Y.O.res.α g₀) ((CTY) ((W0) ◁ wireProj Y (e := e)))) *
          kronConj (Y.O.res.α g₀) ((CTY) (wireCross Y Pp)) *
          (kronConj (Y.O.res.α g₀) ((CTY) (wireProj Y (e := e) ▷ (W0))) * (CTY) ((W0) ◁ wireProj Y (e := e))) *
            (CTY) (wireCross Y Pp) *
            ((CTY) (wireProj Y (e := e) ▷ (W0)) * kronConj (Y.O.res.α g₀) ((CTY) ((W0) ◁ wireProj Y (e := e)))) =
        (CTY) (wireProj Y (e := e) ▷ (W0)) * kronConj (Y.O.res.α g₀) ((CTY) ((W0) ◁ wireProj Y (e := e)))

set_option hygiene false in
local notation "hcpassT" => ∀ c, CellWireLetters N R' X E c → ∀ i, RecordDatum.ocomp (lawsb)
      (cellWirePass₀ Y N R' X E hK hO K Pp UL c) (RecordDatum.otensor (lawsb) (c₀ i) (RecordDatum.oid (lawsb) [c])) =
        RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) [c]) (c₀ i)

set_option hygiene false in
local notation "hsuppT" => ∀ c, RecordDatum.ocomp (RLaws) (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) [c])
      (cellHostE Y N R' X E hK hO K)) (RecordDatum.ocomp (RLaws) (cellWirePass₀ Y N R' X E hK hO K Pp UL c)
        (RecordDatum.otensor (RLaws) (cellHostE Y N R' X E hK hO K) (RecordDatum.oid (RLaws) [c]))) =
      cellWirePass₀ Y N R' X E hK hO K Pp UL c

set_option maxHeartbeats 400000 in
/-- **The base cable of the host of the cell is natural for the slot twists of the copies of the centre**
(Lemmas 15.16 and 15.17): the copies lie on the projection and pass the wire letters, the host word
is a word of wire letters, the base cable is natural for the twisted projection, and the two-pair identity gives the
involutivity at the base. -/
theorem cellWire_hbC (hsupp : hsuppT) (hcpass : hcpassT)
    (hbE : ∀ k, NatW (RecordDatum.otwist (RLaws) k (cellHostE Y N R' X E hK hO K))) (hsym : hsymT)
    (k : (Rn).Perms) (i : ι) :
    RecordDatum.WireCell.BaseNat (C := Cc) (cellHostE Y N R' X E hK hO K)
      (cellWirePass₀ Y N R' X E hK hO K Pp UL) (RecordDatum.otwist (lawsb) k (c₀ i)) := by
  have he := obimod_cellHostE Y N R' X E hK hO K hNe
  have hp : ∀ c, (Rn).OBimod (RLaws) (cellWirePass₀ Y N R' X E hK hO K Pp UL c) := fun c =>
    X.unbend_obimod E false (obimod_cellWirePass₀ Y N R' X E hK hO K Pp UL hN hper h₁ h₂ hUL c)
  have hc := X.unbend_obimod E false (hcd i).obimod_c
  have hn := RecordDatum.baseNat_otwist_of_passState (RLaws) he hp hc (cellHostE_idem Y N R' X E hK hO K)
    (X.unbend_ocomp_eq E false _ _ (hcd i).c_e) hsupp (CellWireLetters N R' X E) (cellHostWord_wire Y N R' X E)
    (fun c hc' => X.unbend_passState E false _ _ (hcpass c hc' i)) k (hbE k)
    (cellWire_hbase_of_wireSymm Y N R' X E hK hO K Pp UL he hsym k⁻¹)
  exact X.bend_cabNat E false he hp (RecordDatum.obimod_otwist (RLaws) k hc) hn

include hU in
/-- **The crossing laws and the letter laws of the host of the cell from the passages of the copies of the centre**
(Lemmas 15.16 and 15.17): `cellWireCell_crossLaws_of_wire` with the naturality of the base cable for
the twisted copies produced by `cellWire_hbC`. -/
theorem cellWireCell_crossLaws_of_pass (hsupp : hsuppT) (hcpass : hcpassT)
    (hbE : ∀ k, NatW (RecordDatum.otwist (RLaws) k (cellHostE Y N R' X E hK hO K)))
    (hbM : ∀ k, NatW (RecordDatum.otwist (RLaws) k (cellHostMul Y N R' X E hK hO K)))
    (hbW : ∀ k c, CellWireLetters N R' X E c →
      NatW (RecordDatum.otwist (RLaws) k (cellWirePass₀ Y N R' X E hK hO K Pp UL c)))
    (hsym : hsymT) : (CV).CrossLaws ∧ (CV).LetterLaws :=
  cellWireCell_crossLaws_of_wire Y N R' X E hK hO K Pp UL hN hper h₁ h₂ hU hUL hNe hNm hNu O A c₀ s₀ Inc z dB root
    slotInc slotGroup hcd hQs z_central z_star z_idem z_letter root_spec hstabm hstabc hstabs slot_z inc_surj hcpass
    hbE hbM (fun k i => cellWire_hbC Y N R' X E hK hO K Pp UL hN hper h₁ h₂ hUL hNe hNm hNu O A c₀ s₀ Inc z dB root
      slotInc slotGroup hcd hQs z_central z_star z_idem z_letter root_spec hstabm hstabc hstabs slot_z inc_surj hsupp
      hcpass hbE hsym k i) hbW hsym

end RNatCell

end SymPlGH.Evaluation.Odd.Record
