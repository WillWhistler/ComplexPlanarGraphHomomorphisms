module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireCorner
public import SymPlGH.Evaluation.Odd.Record.Wire.WireCellOrbitPass
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostInvWire
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The crossing laws and the letter laws of the host of the cell (Lemma 15.16)

Lemmas 15.16 and 15.17.

At the host of the cell at the bent datum (`cellWireCell`) the passages through the wire letters are the realized cut
passages (`cellWirePass₀_wire`) and satisfy the laws of passages of the realized host, every other letter is read on
two wire letters, and the range laws hold; so the crossing and letter laws follow from the passage of the copies of
the centre through the wire letters, the naturality of the base cable for the slot twists and the involutivity at the
base (`cellWireCell_crossLaws`). The involutivity at the base for every slot twist follows from the two-pair identity
on the word of the realization list at an old slot move of the twist, at the datum with the wire
(`cellWire_hbase_of_wireSymm`).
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

open scoped Notation.Cc_2 Notation.CV Notation.wL Notation.TPk Notation.W0_2

/-- **The passage of the host through a letter of the wire is the realized cut passage.** -/
theorem cellWirePass₀_wire (b : Bool) :
    cellWirePass₀ Y N R' X E hK hO K Pp UL (X.cellWireLetter R' E b) = cellHostWirePass Y N R' X E hK hO K Pp b := by
  cases b
  · exact X.bendWirePass_wire R' E UL
  · exact X.bendWirePass_wireDual R' E UL

include hU in
/-- **The crossing laws and the letter laws of the host of the cell** (Lemma 15.16): from the laws
of the realized host and of its passages through the wire letters, given the passage of the copies of the centre
through the wire letters as the unit, the naturality of the base cable for the slot twists of the projection, the
product, the copies of the centre and the passages through the wire letters, and the involutivity of the crossings at
the base for every slot twist. -/
theorem cellWireCell_crossLaws
    (hcpass : ∀ c, CellWireLetters N R' X E c → ∀ i, RecordDatum.ocomp (lawsb)
      (cellWirePass₀ Y N R' X E hK hO K Pp UL c) (RecordDatum.otensor (lawsb) (c₀ i) (RecordDatum.oid (lawsb) [c])) =
        RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) [c]) (c₀ i))
    (hbE : ∀ k, RecordDatum.WireCell.BaseNat (C := Cc) (cellHostE Y N R' X E hK hO K)
      (cellWirePass₀ Y N R' X E hK hO K Pp UL) (RecordDatum.otwist (lawsb) k (cellHostE Y N R' X E hK hO K)))
    (hbM : ∀ k, RecordDatum.WireCell.BaseNat (C := Cc) (cellHostE Y N R' X E hK hO K)
      (cellWirePass₀ Y N R' X E hK hO K Pp UL) (RecordDatum.otwist (lawsb) k (cellHostMul Y N R' X E hK hO K)))
    (hbC : ∀ k i, RecordDatum.WireCell.BaseNat (C := Cc) (cellHostE Y N R' X E hK hO K)
      (cellWirePass₀ Y N R' X E hK hO K Pp UL) (RecordDatum.otwist (lawsb) k (c₀ i)))
    (hbW : ∀ k c, CellWireLetters N R' X E c → RecordDatum.WireCell.BaseNat (C := Cc) (cellHostE Y N R' X E hK hO K)
      (cellWirePass₀ Y N R' X E hK hO K Pp UL)
      (RecordDatum.otwist (lawsb) k (cellWirePass₀ Y N R' X E hK hO K Pp UL c)))
    (hbase : ∀ k, RecordDatum.ocomp (lawsb) (RecordDatum.otwist (lawsb) k (RecordDatum.vcrossOf (lawsb)
        (cellHostE Y N R' X E hK hO K) (RecordDatum.otwist (lawsb) k⁻¹ (cellHostE Y N R' X E hK hO K))
        (cellWirePass₀ Y N R' X E hK hO K Pp UL)))
      (RecordDatum.vcrossOf (lawsb) (cellHostE Y N R' X E hK hO K)
        (RecordDatum.otwist (lawsb) k (cellHostE Y N R' X E hK hO K)) (cellWirePass₀ Y N R' X E hK hO K Pp UL)) =
      RecordDatum.otensor (lawsb) (cellHostE Y N R' X E hK hO K)
        (RecordDatum.otwist (lawsb) k (cellHostE Y N R' X E hK hO K))) :
    (CV).CrossLaws ∧ (CV).LetterLaws :=
  RecordDatum.ofOrbit_crossLaws_of_wireOpened (lawsb) O A
    (obimod_bendDatum N R' X E (obimod_cellHostE Y N R' X E hK hO K hNe))
    (obimod_bendDatum N R' X E (obimod_cellHostMul Y N R' X E hK hO K hNm))
    (obimod_bendDatum N R' X E (obimod_cellHostUnit Y N R' X E hK hO K hNu))
    (obimod_cellWirePass₀ Y N R' X E hK hO K Pp UL hN hper h₁ h₂ hUL)
    (obimod_cellWireCross₀ Y N R' X E hK hO K Pp UL hN hper h₁ h₂ hUL hNe) hcd hQs z_central z_star z_idem z_letter
    root_spec hstabm hstabc hstabs slot_z inc_surj (cellHost_openedHostLaws_bend Y N R' X E hK hO K hNe hNm hNu)
    (CellWireLetters N R' X E) (fun c hc => cellWirePass₀_openedPassLaws Y N R' X E hK hO K Pp UL hN c hc) hcpass
    (fun c hc => cellWirePass₀_fused Y N R' X E hK hO K Pp UL hper h₁ h₂ hU hUL c hc)
    (cellWireCell_rangeSupp Y N R' X E hK hO K Pp UL hN hper h₁ h₂ hUL hNe hNm hNu O A c₀ s₀ Inc z dB root slotInc
      slotGroup hcd hQs z_central z_star z_idem z_letter root_spec hstabm hstabc hstabs slot_z inc_surj)
    hbE hbM hbC hbW hbase

/-- **The involutivity of the crossings of the host of the cell at the base for every slot twist, at the datum with
the wire, from the two-pair symmetry on the word of the realization list** (Lemmas 15.16 and 15.17): for each slot
twist an old slot move with the two-pair identity of the carried projection and the carried crossing. -/
theorem cellWire_hbase_of_wireSymm (he₀ : (Rn).OBimod (RLaws) (cellHostE Y N R' X E hK hO K))
    (hsym : ∀ k : (Rn).Perms, ∃ g₀ : SlotPerm (S.outer.slotCount Y.O.sort),
      slotPerm Y.O.sort g₀ = FrameChain.oldSlotMove S.outer N.G N.mixed Cd Y.O ((TPk) k) ∧
      ((CTY) (wireProj Y (e := e) ▷ (W0)) * kronConj (Y.O.res.α g₀) ((CTY) ((W0) ◁ wireProj Y (e := e)))) *
          kronConj (Y.O.res.α g₀) ((CTY) (wireCross Y Pp)) *
          (kronConj (Y.O.res.α g₀) ((CTY) (wireProj Y (e := e) ▷ (W0))) * (CTY) ((W0) ◁ wireProj Y (e := e))) *
            (CTY) (wireCross Y Pp) *
            ((CTY) (wireProj Y (e := e) ▷ (W0)) * kronConj (Y.O.res.α g₀) ((CTY) ((W0) ◁ wireProj Y (e := e)))) =
        (CTY) (wireProj Y (e := e) ▷ (W0)) * kronConj (Y.O.res.α g₀) ((CTY) ((W0) ◁ wireProj Y (e := e))))
    (k : (Rn).Perms) :
    RecordDatum.ocomp (RLaws) (RecordDatum.otwist (RLaws) k (RecordDatum.vcrossOf (RLaws)
        (cellHostE Y N R' X E hK hO K) (RecordDatum.otwist (RLaws) k⁻¹ (cellHostE Y N R' X E hK hO K))
        (cellWirePass₀ Y N R' X E hK hO K Pp UL)))
      (RecordDatum.vcrossOf (RLaws) (cellHostE Y N R' X E hK hO K)
        (RecordDatum.otwist (RLaws) k (cellHostE Y N R' X E hK hO K)) (cellWirePass₀ Y N R' X E hK hO K Pp UL)) =
      RecordDatum.otensor (RLaws) (cellHostE Y N R' X E hK hO K)
        (RecordDatum.otwist (RLaws) k (cellHostE Y N R' X E hK hO K)) :=
  (hsym k).elim fun g₀ h => hinv_base_of_wireSymm Y N R' X E hK hO K Pp (cellWirePass₀ Y N R' X E hK hO K Pp UL)
    (cellWirePass₀_wire Y N R' X E hK hO K Pp UL) he₀ k g₀ h.1 h.2

end RNatCell

end SymPlGH.Evaluation.Odd.Record
