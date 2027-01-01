module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireLaws
public import SymPlGH.Evaluation.Odd.Record.R.RNatPhysRealize
public import SymPlGH.Evaluation.Odd.Record.Bent.BentWireSource
public import SymPlGH.Evaluation.Odd.Record.Wire.WireCellOrbitPhys
public import SymPlGH.Evaluation.Odd.Record.Wire.WireReaderCoaction
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation

/-!
# The host of the cell at the bent datum realized physically

Lemmas 15.16 and 15.17 (actual maps, full
powers being used inside), Lemmas 13.19, 13.25, 13.27 and 17.24 (reflection takes the adjoint), Section 15.

* `ResolvedChargedData.ophys_otwist_bendWirePass`: when the slot twists of the passages of a host word through the two
  wire letters are realized physically with their adjoints, and so are the identifications of the fused letters with
  the wire words, the slot twists of its passages through every letter of the bent datum are: each is the transported
  cable of the twisted passages through the wire word, the identifications being fixed by the twists.
* At the physical frame of the bend datum of the left shore: the slot action is realized at the member frame placement
  (`FrobNewCodes.Placement.bendWire_slotAction_realized`), so the slot twists of a bimodule map whose value at the unit
  is realized with that of its adjoint are realized physically with their adjoints
  (`FrobNewCodes.Placement.ophys_otwist_bendWire`).
* The value at the unit of the realization of an actual map over the alphabet of the cell is realized at the member
  frame placement of the bend datum, as at that of the datum with the wire, which has the same lines and letters
  (`RNatCell.uRealized_realNat_bend`), in all coordinates of juxtaposed record words
  (`RNatCell.uRealized_realNatAt_bend`).
* So the host of the cell at the bent datum (`RNatCell.cellWireCell`) is realized physically
  (`RNatCell.cellWireCell_physVacua`), when the copies of the centre have their values at the unit realized with those
  of their adjoints and the cuts of the empty word by the incidences are realized.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix PhysicalFrame
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

/-! ### The passages through every letter of the bent datum -/

namespace ResolvedChargedData

open SymPlGH.Even.Record

section BendPass

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
  (R : Cd.FrameResolution k) {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {pts : ∀ c, SortPoints R.toSlotFrame (letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin qP)}
  (X : ResolvedChargedData D period R.toSlotFrame (R.carrierLetters (frobChargedCarrier period V W)) letterSort
    (pointReaders R.toSlotFrame pts rdr))
  (E : X.ExtendedReaders) (UL : Matrix (Fin qP) (Fin qP) X.L.K)

open scoped RNatCell.Notation.Rn RNatCell.Notation.RLaws RNatCell.Notation.Rb_3 RNatCell.Notation.lawsb_3

/-- **The slot twists of the passages through every letter of the bent datum are realized physically with their
adjoints** (Lemma 15.17), when those of the passages through the two wire letters are and
the identifications of the fused letters with the wire words are: the identifications are fixed by the twists, so the
twist of a transported cable is the transported cable of the twisted passages. -/
theorem ophys_otwist_bendWirePass {q' : ℕ} {PF : PhysicalFrame (Rb) q'} {CL : RecordCodeLegs (Rb) (lawsb) q'}
    (Cl : PhysicalClosure PF (lawsb) CL) {h : List (Fin (Rn).letters)} {pw : X.BendPassTy R E h RecordDatum.wire}
    {pwd : X.BendPassTy R E h RecordDatum.wireDual}
    (hpw : ∀ g, OPhys (lawsb) PF (RecordDatum.otwist (lawsb) g pw))
    (hpwd : ∀ g, OPhys (lawsb) PF (RecordDatum.otwist (lawsb) g pwd))
    (hφ0 : OPhys (lawsb) PF (X.fusedWireIso E (RLaws)))
    (hφ1 : OPhys (lawsb) PF (X.fusedSourceIso R E (RLaws) UL)) (g : (Rb).Perms) (c : Fin (Rn).letters) :
    OPhys (lawsb) PF (RecordDatum.otwist (lawsb) g (X.bendWirePass R E UL pw pwd c)) := by
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun b => Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => l.elim0) j) b)
    i) c
  · exact hpw g
  · exact hpwd g
  · show OPhys (lawsb) PF (RecordDatum.otwist (lawsb) g
      (RecordDatum.fusedPassO (lawsb) (x := RecordDatum.wireDual) (y := RecordDatum.wire) pwd pw
        (X.fusedWireIso E (RLaws))))
    exact (congrArg (OPhys (lawsb) PF)
      (RecordDatum.otwist_fusedPassO (lawsb) g (X.bendWire_otwist_fusedWireIso R E g))).mpr
      (OPhys.fusedPassO Cl (hpwd g) (hpw g) hφ0)
  · show OPhys (lawsb) PF (RecordDatum.otwist (lawsb) g
      (RecordDatum.fusedPassO (lawsb) (x := RecordDatum.wireDual) (y := RecordDatum.wire) pwd pw
        (X.fusedSourceIso R E (RLaws) UL)))
    exact (congrArg (OPhys (lawsb) PF)
      (RecordDatum.otwist_fusedPassO (lawsb) g (X.bendWire_otwist_fusedSourceIso R E UL g))).mpr
      (OPhys.fusedPassO Cl (hpwd g) (hpw g) hφ1)

end BendPass

end ResolvedChargedData

/-! ### Slot twists at the physical frame of the bend datum -/

section FrobWirePlacement

open SymPlGH.Even.Record

variable {q : ℕ} {Pr : Presentation q q} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

namespace FrobNewCodes

variable (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')

namespace Placement

variable {N} (Np : N.Placement) {Y : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ Y.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ Y.palette.rightOrder}
  (xfer : FineToLocal D period Y hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (C : FramedCyclicPresentation D period) (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (finite : C.HasFiniteRawType)
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders)
  (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
  (hδ : (Np.familyRanges xfer roots C conj keep).FusedReadersActual Cd R' X E rd)
  (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
    ((Np.familyRanges xfer roots C conj keep).rangeFrameAct Cd R') X.h)
  (hX : X.SupportRecord pair) (s : Bool)
  (hwire : ∀ d : Degree period, d = ExpansionTable.pairDegV period s ∨ d = -ExpansionTable.pairDegV period s →
    (Np.familyRanges xfer roots C conj keep).LetterCoactionActual
      (N.letterSort (Charged.chargeOf period (Charged.dletter period s d))) (Charged.dletter period s d)
      (S.rd (Charged.chargeOf period (Charged.dletter period s d))).proj)

open scoped RNatCell.Notation.Eb Notation.Rwb Notation.lawsb Notation.PFB Notation.WFPB_2

set_option maxHeartbeats 480000

/-- **The slot action of the bend datum is realized at its member frame placement** (Lemma 13.27: the slot
permutations on the full frame are actual), by the compressed slot exchanges of the full frame. -/
theorem bendWire_slotAction_realized (g : (Rwb).Perms) :
    (WFPB).Realized R'.ι .ref .ref (((Rwb).slotAction g).map X.L.complexEmbedding) :=
  (WFPB).mergedRealized_slotAction
    (X.wireCouponsMergedActionTie R' (Eb) s (Rwb).coupons (Rwb).couponIn (Rwb).couponOut (Rwb).coupon)
    (fun _ => (Np.familyRanges xfer roots C conj keep).exchMat_mem (local_emptyWire xfer S.charts roots C conj keep)
      Cd _) g

set_option maxHeartbeats 200000

set_option maxHeartbeats 2840000

include finite hav hX hwire rd hδ in
/-- **The slot twists of a bimodule map of the bend datum whose value at the unit is realized with that of its adjoint
are realized physically with their adjoints** (Lemmas 13.19 and 15.19). -/
theorem ophys_otwist_bendWire {u v : List (Fin (Rwb).letters)} {f : (Rwb).OMap u v} (hf : (Rwb).OBimod (lawsb) f)
    (h : (WFPB).URealized R'.ι (lawsb) f) (ha : (WFPB).URealized R'.ι (lawsb) (RecordDatum.oadj (lawsb) f))
    (g : (Rwb).Perms) : OPhys (lawsb) (PFB) (RecordDatum.otwist (lawsb) g f) := by
  have Cl := (Np.bendWire_physFrameParts R' xfer roots C conj keep finite X E rd hδ hav hX s hwire).1
  exact LinePlacement.ophys_otwist_of_uRealized (D := Rwb) R'.toMergedFrameFull
    (mergedSlotPlace (Rwb) R'.toMergedFrameFull) (mergedSlotPlace_typed (Rwb) R'.toMergedFrameFull)
    (mergedSlotPlace_injective (Rwb) R'.toMergedFrameFull) (WFPB) (lawsb) Cl
    (Np.bendWire_slotAction_realized R' xfer roots C conj keep X E s) hf h ha g

set_option maxHeartbeats 200000

end Placement

end FrobNewCodes

end FrobWirePlacement

/-! ### The host of the cell at the bent datum -/

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (Np : N.Placement)
  (E : X.ExtendedReaders)
  (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
  (hδ : (Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).FusedReadersActual Cd R' X E rd)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Eb Notation.Rn_RLaws Notation.Cfc Notation.YB Notation.RngY Notation.ExtCY_2 Notation.WAY
  Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.EDagY Notation.EWY Notation.Rb_4
  Notation.lawsb_5 Notation.WFPB Notation.PFB Notation.WFP_2

/-- **The words of letters and their charts at the member frame placements of the datum with the wire and of the bend
datum agree.** -/
theorem bend_wordW (u : List (Fin (Rn).letters)) :
    (WFP).wordW u = (WFPB).wordW u ∧ HEq ((WFP).wordCh u) ((WFPB).wordCh u) := by
  induction u with
  | nil => exact ⟨rfl, HEq.rfl⟩
  | cons a u ih =>
    exact ⟨congrArg (Word.tensor ((WFPB).letterWord a)) ih.1,
      LinePlacement.heq_orderedProductChart_right ((WFPB).letterChart a) ih.1 ih.2⟩

set_option maxHeartbeats 840000

/-- **A map whose value at the unit is realized at the member frame placement of the datum with the wire has its value
at the unit realized at that of the bend datum**: the two placements have the same lines and letters. -/
theorem uRealized_bend_of {u v : List (Fin (Rn).letters)} {f : (Rn).OMap u v}
    (h : ((Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).adjoinWireFramePlacement
      (Np.familyRanges_full Y.xfer Y.roots C Y.conj Y.keep) (local_emptyWire Y.xfer S.charts Y.roots C Y.conj Y.keep)
      Cd R' X (Eb) false C Y.positive).URealized R'.ι (RLaws) f) :
    (WFPB).URealized R'.ι (lawsb) f := by
  obtain ⟨M, hM, hO⟩ := h
  refine ⟨M, ?_, hO⟩
  rcases hM with h0 | hM
  · exact Or.inl h0
  · exact Or.inr (LinePlacement.scaledMem_of_heq (bend_wordW Y N R' X Np E u).1
      (congrArg (Word.tensor (WFPB).frameWord) (bend_wordW Y N R' X Np E v).1) (bend_wordW Y N R' X Np E u).2
      (LinePlacement.heq_orderedProductChart_right (WFPB).frameChart (bend_wordW Y N R' X Np E v).1
        (bend_wordW Y N R' X Np E v).2) hM)

set_option maxHeartbeats 200000

/-- **The value at the unit of the realization of an actual map over the alphabet of the cell is realized at the
member frame placement of the bend datum** (Lemmas 13.19, 15.16, 15.17 and 17.24): it is the realization of a regular
member of the bank of the cell, and the placement has the lines and letters of that of the datum with the wire. -/
theorem uRealized_realNat_bend {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W} (hg : g.hom ∈ (EActY).actual) :
    (WFPB).URealized R'.ι (lawsb) (realNat Y N R' X (Eb) hK hO g hg) := by
  obtain ⟨Mb, hMb, hreg, -, -, e⟩ := exists_cellTransport_whole Y hg
  rw [realNat_eq_realBank Y N R' X (Eb) hK hO hg hMb e]
  exact uRealized_bend_of Y N R' X Np E
    (uRealized_realBank Y N R' X (Eb) hK hO Np Y.xfer Y.roots Y.conj Y.keep Y.positive hMb hreg)

/-- **The value at the unit of the realization in the coordinates of record words identified with those of the words
is realized** at the member frame placement of the bend datum. -/
theorem uRealized_realNatAt_bend {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W} (hg : g.hom ∈ (EActY).actual)
    {x y : List (Fin (Rn).letters)} (hx : x = cellWord Y N R' X (Eb) U) (hy : y = cellWord Y N R' X (Eb) W)
    {ex : WordIdx (Rn).letterDim x ≃ Fine.wordTy (YB) ((CBaseY) U)}
    {ey : WordIdx (Rn).letterDim y ≃ Fine.wordTy (YB) ((CBaseY) W)}
    (hex : ex = (Equiv.cast (congrArg (WordIdx (Rn).letterDim) hx)).trans (cellWordEquiv Y N R' X (Eb) U))
    (hey : ey = (Equiv.cast (congrArg (WordIdx (Rn).letterDim) hy)).trans (cellWordEquiv Y N R' X (Eb) W)) :
    (WFPB).URealized R'.ι (lawsb) (realNatAt Y N R' X (Eb) hK hO g hg ex ey) := by
  subst hex hey
  subst hx hy
  exact uRealized_realNat_bend Y N R' X Np E hK hO hg

/-- **The realization and its adjoint in coordinates of record words identified with those of the words have their
values at the unit realized** at the member frame placement of the bend datum. -/
theorem uRealized_realNatAt_adj_bend {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W}
    (hg : g.hom ∈ (EActY).actual) {x y : List (Fin (Rn).letters)} (hx : x = cellWord Y N R' X (Eb) U)
    (hy : y = cellWord Y N R' X (Eb) W) {ex : WordIdx (Rn).letterDim x ≃ Fine.wordTy (YB) ((CBaseY) U)}
    {ey : WordIdx (Rn).letterDim y ≃ Fine.wordTy (YB) ((CBaseY) W)}
    (hex : ex = (Equiv.cast (congrArg (WordIdx (Rn).letterDim) hx)).trans (cellWordEquiv Y N R' X (Eb) U))
    (hey : ey = (Equiv.cast (congrArg (WordIdx (Rn).letterDim) hy)).trans (cellWordEquiv Y N R' X (Eb) W)) :
    (WFPB).URealized R'.ι (lawsb) (realNatAt Y N R' X (Eb) hK hO g hg ex ey) ∧
      (WFPB).URealized R'.ι (lawsb) (RecordDatum.oadj (lawsb) (realNatAt Y N R' X (Eb) hK hO g hg ex ey)) := by
  have hga := (EActY).adjoint_mem hg
  refine ⟨uRealized_realNatAt_bend Y N R' X Np E hK hO hg hx hy hex hey, ?_⟩
  rw [show RecordDatum.oadj (lawsb) (realNatAt Y N R' X (Eb) hK hO g hg ex ey) =
      realNatAt Y N R' X (Eb) hK hO _ hga ey ex from oadj_realNatAt Y N R' X (Eb) hK hO hg hga ex ey]
  exact uRealized_realNatAt_bend Y N R' X Np E hK hO hga hy hx hey hex

/-- **The realization and its adjoint have their values at the unit realized** at the member frame placement of the
bend datum. -/
theorem uRealized_realNat_adj_bend {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W}
    (hg : g.hom ∈ (EActY).actual) :
    (WFPB).URealized R'.ι (lawsb) (realNat Y N R' X (Eb) hK hO g hg) ∧
      (WFPB).URealized R'.ι (lawsb) (RecordDatum.oadj (lawsb) (realNat Y N R' X (Eb) hK hO g hg)) :=
  uRealized_realNatAt_adj_bend Y N R' X Np E hK hO hg rfl rfl (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl)

/-- **A multiple of a map whose value at the unit is realized with that of its adjoint** has the same property. -/
theorem uRealized_smul_adj_bend {u v : List (Fin (Rn).letters)} {f : (Rb).OMap u v} (c : X.L.K)
    (h : (WFPB).URealized R'.ι (lawsb) f ∧ (WFPB).URealized R'.ι (lawsb) (RecordDatum.oadj (lawsb) f)) :
    (WFPB).URealized R'.ι (lawsb) (c • f) ∧
      (WFPB).URealized R'.ι (lawsb) (RecordDatum.oadj (lawsb) (c • f)) :=
  ⟨LinePlacement.uRealized_smul c h.1, LinePlacement.uRealized_oadj_smul c h.2⟩

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  {Pi : Detectors.Alpha.aread (AlphY).obj U ⟶ Detectors.Alpha.aread (AlphY).obj U}
  (Pp : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom) (UL : Matrix (Fin q) (Fin q) X.L.K)

open scoped Notation.hW_3

variable (hN : ∀ b, CellNatural Y N R' X (Eb) (cellPassMap Y Pp b)) (hper : 1 < period) {Uc : Matrix (Fin q) (Fin q) ℂ}
  (h₁ : FrobCodeFamily.Carrier.Hom (N.V' 1) (N.W' 1) Uc)
  (h₂ : FrobCodeFamily.Carrier.Hom (N.V' (period - 1)) (N.W' (period - 1)) (Uc.map star))
  (hU : Ucᴴ * Uc = 1 ∧ Uc * Ucᴴ = 1) (hUL : ∀ i j, X.L.complexEmbedding (UL i j) = Uc i j)


variable (hNe : CellNatural Y N R' X (Eb) e) (hNm : CellNatural Y N R' X (Eb) mu) (hNu : CellNatural Y N R' X (Eb) u)
  (O : RecordDatum.SlotOrbit (Rb)) {ι : Type} (A : RecordDatum.LabelAction (Rb) ι)
  (c₀ : ι → (Rb).OMap [] (cellHostWord Y N R' X (Eb) U)) (s₀ : ι → (Rb).Reg → X.L.K) (Inc : Type)
  (z : Inc → (Rb).Reg → X.L.K) (dB : ℕ) (root : X.L.K) (slotInc : (Rb).Perms → Inc → Inc)
  (slotGroup : Subgroup (Rb).Perms)
  (hcd : ∀ i, RecordDatum.CopyCutData (lawsb) (cellHostE Y N R' X (Eb) hK hO K) (cellHostMul Y N R' X (Eb) hK hO K)
    (cellHostUnit Y N R' X (Eb) hK hO K) (cellWireCross₀ Y N R' X (Eb) hK hO K Pp UL) dB (c₀ i) (s₀ i))
  (hQs : ∀ i, RecordDatum.ocut (Rb) (s₀ i) (RecordDatum.copyCutO (lawsb) (cellHostMul Y N R' X (Eb) hK hO K) (c₀ i)) =
    RecordDatum.copyCutO (lawsb) (cellHostMul Y N R' X (Eb) hK hO K) (c₀ i))
  (z_central : ∀ d, (Rb).IsCentral (z d)) (z_star : ∀ d, (Rb).star (z d) = z d)
  (z_idem : ∀ d, (Rb).prod (z d) (z d) = z d)
  (z_letter : ∀ d c, RecordDatum.ocut (Rb) (z d) (RecordDatum.oid (lawsb) [c]) =
    RecordDatum.rcut (lawsb) (z d) (RecordDatum.oid (lawsb) [c]))
  (root_spec : X.L.complexEmbedding root = ((Real.sqrt (dB : ℝ) : ℝ) : ℂ))
  (hstabm : ∀ k, O.act k O.base = O.base → RecordDatum.otwist (lawsb) k (cellHostMul Y N R' X (Eb) hK hO K) =
    cellHostMul Y N R' X (Eb) hK hO K)
  (hstabc : ∀ k, O.act k O.base = O.base → ∀ j, RecordDatum.otwist (lawsb) k (c₀ j) = c₀ (A.act k j))
  (hstabs : ∀ k, O.act k O.base = O.base → ∀ j, (Rb).slotAction k *ᵥ s₀ j = s₀ (A.act k j))
  (slot_z : ∀ g ∈ slotGroup, ∀ d, (Rb).slotAction g *ᵥ z d = z (slotInc g d))
  (inc_surj : ∀ g ∈ slotGroup, ∀ d' : Inc, ∃ d, slotInc g d = d')

set_option hygiene false in
local notation "Cc" => cellWireCell Y N R' X (Eb) hK hO K hNe hNm hNu O A (cellWirePass₀ Y N R' X (Eb) hK hO K Pp UL)
  (cellWireCross₀ Y N R' X (Eb) hK hO K Pp UL) c₀ s₀ Inc z dB root slotInc slotGroup
  (obimod_cellWirePass₀ Y N R' X (Eb) hK hO K Pp UL hN hper h₁ h₂ hUL)
  (obimod_cellWireCross₀ Y N R' X (Eb) hK hO K Pp UL hN hper h₁ h₂ hUL hNe) hcd hQs z_central z_star z_idem z_letter
  root_spec hstabm hstabc hstabs slot_z inc_surj


/-- The projection of the realized host and its adjoint have their values at the unit realized. -/
theorem uRealized_cellHostE_bend :
    (WFPB).URealized R'.ι (lawsb) (cellHostE Y N R' X (Eb) hK hO K) ∧
      (WFPB).URealized R'.ι (lawsb) (RecordDatum.oadj (lawsb) (cellHostE Y N R' X (Eb) hK hO K)) :=
  uRealized_realNat_adj_bend Y N R' X Np E hK hO (CellWordCode.he K)

/-- The product of the realized host and its adjoint have their values at the unit realized. -/
theorem uRealized_cellHostMul_bend :
    (WFPB).URealized R'.ι (lawsb) (cellHostMul Y N R' X (Eb) hK hO K) ∧
      (WFPB).URealized R'.ι (lawsb) (RecordDatum.oadj (lawsb) (cellHostMul Y N R' X (Eb) hK hO K)) :=
  uRealized_smul_adj_bend Y N R' X Np E _
    (uRealized_realNatAt_adj_bend Y N R' X Np E hK hO (CellWordCode.hmu K) (List.map_append).symm rfl
      (appendIdx_wireEquiv Y N R' X (Eb) _ _) (Equiv.ext fun _ => rfl))

/-- The unit of the realized host and its adjoint have their values at the unit realized. -/
theorem uRealized_cellHostUnit_bend :
    (WFPB).URealized R'.ι (lawsb) (cellHostUnit Y N R' X (Eb) hK hO K) ∧
      (WFPB).URealized R'.ι (lawsb) (RecordDatum.oadj (lawsb) (cellHostUnit Y N R' X (Eb) hK hO K)) :=
  uRealized_smul_adj_bend Y N R' X Np E _ (uRealized_realNat_adj_bend Y N R' X Np E hK hO (CellWordCode.hu K))

/-- The passages of the realized host through the wire letters and their adjoints have their values at the unit
realized. -/
theorem uRealized_cellHostWirePass_bend (b : Bool) :
    (WFPB).URealized R'.ι (lawsb) (cellHostWirePass Y N R' X (Eb) hK hO K Pp b) ∧
      (WFPB).URealized R'.ι (lawsb) (RecordDatum.oadj (lawsb) (cellHostWirePass Y N R' X (Eb) hK hO K Pp b)) :=
  uRealized_realNatAt_adj_bend Y N R' X Np E hK hO (cellPassMap_actual Y K Pp b) (List.map_append).symm
    (List.map_append).symm (appendIdx_wireEquiv Y N R' X (Eb) _ _) (appendIdx_wireEquiv Y N R' X (Eb) _ _)

set_option maxHeartbeats 800000

include hN hper h₁ h₂ hUL hNe hNm hNu rd hδ in
/-- **The host of the cell at the bent datum is realized physically** (Lemmas 13.19, 13.27, 15.16, 15.17 and 17.24): at
every position its projection, product, unit, passages and block cuts are realized physically with their adjoints, the
passages through the fused letters being the transported cables of those through the wire words; when the copies of the
centre at the base have their values at the unit realized with those of their adjoints and the cuts of the empty word by
the incidences are realized. -/
theorem cellWireCell_physVacua
    (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).rangeFrameAct Cd R') X.h)
    (hX : X.SupportRecord pair)
    (hUL' : ∀ i j, X.L.complexEmbedding (UL i j) = OddSupportPair.ShoreMatrices.srcU D i j)
    (hc₀ : ∀ i, (WFPB).URealized R'.ι (lawsb) (c₀ i) ∧
      (WFPB).URealized R'.ι (lawsb) (RecordDatum.oadj (lawsb) (c₀ i)))
    (hz : ∀ d, Phys0 (PFB) (RecordDatum.ocut (Rb) (z d) (RecordDatum.oid (lawsb) []))) :
    (Cc).vacua.PhysVacua (PFB) := by
  have hwire := Np.wireCoactionActual Y.xfer Y.roots C Y.conj Y.keep finite false
  have Cl := (Np.bendWire_physFrameParts R' Y.xfer Y.roots C Y.conj Y.keep finite X E rd hδ hav hX false hwire).1
  have tw : ∀ {u v : List (Fin (Rb).letters)} {f : (Rb).OMap u v}, (Rb).OBimod (lawsb) f →
      ((WFPB).URealized R'.ι (lawsb) f ∧ (WFPB).URealized R'.ι (lawsb) (RecordDatum.oadj (lawsb) f)) →
      ∀ g, OPhys (lawsb) (PFB) (RecordDatum.otwist (lawsb) g f) := fun hf h g =>
    Np.ophys_otwist_bendWire R' Y.xfer Y.roots C Y.conj Y.keep finite X E rd hδ hav hX false hwire hf h.1 h.2 g
  have hφ0 : OPhys (lawsb) (PFB) (X.fusedWireIso (Eb) (RLaws)) :=
    Np.ophys_of_oRealized_bendWire R' Y.xfer Y.roots C Y.conj Y.keep finite X E rd hδ hav hX false hwire
      (X.bendWire_obimod R' (Eb) (X.obimod_fusedWireIso (Eb) (RLaws)))
      (Np.bendWire_realized_fusedWireIso R' Y.xfer Y.roots C Y.conj Y.keep X E rd hδ hX hwire)
  have hφ1 : OPhys (lawsb) (PFB) (X.fusedSourceIso R' (Eb) (RLaws) UL) :=
    Np.ophys_of_oRealized_bendWire R' Y.xfer Y.roots C Y.conj Y.keep finite X E rd hδ hav hX false hwire
      (X.bendWire_obimod R' (Eb) (X.obimod_fusedSourceIso R' (Eb) (RLaws) hper h₁ h₂ hUL))
      (Np.bendWire_realized_fusedSourceIso R' Y.xfer Y.roots C Y.conj Y.keep X E rd hδ hX hwire hUL')
  have hpw : ∀ b g, OPhys (lawsb) (PFB)
      (RecordDatum.otwist (lawsb) g (cellHostWirePass Y N R' X (Eb) hK hO K Pp b)) := fun b =>
    tw (obimod_bendDatum N R' X (Eb) (obimod_cellHostWirePass Y N R' X (Eb) hK hO K Pp b (hN b)))
      (uRealized_cellHostWirePass_bend Y N R' X Np E hK hO K Pp b)
  have key := RecordDatum.WireCell.ofOrbit_physVacua Cl O A (cellHostE Y N R' X (Eb) hK hO K)
    (cellHostMul Y N R' X (Eb) hK hO K) (cellHostUnit Y N R' X (Eb) hK hO K)
    (cellWirePass₀ Y N R' X (Eb) hK hO K Pp UL) (cellWireCross₀ Y N R' X (Eb) hK hO K Pp UL)
    c₀ s₀ Inc z dB root slotInc slotGroup
    (obimod_bendDatum N R' X (Eb) (obimod_cellHostE Y N R' X (Eb) hK hO K hNe))
    (obimod_bendDatum N R' X (Eb) (obimod_cellHostMul Y N R' X (Eb) hK hO K hNm))
    (obimod_bendDatum N R' X (Eb) (obimod_cellHostUnit Y N R' X (Eb) hK hO K hNu))
    (obimod_cellWirePass₀ Y N R' X (Eb) hK hO K Pp UL hN hper h₁ h₂ hUL)
    (obimod_cellWireCross₀ Y N R' X (Eb) hK hO K Pp UL hN hper h₁ h₂ hUL hNe) hcd
    hQs z_central z_star z_idem z_letter root_spec hstabm hstabc hstabs slot_z inc_surj
    (tw (obimod_bendDatum N R' X (Eb) (obimod_cellHostE Y N R' X (Eb) hK hO K hNe))
      (uRealized_cellHostE_bend Y N R' X Np E hK hO K))
    (tw (obimod_bendDatum N R' X (Eb) (obimod_cellHostMul Y N R' X (Eb) hK hO K hNm))
      (uRealized_cellHostMul_bend Y N R' X Np E hK hO K))
    (tw (obimod_bendDatum N R' X (Eb) (obimod_cellHostUnit Y N R' X (Eb) hK hO K hNu))
      (uRealized_cellHostUnit_bend Y N R' X Np E hK hO K))
    (fun g c => ResolvedChargedData.ophys_otwist_bendWirePass R' X (Eb) UL Cl (hpw false) (hpw true) hφ0 hφ1 g c)
    (fun g i => tw (hcd i).obimod_c (hc₀ i) g) hz
  exact key

set_option maxHeartbeats 200000

end RNatCell

end SymPlGH.Evaluation.Odd.Record
