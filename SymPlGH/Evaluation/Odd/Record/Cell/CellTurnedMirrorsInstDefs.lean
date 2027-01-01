module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedMirrorsAt
public import SymPlGH.Evaluation.Odd.Record.Cell.CellMatePairingSelf
public import SymPlGH.Evaluation.Odd.Record.Cell.CellStrandBlockNatural
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCutUnitCopy
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedScaleReal
public import SymPlGH.Evaluation.Odd.Record.ReferenceStar
public import SymPlGH.Evaluation.Odd.Record.DatumExpect
public import SymPlGH.Evaluation.Odd.Record.VerificationComponent
public import SymPlGH.Evaluation.Odd.Record.CupStates
public import SymPlGH.Evaluation.Odd.Record.PhaseMemberAlgebra
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentHUA
public import SymPlGH.Evaluation.Odd.Record.Cell.CellColumnChartBase
public import SymPlGH.Evaluation.Odd.Record.Bent.BentCellDataOwn
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostSideMirror
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostUnitRecord
public import SymPlGH.Evaluation.Odd.Record.LegsX.FusedBendSys
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The column charts of the centre and the inputs of the host of the cell from its facts (Section 15)

Lemma 15.17 (the opposite action and the right trace; the reading of the diagonal at the common reference),
Lemma 15.23.

`RNatCell.CellTurnedColumns`: the images `Γ_(h')` with the base law `Φ₀ ∘ C_(h') = cup_W ∘ r(Γ_(h'))` of the bundle
columns of the centre, and central self-adjoint scales at every slot permutation and label.
`RNatCell.CellBentInputs.ofRest`: the inputs of the data of the host of the cell (`CellBentInputs`) from the facts of
the copies of the centre, the tail and the vacuum selector.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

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

section Bent

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

variable (Y : RNatCell S C finite) {N : FrobNewCodes S} (Np : N.Placement) {Cd : N.family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders) (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
  (hδ : (Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).FusedReadersActual Cd R' X E rd)

open scoped Notation.Eb Notation.Rb_2 Notation.lawsb_2 Notation.Cfc Notation.srcD Notation.HostY Notation.LObjY
  Notation.AlphY Notation.CTY Notation.KW Notation.PW Notation.hWW Notation.eH Notation.mH Notation.uH Notation.Rn_2
  Notation.TPk Notation.W0 Notation.UL₀ Notation.p₀ Notation.X₀ Notation.c₀b Notation.rH Notation.s₀b

variable (hK : MatOverL X.L (Cfc).K) (hO : MatOverL X.L Y.O.res.ι)
  (hN : ∀ b, CellNatural Y N R' X (Eb) (cellPassMap Y (PW) b)) (hper : 1 < period)
  (hNe : CellNatural Y N R' X (Eb) (CellWordCode.eOf (KW))) (hNm : CellNatural Y N R' X (Eb) (CellWordCode.muOf (KW)))
  (hNu : CellNatural Y N R' X (Eb) (CellWordCode.uOf (KW))) (zs : N.τ) (hZ : N.G.code zs = (zWordCode Y).codeR)
  (hF : CentreCopyField Y N R' (zWordCode Y) zs hZ X) (rest : CellBentRest Y Np R' X E hK hO zs hZ hF)

open scoped Notation.Ob Notation.Ab Notation.CuI_dW Notation.ExtCY_2 Notation.EActY Notation.EDagY Notation.cw
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.Bw Notation.BB
  Notation.PhiV Notation.C₀ Notation.snake_b Notation.SWB

set_option maxHeartbeats 4000000 in
/-- **The column charts of the centre at the host of the cell** (Lemma 15.17): the
images `Γ_(h')` with the base law `Φ₀ ∘ C_(h') = cup_W ∘ r(Γ_(h'))` of the bundle columns of the centre, and, for every
slot permutation `g` and label `j`, the scale `root · ∑_{h,h'} v(h,h') g(k_(j,h)) g(Γ_(h'))` central and
self-adjoint. -/
def CellTurnedColumns (Γ₀ : (zWordCode Y).codeR.H → (Rb).Reg → X.L.K) : Prop :=
  (∀ (v : (CuI).vacua.V)
    (hH : (CuI).vacua.host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW])
    (h' : (zWordCode Y).codeR.H),
    RecordDatum.ocomp (lawsb)
      (RecordDatum.ocast (Rb) hH.symm rfl (RecordDatum.ocomp (lawsb) (RecordDatum.pairMidO (lawsb) dW (BB).hdd)
        (RecordDatum.ocomp (lawsb) (RecordDatum.otensor (lawsb) (cellChartRec Y N R' X (Eb) hK hO false)
          (cellChartRec Y N R' X (Eb) hK hO true)) (cellCross Y N R' X (Eb) hK hO true false)))) (C₀ h') =
      RecordDatum.ocomp (lawsb) (RecordDatum.ocup (lawsb) (X.cellWireLetter R' (Eb) false))
        (RecordDatum.rmulO (lawsb) (Γ₀ h'))) ∧
  ∀ (g : (Rb).Perms) (j : Fin (Fintype.card (Cd.X (Sum.inr zs)))),
    (Rb).IsCentral (cellBlockRoot Y X • ∑ h, ∑ h', (hF.vec h h').choose •
      (Rb).prod ((Rb).slotAction g *ᵥ (fun t => (hF.image j h t).choose)) ((Rb).slotAction g *ᵥ Γ₀ h')) ∧
    (Rb).star (cellBlockRoot Y X • ∑ h, ∑ h', (hF.vec h h').choose •
      (Rb).prod ((Rb).slotAction g *ᵥ (fun t => (hF.image j h t).choose)) ((Rb).slotAction g *ᵥ Γ₀ h')) =
      cellBlockRoot Y X • ∑ h, ∑ h', (hF.vec h h').choose •
        (Rb).prod ((Rb).slotAction g *ᵥ (fun t => (hF.image j h t).choose)) ((Rb).slotAction g *ᵥ Γ₀ h')

set_option maxHeartbeats 16000000

set_option maxHeartbeats 3200000 in
/-- **The inputs of the data of the host of the cell from its facts** (`CellBentInputs`): the facts of the copies of
the centre (`CellBentRest`) split into the copy cut data and the cut supports, with the two-pair identity, the passage
of the copies, the block letter actions of the wire cell with their laws, and the vacuum selector. -/
def CellBentInputs.ofRest
    (hsym : ∀ k : (Rn).Perms, ∃ g₀ : SlotPerm (S.outer.slotCount Y.O.sort),
      slotPerm Y.O.sort g₀ = FrameChain.oldSlotMove S.outer N.G N.mixed Cd Y.O ((TPk) k) ∧
      ((CTY) (wireProj Y (e := CellWordCode.eOf (KW)) ▷ (W0)) *
          kronConj (Y.O.res.α g₀) ((CTY) ((W0) ◁ wireProj Y (e := CellWordCode.eOf (KW))))) *
          kronConj (Y.O.res.α g₀) ((CTY) (wireCross Y (PW))) *
          (kronConj (Y.O.res.α g₀) ((CTY) (wireProj Y (e := CellWordCode.eOf (KW)) ▷ (W0))) *
            (CTY) ((W0) ◁ wireProj Y (e := CellWordCode.eOf (KW)))) *
            (CTY) (wireCross Y (PW)) *
            ((CTY) (wireProj Y (e := CellWordCode.eOf (KW)) ▷ (W0)) *
              kronConj (Y.O.res.α g₀) ((CTY) ((W0) ◁ wireProj Y (e := CellWordCode.eOf (KW))))) =
        (CTY) (wireProj Y (e := CellWordCode.eOf (KW)) ▷ (W0)) *
          kronConj (Y.O.res.α g₀) ((CTY) ((W0) ◁ wireProj Y (e := CellWordCode.eOf (KW)))))
    (hcpass : ∀ c, CellWireLetters N R' X (Eb) c → ∀ i, RecordDatum.ocomp (lawsb) ((p₀) c)
      (RecordDatum.otensor (lawsb) (centreCopy (Eb) hK hO hF (cellBlockRoot Y X) i)
        (RecordDatum.oid (lawsb) [c])) =
      RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) [c]) (centreCopy (Eb) hK hO hF (cellBlockRoot Y X) i))
    (hbp : (BB).Obimod) (hbpw : ∀ w, (BB).Passes w)
    (hbp_p : (BB).Phys (Np.bendWirePhysFrame R' Y.xfer Y.roots C Y.conj Y.keep X E false))
    (vsel : ((Rb).Reg → X.L.K) →
      Fin (X.fusedInputsSys (Eb).srt (Eb).rs (Eb).readerL (Eb).readerLaws).datum.slotMatePieces → (Ob).V) :
    CellBentInputs Y Np R' X E hK hO :=
  ⟨hN, hper, hNe, hNm, hNu, zs, hZ, hF, rest.hcd, rest.hQs, ⟨hsym, hcpass, BB, hbp, hbpw, hbp_p, vsel⟩⟩

set_option maxHeartbeats 200000

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
