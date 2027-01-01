module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellRootLandParts
public import SymPlGH.Evaluation.Odd.Record.PlaceCutPinnedBridge
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreCopyCup
public import SymPlGH.Evaluation.Odd.Record.BendSlotActionAlpha
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostDBPos
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The pinned place cut of a block is the place cut of its moved slot (Lemma 15.17)

Lemmas 13.27 and 15.17.

At the vacuum `v` and the block `k`, with the slot twists `α_g`, `α_(g⁻¹)` of `g = shift v`, the weights
`root · cup` of the copy of the centre (`emb_centreCopy_weight`), the right multiplications by the images of the
points at the slot `j = g⁻¹ k` (`cellBent_centreRight`) and the slices `root⁻¹ B`, the pinned place cut is the place
cut of the moved slot `x = g j`, read along the matching `e` of the pair word on which the slices of the action are
`B_c ⊗ 1` (`RNatCell.cellBent_pinnedPlaceCut_moved`, through `pinnedPlaceCut_eq_placeCut`): the premise `hDsub` of the
landing of each label, at the codes opened at the cell.
-/

@[expose] public section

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
open scoped Kronecker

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
  Notation.PhiV Notation.C₀ Notation.snake_b Notation.SWB Notation.cupW Notation.Ib Notation.yE_RCo
  Notation.TLo Notation.CopyCoords Notation.VCo Notation.LX Notation.HB Notation.wT Notation.PbS Notation.jk Notation.Fs
  Notation.Bc Notation.Cc Notation.αv_βv_etc Notation.HU Notation.Qv_2 Notation.Y2_Y12

set_option maxHeartbeats 4000000 in
/-- **The pinned place cut of a block is the place cut of its moved slot** (Lemmas 13.27 and 15.17): for the opened new
codes, a place action `ρ` of the code of the centre whose slices are `B_c ⊗ 1` along `e`, and the slot `x` to which
`g = shift v` moves the slot `jk` of the block, the pinned place cut with the slices `root⁻¹ B` is the place cut at `x`
read along `e`. -/
theorem cellBent_pinnedPlaceCut_moved {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt}
    (hNo : N = openedNewCodes Dt L) (v : (CuI).vacua.V) (k : (CuI).vacua.ι v) {W : Type} [Fintype W]
    [DecidableEq W] {ρ : Matrix W ((N.family.code (Sum.inr zs)).H × W) ℂ}
    (hρ : (N.family.code (Sum.inr zs)).PlaceAction ρ) (e : Y12 ≃ W)
    (B : (N.family.code (Sum.inr zs)).H →
      Matrix (WordIdx (Rb).letterDim [dW]) (WordIdx (Rb).letterDim [dW]) ℂ)
    (hB : ∀ c, (placeSlice ρ c).submatrix e e = B c ⊗ₖ (1 : Matrix (Y2) (Y2) ℂ))
    (x : Fin (X.base.slots (Sum.inr zs))) (hx : (Ob).shift v (Sum.inr zs) (jk) = x) :
    pinnedPlaceCut (Y₂ := Y2) αv βv (wv) (Rrv)
        (fun h => (X.L.complexEmbedding (cellBlockRoot Y X))⁻¹ •
          B (cast (centreH_eq Y N (zWordCode Y) zs hZ).symm h)) =
      (SymPlGH.Even.Record.actionReader X.mB (R'.copyImage (Sum.inr zs) x) fun h => (placeSlice ρ h)ᴴ).submatrix
        (Equiv.prodCongr (Equiv.refl _) e)
        (Equiv.prodCongr (Equiv.refl _) e) := by
  subst hNo
  let N := openedNewCodes Dt L
  have ht : X.L.complexEmbedding (cellBlockRoot Y X) ≠ 0 := by
    rw [cellBlockRoot_spec Y X]
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hostDB_pos Y))).ne'
  have hα := ResolvedChargedData.bendWire_slotAction_map_eq_αB X (Eb) ((Ob).shift v)
  have hβ := ResolvedChargedData.bendWire_slotAction_map_eq_αB X (Eb) ((Ob).shift v)⁻¹
  have hw := fun p : (zWordCode Y).codeR.H × (zWordCode Y).codeR.H =>
    emb_centreCopy_weight Y (openedNewCodes Dt L) R' (zWordCode Y) zs hZ X hF (cellBlockRoot Y X) p.1 p.2
  have hR := fun h => cellBent_centreRight Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest v k h
  exact ResolvedChargedData.pinnedPlaceCut_eq_placeCut X hρ e B hB ((Ob).shift v) (jk) x hx _ ht
    (Equiv.cast (centreH_eq Y (openedNewCodes Dt L) (zWordCode Y) zs hZ).symm) _ _ (wv) (Rrv) _ hα hβ hw hR
    (fun h => rfl)

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
