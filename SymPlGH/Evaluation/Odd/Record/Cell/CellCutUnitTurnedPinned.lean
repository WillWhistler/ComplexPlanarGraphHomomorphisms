module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentCopyLaw
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentInputsBlockPasses
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedOrbit
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinChartBridge
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinFactorOrth
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyPinned
public import SymPlGH.Evaluation.Odd.Record.PinnedCopyAct
public import SymPlGH.Evaluation.Odd.Record.Cut.CutUnitTurnedPinned
public import SymPlGH.Evaluation.Odd.Record.LandOfPinnedCopy

public import SymPlGH.Evaluation.Odd.Record.ReaderCutLand
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The turned action of the host of the cell on the cut unit, pinned (Lemmas 15.17 and 15.18)

Lemma 15.17 (the turned action is the passage followed by the right `C`-action in the middle),
Lemma 15.17 (the copy at slot `i` is `√d_B Σ_{h,h'} (m^* η)(h, h') F(col h') ∘ r(γ_i(e_h))`),
Lemma 15.18.

`RNatCell.unitValC_cutUnit_turnedSideR_pinned`: **at the wire cell of the host of the cell, the left action of the host
on `d` after the cut of the block `k` at `v`, on the cut unit, is
`ξ Σ_((h, h'), s) α_g (R(K p_s) κ_(h, h') R(γ_j(e_h))) α_g⁻¹ ⊗ P_s (ζ_(s, h') ⊗ 1)`**, `g` the permutation of `v`,
`j = g⁻¹ · k`, `P_s` the pinned reading of the cell action `cellSideRU` of the host on `d` and `ζ_(s, h')` the
pinned columns of the centre: the uncut action at `v` is the slot twist of the realization of `cellSideRU`
(`turnedSideRU_eq_otwist`, `heq_realNat_cellSideRU_base`), the cut unit is the slot twist of the copy of the centre
(`cellWireCell_cutUnit_copy`), and the copy acts through a pinned map in pinned copy form
(`unitValC_centreCopy_pinned`, `RecordDatum.unitValC_stateActO_pinnedCopy`).

`RNatCell.cellBent_land_of_pins`: **the landing of the block `k` on a refined piece from the pins**
(Lemma 15.17): on the copy `(L_(c₀) ⊗ (A ⊗ B)) Θ`
of the reader `Θ` of a refined piece in the range of `K₀ D`, `K₀` the old-place cut and `D` the place cut of the
twisted right multiplications and the slices, the left turned operator of `k` fixes the copy when the twisted pins
select one pin on `(L_(c₀) ⊗ (A ⊗ B)) K₀`, the columns read there through `A` as the slices, and the commutations and
the idempotence of `D` hold (`land_of_pinnedCopy`, `land_of_cutRange`).
-/

@[expose] public section

noncomputable section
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
open scoped Kronecker

/-- **The pins of a pinned copy reindexed** along an equivalence of the pin types: the sum over the pins of the
Kronecker products of the pin factors and the columns, times the block factors, read through `e`. -/
theorem pinnedCopy_reindex {α β γ δ ι κ π : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ι]
    [Fintype κ] [Fintype π] (e : ι ≃ κ) (F : κ → Matrix α α ℂ) (C : π → κ → Matrix β γ ℂ)
    (B : π → Matrix (α × γ) (α × δ) ℂ) :
    (∑ p, (∑ t, F t ⊗ₖ C p t : Matrix (α × β) (α × γ) ℂ) * B p) =
      ∑ p, (∑ s, F (e s) ⊗ₖ C p (e s) : Matrix (α × β) (α × γ) ℂ) * B p :=
  Finset.sum_congr rfl fun p _ => congrArg (· * B p) (e.sum_comp (fun t => F t ⊗ₖ C p t)).symm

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
  (E : X.ExtendedReaders)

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
  Notation.HB Notation.wT Notation.PbS Notation.HU Notation.PbC Notation.jk

set_option hygiene false in
local notation "Fs" s:max => (show Matrix (Rb).Reg (Rb).Reg ℂ from
  frobRight (Cd.compMul R'.ι) ((Cfc).K * pairPinCol Y.O.res (cellPairEquiv Y s)))

open scoped Notation.Bc Notation.Cc

set_option maxHeartbeats 8000000 in
/-- **The turned action of the host of the cell on the cut unit, pinned** (Lemmas 15.17 and 15.18). -/
theorem unitValC_cutUnit_turnedSideR_pinned (hX : (CuI).vacua.RecordLaws)
    (hNB : ∀ b x, CellNatural Y N R' X (Eb) (blockPassMap Y b x)) (hNC : ∀ b, CellNatural Y N R' X (Eb) (cellChart Y b))
    (hcup : cupWire Y ∈ (EActY).actual) (hpiv : (Rn).PivotalBends') (ξ : X.L.K) (v : (CuI).vacua.V)
    (k : (CuI).vacua.ι v)
    (hH : (CuI).vacua.host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW])
    (hu : (CuI).vacua.host v ++ ([dW] : List (Fin (Rb).letters)) = cellWord Y N R' X (Eb) ((HB) ⊗ (wT)))
    (hv : [dW] = cellWord Y N R' X (Eb) (wT)) :
    (Rb).unitValC (lawsb) (RecordDatum.stateActO (lawsb)
        (RecordDatum.ocomp (lawsb) ((CuI).vacua.Q v k) ((CuI).vacua.unit v)) ((CuI).vacua.turnedSideR (BB) ξ v k hH)) =
      X.L.complexEmbedding ξ • ∑ jl : (Σ _ : (zWordCode Y).codeR.H × (zWordCode Y).codeR.H, oneSlotPt S),
        (((Rb).slotAction ((Ob).shift v)).map X.L.complexEmbedding *
            HMul.hMul (α := Matrix (Rb).Reg (Rb).Reg ℂ) (β := Matrix (Rb).Reg (Rb).Reg ℂ)
              (γ := Matrix (Rb).Reg (Rb).Reg ℂ) (Fs jl.2) (Bc jl.1) *
            ((Rb).slotAction ((Ob).shift v)⁻¹).map X.L.complexEmbedding) ⊗ₖ
          (PbC jl.2 (Cc jl.1 jl.2)) := by
  have hB := cellBentInputsBP_obimod Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest hNB hNC
  have eS := (CuI).vacua.turnedSideRU_eq_otwist (BB) (fun _ => (Ob).shift v) v hH
    (fun b => cellBlockPass Y N R' X (Eb) hK hO b true) (fun b => cellChartRec Y N R' X (Eb) hK hO b)
    (fun _ => rfl) (fun _ => rfl)
  have ec := cellWireCell_cutUnit_copy Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest v k
  have hc₀ := (rest.hcd (jk)).obimod_c
  have hp : ∀ b, (Rb).OBimod (lawsb) (cellBlockPass Y N R' X (Eb) hK hO b true) := fun b =>
    obimod_bentPassD₀ Y N R' X (Eb) hK hO b (hNB b true)
  have hch : ∀ b, (Rb).OBimod (lawsb) (cellChartRec Y N R' X (Eb) hK hO b) := fun b =>
    obimod_toBend N R' X (Eb) (obimod_realNat Y N R' X (Eb) hK hO (cellChart_actual Y b) (hNC b))
  have hR := RecordDatum.obimod_rightActD (laws := lawsb) dW (BB).hdd
  have hS₀ : (Rb).OBimod (lawsb) (RecordDatum.ocast (Rb)
      (u' := (CuI).vacua.host v ++ ([dW] : List (Fin (Rb).letters))) (by rw [hH]; rfl) rfl
      (RecordDatum.ocomp (lawsb) (RecordDatum.ocomp (lawsb) (RecordDatum.ocomp (lawsb)
        (RecordDatum.rightActD (lawsb) dW (BB).hdd)
        (RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) [dW]) (cellChartRec Y N R' X (Eb) hK hO true)))
          (cellBlockPass Y N R' X (Eb) hK hO true true))
        (RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) [dW, (Rb).dual dW, dW, (Rb).dual dW])
          (RecordDatum.ocomp (lawsb) (RecordDatum.ocomp (lawsb) (RecordDatum.rightActD (lawsb) dW (BB).hdd)
            (RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) [dW]) (cellChartRec Y N R' X (Eb) hK hO false)))
          (cellBlockPass Y N R' X (Eb) hK hO false true))) :
        (Rb).OMap ([dW, (Rb).dual dW, dW, (Rb).dual dW] ++ ([dW, (Rb).dual dW, dW, (Rb).dual dW] ++ [dW])) [dW])) :=
    RecordDatum.obimod_ocast _ _
      (RecordDatum.obimod_ocomp (RecordDatum.obimod_ocomp (RecordDatum.obimod_ocomp hR
        (RecordDatum.obimod_otensor (RecordDatum.obimod_oid (lawsb) [dW]) (hch true))) (hp true))
        (RecordDatum.obimod_otensor (RecordDatum.obimod_oid (lawsb) [dW, (Rb).dual dW, dW, (Rb).dual dW])
          (RecordDatum.obimod_ocomp (RecordDatum.obimod_ocomp hR
            (RecordDatum.obimod_otensor (RecordDatum.obimod_oid (lawsb) [dW]) (hch false))) (hp false))))
  have hheq := (RecordDatum.heq_ocast (R := Rb)
    (u' := (CuI).vacua.host v ++ ([dW] : List (Fin (Rb).letters))) (v' := [dW])
    (by rw [hH]; rfl) rfl _).trans
    (heq_realNat_cellSideRU_base Y N R' X (Eb) hK hO hcup hpiv).symm
  have hGp := RecordDatum.unitValC_kron_of_heq (lawsb) hu hv hheq _ _
    (unitValC_realNat_eq_sum_pairReadAll Y N R' X (Eb) hK hO (cellSideRU_actual Y hcup))
  have hcf : (Rb).unitValC (lawsb) (centreCopy (Eb) hK hO hF (cellBlockRoot Y X) (jk)) =
      ∑ p : (zWordCode Y).codeR.H × (zWordCode Y).codeR.H,
        (∑ s : oneSlotPt S, Fs s ⊗ₖ Cc p s :
          Matrix ((Rb).Reg × WordIdx (Rb).letterDim (((AlphY).rword (HostY).obj).map (cw)))
            ((Rb).Reg × WordIdx (Rb).letterDim []) ℂ) *
        ((Bc p) ⊗ₖ (1 : Matrix (WordIdx (Rb).letterDim []) (WordIdx (Rb).letterDim []) ℂ)) :=
    (unitValC_centreCopy_pinned Y N R' (zWordCode Y) X (Eb) hK hO hF (cellBlockRoot Y X) (jk)).trans
      (pinnedCopy_reindex (α := (Rb).Reg)
        (β := WordIdx (Rb).letterDim (((AlphY).rword (HostY).obj).map (cw)))
        (γ := WordIdx (Rb).letterDim []) (δ := WordIdx (Rb).letterDim []) (cellPairEquiv Y)
        _ _ _)
  have hU := RecordDatum.unitValC_stateActO_pinnedCopy hc₀ hS₀
    (fun s : oneSlotPt S => Fs s) (cellPinFactor_mul Y N R') _ hGp
    (fun p : (zWordCode Y).codeR.H × (zWordCode Y).codeR.H => Bc p)
    (fun (p : (zWordCode Y).codeR.H × (zWordCode Y).codeR.H) (s : oneSlotPt S) => Cc p s) hcf
  have a := RecordDatum.RecordVacua.unitValC_stateActO_cutUnit_turnedSideR hX hB ξ v k hH ((Ob).shift v) hS₀ eS hc₀
    ec _ _ hU
  exact a

open scoped Notation.αv_βv_etc Notation.Qv Notation.Y2_Y12

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
