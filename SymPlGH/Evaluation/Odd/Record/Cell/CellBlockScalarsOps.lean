module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPieceAtomOps
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedCopyOpProj
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedCopyOpExt
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentTurnedRealized
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentInputsBlockPasses
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedScaleReal
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostUnitRecord
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPlaceSurvivingBlocks
public import SymPlGH.Evaluation.Odd.Record.ReadingAtomPred
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBlockScalarsElement
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostSideMirror
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedMirrorsInstDefs
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.KernelParts
public import SymPlGH.Util.AppUnchecked
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The block scalars of the host of the cell from the operators of the cut copies (Lemma 15.17)

Lemma 15.17 (at the common reference the diagonal is read by `κ(j_i ⊗ x) = x p_i`,
the right action of the vacuum block through the host product), Lemma 15.16.

The opened chart takes the cut unit of the block `i` at `v` to an element `y_i` of the middle pair `[Wᵛ, W]`. The
turned actions of the host beside the cut unit are `ξ` times the operators of `y_i` on `W` and on `Wᵛ`
(`RNatCell.cellBent_turnedSide_values_of_element`); no reference multiplication on the letter is involved.
`RNatCell.CopyMemberOps`: at a live slot piece cut by `c₀`, these operators (the left one extended by the identity of
`Wᵛ`, the right one carried through `W`) act on the nonzero range `(L_(c₀) ⊗ (A ⊗ B)) Θ` of the cut reader `Θ` of the
piece by scalars of the field, compose there as the blocks and sum to `1` there. The block laws give the composition
and the sum (`RNatCell.copyMemberOps_of_laws`, `RNatCell.copyMemberOps_of_landing`), and a range fixed by the
operators of one block gives all of it (`RNatCell.copyMemberOps_of_land`). Then the blocks act on the piece as
scalars forming a partition of `1`
(`RNatCell.cellBentInputs_blockScalars_of_ops`). With the elements fixed by the star (`RNatCell.CellTurnedStar`), the
turned actions satisfy the mirror laws (`RNatCell.cellBentInputs_turnedMirrors_of_star`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Kronecker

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
  Notation.PhiV Notation.C₀ Notation.snake_b Notation.SWB Notation.cupW



set_option hygiene false in
local notation "c₀R" => fun j : Fin ((Rb).slots (Sum.inr zs)) =>
  centreCopy (Eb) hK hO hF (cellBlockRoot Y X) j

set_option hygiene false in
local notation "s₀R" => fun j : Fin ((Rb).slots (Sum.inr zs)) =>
  (rH) • centreSupp (Eb) hK hO hF (cellBlockRoot Y X) j (hostDB Y)

set_option hygiene false in
local notation "CuR" => (cellWireCell Y N R' X (Eb) hK hO (KW) hNe hNm hNu (Ob) (Ab) (p₀) (X₀) (c₀R) (s₀R) Unit
  (Rb).unitIncZ (hostDB Y) (cellBlockRoot Y X) (Rb).unitSlotInc ⊤
  (obimod_cellWirePass₀ Y N R' X (Eb) hK hO (KW) (PW) (UL₀) hN hper (cellSrcU_hom Y Np hper)
    (cellSrcU_dual_hom Y Np hper) (cellSrcUL_emb Y X))
  (obimod_cellWireCross₀ Y N R' X (Eb) hK hO (KW) (PW) (UL₀) hN hper (cellSrcU_hom Y Np hper)
    (cellSrcU_dual_hom Y Np hper) (cellSrcUL_emb Y X) hNe) rest.hcd rest.hQs
  (RecordDatum.unitIncZ_central (lawsb)) (RecordDatum.unitIncZ_star (lawsb)) (RecordDatum.unitIncZ_idem (lawsb))
  (RecordDatum.unitIncZ_letter (lawsb)) (cellBlockRoot_spec Y X) (bent_hstabm Y N R' (KW) X (Eb) hK hO)
  (bent_hstabc Y N R' (zWordCode Y) zs hZ X (Eb) hK hO hF (cellBlockRoot Y X))
  (bent_hstabs_host Y Np R' X E hK hO (zWordCode Y) zs hZ hF)
  (RecordDatum.slotAction_unitIncZ (lawsb) ⊤) (RecordDatum.unitSlotInc_surj (R := Rb) ⊤))

set_option hygiene false in
local notation "dWR" => (RecordDatum.wireDual (R := X.fusedDatum (Eb)) : Fin (Rb).letters)

set_option hygiene false in
local notation "BBR" => (cellBentInputsBP Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest)

set_option hygiene false in
local notation "PhiR" => (RecordDatum.ocomp (lawsb) (RecordDatum.pairMidO (lawsb) dWR (BBR).hdd)
  (RecordDatum.ocomp (lawsb) (RecordDatum.otensor (lawsb) ((BBR).chart v false) ((BBR).chart v true))
    ((Ob).mapAt (lawsb) (cellCross Y N R' X (Eb) hK hO true false) v)))

set_option hygiene false in
local notation "yER" k:max => (RecordDatum.ocomp (lawsb) (RecordDatum.ocast (Rb) hH.symm rfl (PhiR))
  (RecordDatum.ocomp (lawsb) ((CuR).vacua.Q v k) ((CuR).vacua.unit v)))

variable {vsel : ((X.bendWireDatum E false).Reg → X.L.K) →
  Fin (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum.slotMatePieces → (Ob).V}

open scoped Notation.BI_2 Notation.Ib Notation.yE_RCo Notation.TLo

set_option hygiene false in
local notation "FtV" => (inferInstanceAs (Fintype (Fin ((Rb).slots (Sum.inr zs)))) : Fintype ((CuI).vacua.ι v))

open scoped Notation.CopyCoords

set_option hygiene false in
local notation "VCo" => ((Matrix.kroneckerMap (· * ·) ((Rb).leftMulC c₀) ((Matrix.kroneckerMap (· * ·) A Bm)))) * Θo

open scoped Notation.LX

set_option maxHeartbeats 8000000

/-- The scalar action of `[k = k₀]`, the idempotence, orthogonality and completeness of a family of operators on `V`
pass to a pointwise equal family. -/
theorem copyOps_scalarLaws_congr {ι n m : Type} [Fintype ι] [DecidableEq ι] [Fintype n] {M M' : ι → Matrix n n ℂ}
    {V : Matrix n m ℂ} {k₀ : ι} (h : ∀ k, M k = M' k)
    (hL : (∀ k, M k * V = (if k = k₀ then (1 : ℂ) else 0) • V) ∧ (∀ k, M k * (M k * V) = M k * V) ∧
      (∀ i k, i ≠ k → M i * (M k * V) = 0) ∧ ∑ k, M k * V = V) :
    (∀ k, M' k * V = (if k = k₀ then (1 : ℂ) else 0) • V) ∧ (∀ k, M' k * (M' k * V) = M' k * V) ∧
      (∀ i k, i ≠ k → M' i * (M' k * V) = 0) ∧ ∑ k, M' k * V = V := by
  obtain rfl : M = M' := funext h
  exact hL

without_info_trees
include Np hN hper hNe hNm hNu rest in
/-- **The operator data of a live slot piece** (Lemmas 15.16 and 15.17): with `T_k = ξ a(1 ⊗ y_k)` and the carried
`D_k = ξ a'(y_k ⊗ 1)` for the elements `y_k` of the cut units at `v`, the copy `(L_(c₀) ⊗ (A ⊗ B)) Θ` (the range of
the cut reader `Θ` of the piece) is nonzero, and on it the operators (`T_k` extended by the identity of `Wᵛ`) act by
scalars of the field, are idempotent and pairwise orthogonal there, and sum to `1` there. -/
def CopyMemberOps (c₀ : (Rb).Reg → X.L.K)
    (A : Matrix (WordIdx (Rb).letterDim [dW]) (WordIdx (Rb).letterDim [dW]) ℂ)
    (Bm : Matrix (WordIdx (Rb).letterDim [(Rb).dual dW])
      (WordIdx (Rb).letterDim [(Rb).dual dW]) ℂ) (Θo : CopyCoords) (v : (CuI).vacua.V)
    (hH : (CuI).vacua.host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW]) : Prop :=
  letI : Fintype ((CuI).vacua.ι v) := FtV
  ∃ σ σ' : (CuI).vacua.ι v → X.L.K, VCo ≠ 0 ∧
    (∀ k, (LX (TLo k)) * VCo = X.L.complexEmbedding (σ k) • VCo) ∧
    (∀ k, (LX (TLo k)) * ((LX (TLo k)) * VCo) = (LX (TLo k)) * VCo) ∧
    (∀ i k, i ≠ k → (LX (TLo i)) * ((LX (TLo k)) * VCo) = 0) ∧
    ∑ k, (LX (TLo k)) * VCo = VCo ∧
    (∀ k, (RCo k) * VCo = X.L.complexEmbedding (σ' k) • VCo) ∧
    (∀ k, (RCo k) * ((RCo k) * VCo) = (RCo k) * VCo) ∧
    (∀ i k, i ≠ k → (RCo i) * ((RCo k) * VCo) = 0) ∧
    ∑ k, (RCo k) * VCo = VCo

set_option maxHeartbeats 200000

set_option maxHeartbeats 8000000
without_info_trees
/-- **The blocks of the host of the cell act as scalars forming a partition of `1` at every member of a family of
central elements, from the operators of the cut copies** (Lemmas 15.16 and 15.17): at the vacua `vS` and with the
operator data of every live slot piece cut by a member. -/
theorem cellBentInputs_blockScalars_of_ops_at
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
    (hNB : ∀ b x, CellNatural Y N R' X (Eb) (blockPassMap Y b x)) (hNC : ∀ b, CellNatural Y N R' X (Eb) (cellChart Y b))
    (hNS : ∀ b, CellNatural Y N R' X (Eb) (𝟙 (StrandY b).obj))
    (hNX : ∀ x b, CellNatural Y N R' X (Eb) ((StrandY x).pass (blockWord Y b)))
    (At : ((Rb).Reg → X.L.K) → Prop) (hcen : ∀ c, At c → (Rb).IsCentral c)
    (vS : ((Rb).Reg → X.L.K) → Fin (Ib).datum.slotMatePieces → (CuI).vacua.V)
    (hM : ∀ c₀, At c₀ →
      ∀ (b : Fin (Ib).datum.letters) (j : Fin ((Ib).datum.readerCount b)),
        RecordDatum.ocut (Rb) c₀ ((BI).rdW ((Ib).datum.smPieceAt b (some j))) ≠ 0 →
        CopyMemberOps Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest c₀
          ((BI).cellPieceA ((Ib).datum.smPieceAt b (some j))) ((BI).cellPieceB ((Ib).datum.smPieceAt b (some j)))
          (cellReaderCoords (X := X) (E := E) ((Ib).datum.smPieceAt b (some j)))
          (vS c₀ ((Ib).datum.smPieceAt b (some j))) rfl) :
    (BI).BlockScalars At vS (BI).turnedTL (BI).turnedTR := by
  intro c₀ hc b j ha
  have hM' := hM c₀ hc b j ha
  cases hM' with | intro σ h₁ =>
  cases h₁ with | intro σ' h₂ =>
  cases h₂ with | intro hV h₃ =>
  cases h₃ with | intro hTL h₄ =>
  cases h₄ with | intro hidL h₅ =>
  cases h₅ with | intro horL h₆ =>
  cases h₆ with | intro hsL h₇ =>
  cases h₇ with | intro hTR h₈ =>
  cases h₈ with | intro hidR h₉ =>
  cases h₉ with | intro horR hsR =>
  have hcC : (Rb).IsCentral c₀ := hcen c₀ hc
  let v : (CuI).vacua.V := vS c₀ ((Ib).datum.smPieceAt b (some j))
  have hH : (CuI).vacua.host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW] := by
    kernel_refl
  have hpivN : (Rn).PivotalBends' := X.adjoinWireDatum_pivotalBends' (Eb) false
  let sb : (Rb).Snake := snake_b
  have hl := X.bendWirePair_laws R' (Eb) sb hpivN (by kernel_refl)
  have hX : (CuI).vacua.RecordLaws := kcast% (RecordDatum.WireCell.record_laws (CellBentData.laws (BI)))
  have hv := fun k => cellBent_turnedSide_values_of_element Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest hX
    hNB hNC hNS hNX (cupWire_actual Y) hpivN (X.bendWirePairW R' (Eb) sb) hl.1 v k hH (cellTurnedScale Y X)
  kernel_exact (BI).turnedBlockScalars_of_ops (c₀ := c₀) (kcast% hcC) ((Ib).datum.smPieceAt b (some j)) (kcast% v)
    (kcast% hV) (kcast% (fun k : (CuI).vacua.ι v => TLo k)) (kcast% (fun k => (hv k).1)) (kcast% σ) (kcast% hTL)
    (kcast% hidL) (kcast% horL) (kcast% hsL)
    (kcast% (fun k : (CuI).vacua.ι v => X.L.complexEmbedding (cellTurnedScale Y X) • (Rb).unitValC (lawsb)
      (RecordDatum.ocomp (lawsb) (RecordDatum.leftActDv (lawsb) dW (BB).hdd)
        (RecordDatum.otensor (lawsb) (yE k) (RecordDatum.oid (lawsb) [(Rb).dual dW])))))
    (kcast% (fun k => (hv k).2)) (kcast% σ') (kcast% hTR) (kcast% hidR) (kcast% horR) (kcast% hsR)

set_option maxHeartbeats 200000

set_option maxHeartbeats 8000000
without_info_trees


set_option maxHeartbeats 200000

set_option maxHeartbeats 8000000

set_option maxHeartbeats 200000

set_option maxHeartbeats 8000000

set_option maxHeartbeats 8000000

include Np hN hper hNe hNm hNu rest in
/-- **A landing pair of blocks on the copy of the range of the cut reader of a live slot piece** (Lemma 15.17): a
block `k` whose left turned operator `T_k` (extended by the identity of `Wᵛ`) and a
block `k'` whose carried right turned operator `D_(k')` fix `(L_(c₀) ⊗ (A ⊗ B)) Θ`; on an off-diagonal piece the right
label is the transport of the left one. -/
def CopyMemberLandPair (c₀ : (Rb).Reg → X.L.K)
    (A : Matrix (WordIdx (Rb).letterDim [dW]) (WordIdx (Rb).letterDim [dW]) ℂ)
    (Bm : Matrix (WordIdx (Rb).letterDim [(Rb).dual dW])
      (WordIdx (Rb).letterDim [(Rb).dual dW]) ℂ) (Θo : CopyCoords) (v : (CuI).vacua.V)
    (hH : (CuI).vacua.host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW]) : Prop :=
  ∃ k k' : (CuI).vacua.ι v, (LX (TLo k)) * VCo = VCo ∧ (RCo k') * VCo = VCo

/-- **The operator data of a live slot piece from a landing pair of blocks** (Lemma 15.17): if the
actions of the cut units through the scaled turned actions compose as the blocks on `W` and on `Wᵛ`,
the left operator of the block `k₀` and the right operator of the block `k₀'` fix the range of the cut reader, the
left operators act on it by `[k = k₀]` and the right ones by `[k = k₀']`, and `CopyMemberOps` holds. -/
theorem copyMemberOps_of_landPair (hX : (CuI).vacua.RecordLaws)
    (hNB : ∀ b x, CellNatural Y N R' X (Eb) (blockPassMap Y b x)) (hNC : ∀ b, CellNatural Y N R' X (Eb) (cellChart Y b))
    (hNS : ∀ b, CellNatural Y N R' X (Eb) (𝟙 (StrandY b).obj))
    (hNX : ∀ x b, CellNatural Y N R' X (Eb) ((StrandY x).pass (blockWord Y b)))
    (hcup : cupWire Y ∈ (EActY).actual) (hpiv : (Rn).PivotalBends')
    (Pr : ExactPairing (⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb)) ⟨[dW]⟩)
    (hε : Pr.evaluation' = RecordDatum.wordRd (lawsb) (RecordDatum.capDual (lawsb) dW (BB).hdd))
    (c₀ : (Rb).Reg → X.L.K)
    (A : Matrix (WordIdx (Rb).letterDim [dW]) (WordIdx (Rb).letterDim [dW]) ℂ)
    (Bm : Matrix (WordIdx (Rb).letterDim [(Rb).dual dW])
      (WordIdx (Rb).letterDim [(Rb).dual dW]) ℂ) (Θo : CopyCoords)
    (v : (CuI).vacua.V) [DecidableEq ((CuI).vacua.ι v)]
    (hH : (CuI).vacua.host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW])
    (hV : VCo ≠ 0)
    (hblkL : ∀ i k,
      copyStateAct (RecordDatum.wordRd (lawsb) (cellTurnedScale Y X • (CuI).vacua.turnedSideRU (BB) v hH))
          ((CuI).vacua.rU v ≫ (CuI).vacua.rQ v i) ≫
        copyStateAct (RecordDatum.wordRd (lawsb) (cellTurnedScale Y X • (CuI).vacua.turnedSideRU (BB) v hH))
          ((CuI).vacua.rU v ≫ (CuI).vacua.rQ v k) =
      if i = k then copyStateAct (RecordDatum.wordRd (lawsb) (cellTurnedScale Y X • (CuI).vacua.turnedSideRU (BB) v hH))
          ((CuI).vacua.rU v ≫ (CuI).vacua.rQ v i) else 0)
    (hblkR : ∀ i k,
      ((ρ_ (⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb))).inv ≫
          ((⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb)) ◁ ((CuI).vacua.rU v ≫ (CuI).vacua.rQ v i)) ≫
          RecordDatum.wordRd (lawsb) (cellTurnedScale Y X • (CuI).vacua.turnedSideLU (BB) v hH)) ≫
        ((ρ_ (⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb))).inv ≫
          ((⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb)) ◁ ((CuI).vacua.rU v ≫ (CuI).vacua.rQ v k)) ≫
          RecordDatum.wordRd (lawsb) (cellTurnedScale Y X • (CuI).vacua.turnedSideLU (BB) v hH)) =
      if i = k then (ρ_ (⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb))).inv ≫
          ((⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb)) ◁ ((CuI).vacua.rU v ≫ (CuI).vacua.rQ v i)) ≫
          RecordDatum.wordRd (lawsb) (cellTurnedScale Y X • (CuI).vacua.turnedSideLU (BB) v hH) else 0)
    (k₀ : (CuI).vacua.ι v) (hlandL : (LX (TLo k₀)) * VCo = VCo)
    (k₀' : (CuI).vacua.ι v) (hlandR : (RCo k₀') * VCo = VCo) :
    CopyMemberOps Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest c₀ A Bm Θo v hH := by
  letI : Fintype ((CuI).vacua.ι v) := FtV
  have hBo : (BB).Obimod := by
    kernel_exact cellBentInputsBP_obimod Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest hNB hNC
  have hv := fun k => cellBent_turnedSide_values_of_element Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest hX
    hNB hNC hNS hNX hcup hpiv Pr hε v k hH (cellTurnedScale Y X)
  rw [← (hv k₀).1] at hlandL
  rw [← (hv k₀').2] at hlandR
  have hL := RecordDatum.RecordVacua.turnedSideR_extScalarLaws hX hBo (cellTurnedScale Y X) v hH
    ((CuI).vacua.obimod_unit v) (fun k => (CuI).vacua.obimod_Q v k) hblkL VCo k₀ hlandL
  have hR := RecordDatum.RecordVacua.turnedSideL_scalarLaws hX hBo (cellTurnedScale Y X) v hH
    ((CuI).vacua.obimod_unit v) (fun k => (CuI).vacua.obimod_Q v k) hblkR VCo k₀' hlandR
  have hL' := copyOps_scalarLaws_congr
    (fun k => congrArg (leftExtOp (WordIdx (Rb).letterDim [(Rb).dual dW])) (hv k).1) hL
  have hR' := copyOps_scalarLaws_congr
    (fun k => congrArg (RecordDatum.rightCutOp ((Rb).wordPassC (lawsb) [dW])) (hv k).2) hR
  obtain ⟨l0, l1, l2, l3⟩ := hL'
  obtain ⟨r0, r1, r2, r3⟩ := hR'
  have hσ : ∀ k k₁ : (CuI).vacua.ι v,
      X.L.complexEmbedding (if k = k₁ then (1 : X.L.K) else 0) = if k = k₁ then (1 : ℂ) else 0 :=
    fun k k₁ => by split_ifs <;> simp
  refine ⟨fun k => if k = k₀ then 1 else 0, fun k => if k = k₀' then 1 else 0, hV, fun k => ?_, l1, l2, l3,
    fun k => ?_, r1, r2, r3⟩
  · rw [hσ]; exact l0 k
  · rw [hσ]; exact r0 k


set_option maxHeartbeats 8000000

without_info_trees
include Np hN hper hNe hNm hNu rest in
/-- **The elements of the cut units are fixed by the star** (Lemmas 15.17 and 15.18): at every vacuum `v` and block
`i`, the right action of the opened chart `y_i` of the cut unit is fixed by the star of the middle pair. -/
def CellTurnedStar : Prop :=
  ∀ (v : (CuR).vacua.V)
    (hH : (CuR).vacua.host v = [dWR, (Rb).dual dWR, dWR, (Rb).dual dWR, dWR, (Rb).dual dWR, dWR, (Rb).dual dWR])
    (i : (CuR).vacua.ι v),
    @elementActRStar _ _ _ _ _ (RecordDatum.wordDagger (lawsb)) (⟨[(Rb).dual dWR]⟩ : RecordDatum.WordCat (lawsb))
        ⟨[dWR]⟩ (X.bendWirePairW R' (Eb) (snake_b)) (RecordDatum.wordRd (lawsb) (yER i)) =
      @elementActR _ _ _ (⟨[(Rb).dual dWR]⟩ : RecordDatum.WordCat (lawsb)) ⟨[dWR]⟩ (X.bendWirePairW R' (Eb) (snake_b))
        (RecordDatum.wordRd (lawsb) (yER i))

without_info_trees
/-- **The mirror laws of the turned actions of the host of the cell from the star of the elements of the cut units**
(Lemmas 15.17 and 15.18, `RecordVacua.turnedFused_mirrors`). -/
theorem cellBentInputs_turnedMirrors_of_star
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
    (hNB : ∀ b x, CellNatural Y N R' X (Eb) (blockPassMap Y b x)) (hNC : ∀ b, CellNatural Y N R' X (Eb) (cellChart Y b))
    (hNS : ∀ b, CellNatural Y N R' X (Eb) (𝟙 (StrandY b).obj))
    (hNX : ∀ x b, CellNatural Y N R' X (Eb) ((StrandY x).pass (blockWord Y b)))
    (hstar : CellTurnedStar Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest) :
    (BI).TurnedMirrors := by
  refine CellBentData.turnedMirrors_of_self _ (fun v₀ i₀ => ?_)
  let v : (CuI).vacua.V := kcast% v₀
  let i : (CuI).vacua.ι v := kcast% i₀
  have hH : (CuI).vacua.host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW] := by
    kernel_refl
  let vR : (CuR).vacua.V := kcast% v₀
  let iR : (CuR).vacua.ι vR := kcast% i₀
  have hHR : (CuR).vacua.host vR =
      [dWR, (Rb).dual dWR, dWR, (Rb).dual dWR, dWR, (Rb).dual dWR, dWR, (Rb).dual dWR] := by
    kernel_refl
  have hs := app_unchecked% hstar vR hHR iR
  have hpivN : (Rn).PivotalBends' := X.adjoinWireDatum_pivotalBends' (Eb) false
  let sb : (Rb).Snake := snake_b
  have hl := X.bendWirePair_laws R' (Eb) sb hpivN (by kernel_refl)
  have hX : (CuI).vacua.RecordLaws := kcast% (RecordDatum.WireCell.record_laws (CellBentData.laws (BI)))
  have hBo : (BB).Obimod := by
    kernel_exact cellBentInputsBP_obimod Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest hNB hNC
  obtain ⟨hR, hL⟩ := cellBent_turned_element Y Np R' X E hK hO hN hper hNe hNm hNu zs hZ hF rest hX hNB hNC hNS hNX
    (cupWire_actual Y) hpivN (X.bendWirePairW R' (Eb) sb) hl.1 v i hH
  have hm := RecordDatum.RecordVacua.turnedFused_mirrors hX hBo (cellTurnedScale Y X) v i hH
    (X.bendWirePairW R' (Eb) sb) (X.bendWirePairD R' (Eb) sb) hl.2.1 hl.2.2.1 _ hR hL (kcast% hs)
    (cellTurnedScale_star Y X) true
    (RecordDatum.fusedSelfPairing (laws := X.bendWireDatum_laws (Eb) false) RecordDatum.wireDual
      (X.bendWirePairD R' (Eb) sb) (X.bendWirePairW R' (Eb) sb) true) (by kernel_refl)
  kernel_exact hm

set_option maxHeartbeats 200000

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
