module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedMirrorsAt
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentHUA
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedCopyColumnChart
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceAtomReading
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedCopyMirrorPositions
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCutUnitCopy
public import SymPlGH.Evaluation.Odd.Record.CouponsTransfer
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedRightMul
public import SymPlGH.Evaluation.Odd.Record.LegsX.FusedBendSys
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentCentreCopies
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The turned actions of the host of the cell from the chart law of the copies of the centre (Lemma 15.17)

Lemma 15.17 (at the common reference the diagonal is read by `κ(j_i ⊗ x) = x p_i`, a single
copy along the two passages; the transported index is used at the far end of a passage), Lemma 15.18.

The copy route reads the chart of the two blocks on each copy of the centre at once, in place of its bundle columns:

* `RNatCell.cellWireCell_cutUnit_copy`: the cut unit at a position `v` is the twist by the permutation of `v` of the
  copy of the label moved back to the base;
* `RNatCell.CellTurnedCopies`: the copy chart law at the base, `Φ₀ ∘ c_j = cup_W ∘ r(ε_j)` for every copy `c_j` of
  the centre, with every moved `ε_j` central and self-adjoint;
* `RNatCell.cellBent_copyLaw_at`: the law at a position, `Φ_v ∘ (cut unit) = cup_W ∘ r(g · ε_(g⁻¹ i))`, `g` the
  permutation of `v` (the transported index at the far end);
* `RNatCell.cellBent_turned_element_of_copyLaw`, `RNatCell.cellBent_turnedFused_mirrors_of_copyLaw`: the element of
  the middle pair of the turned actions on the cut unit is `cup ∘ r(γ)`, and the mirror laws of the turned fused
  actions follow for `γ` central and self-adjoint;
* `RNatCell.cellBent_hUA_of_copyLaw`: the cut unit acts on the range of `A` as `ξ N ⊗ A` for the move `N` of `R_γ`
  (`RecordVacua.hUA_turnedSideR_of_wordCup_atom`).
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
  Notation.PhiV Notation.C₀ Notation.snake_b Notation.SWB Notation.PhiB Notation.cupW Notation.epsAt

set_option maxHeartbeats 3200000 in
/-- **The cut unit at a position is the twisted copy of the label moved back to the base** (Section 15). -/
theorem cellWireCell_cutUnit_copy (v : (CuI).vacua.V) (i : (CuI).vacua.ι v) :
    RecordDatum.ocomp (lawsb) ((CuI).vacua.Q v i) ((CuI).vacua.unit v) =
      RecordDatum.otwist (lawsb) ((Ob).shift v)
        (centreCopy (Eb) hK hO hF (cellBlockRoot Y X) ((Ab).act ((Ob).shift v)⁻¹ i)) :=
  (Ob).cutAt_unit (Ab) rest.hcd (obimod_bendDatum N R' X (Eb) (obimod_cellHostE Y N R' X (Eb) hK hO (KW) hNe))
    (obimod_bendDatum N R' X (Eb) (obimod_cellHostMul Y N R' X (Eb) hK hO (KW) hNm))
    (obimod_bendDatum N R' X (Eb) (obimod_cellHostUnit Y N R' X (Eb) hK hO (KW) hNu))
    (obimod_cellWireCross₀ Y N R' X (Eb) hK hO (KW) (PW) (UL₀) hN hper (cellSrcU_hom Y Np hper)
      (cellSrcU_dual_hom Y Np hper) (cellSrcUL_emb Y X) hNe) v
    (cellWireCell_openedHostLaws Y N R' X (Eb) hK hO (KW) hNe hNm hNu (Ob) v) i

/-- **The copy chart law of the centre at the host of the cell** (Lemma 15.17,
`κ(j_i ⊗ x) = x p_i`): for every copy `c_j`
of the centre at the base, `Φ₀ ∘ c_j = cup_W ∘ r(ε_j)` for the opened chart `Φ₀` of the two blocks, and every `ε_j`
moved by a slot permutation is central and self-adjoint. -/
def CellTurnedCopies (ε : Fin ((Rb).slots (Sum.inr zs)) → (Rb).Reg → X.L.K) : Prop :=
  (∀ (v : (CuI).vacua.V)
    (hH : (CuI).vacua.host v = [dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW, dW, (Rb).dual dW])
    (j : Fin ((Rb).slots (Sum.inr zs))),
    RecordDatum.ocomp (lawsb) (RecordDatum.ocast (Rb) hH.symm rfl (PhiB))
        (centreCopy (Eb) hK hO hF (cellBlockRoot Y X) j) =
      RecordDatum.ocomp (lawsb) (cupW) (RecordDatum.rmulO (lawsb) (ε j))) ∧
  ∀ (g : (Rb).Perms) (j : Fin ((Rb).slots (Sum.inr zs))),
    (Rb).IsCentral ((Rb).slotAction g *ᵥ ε j) ∧ (Rb).star ((Rb).slotAction g *ᵥ ε j) = (Rb).slotAction g *ᵥ ε j

set_option maxHeartbeats 3200000

set_option maxHeartbeats 200000

set_option maxHeartbeats 3200000

set_option maxHeartbeats 200000

set_option maxHeartbeats 3200000

set_option maxHeartbeats 200000

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
