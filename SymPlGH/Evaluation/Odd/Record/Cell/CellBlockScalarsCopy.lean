module

public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Util.KernelParts
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentCopyLaw
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedMirrorsInstDefs
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedTRColumnCharts
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedBlockScalars
public import SymPlGH.Evaluation.Odd.Record.LegsX.FusedBendSys
public import SymPlGH.Evaluation.Odd.Record.ReadingAtomPred
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The block scalars of the host of the cell from the copy chart law (Lemma 15.17)

Lemma 15.17 (at the common reference the diagonal is read by `κ(j_i ⊗ x) = x p_i`; the
transported index is used at the far end of a passage), Lemma 15.16.

`RNatCell.cellBentInputs_blockScalars_of_copies`: with the copy chart law `Φ₀ ∘ c_j = cup_W ∘ r(ε_j)`
(`CellTurnedCopies`), at every atom and live slot piece of the chosen vacuum `v` the cut unit of the block `k` charts
to `cup_W ∘ r(γ_k)`, `γ_k = g · ε_(g⁻¹ k)` for the permutation `g` of `v` (`cellBent_copyLaw_at`). When the passage
of `[dW]` carries the copy of the range of the piece at the atom to the copy of a central `z' ≠ 0`, with
`z' γ_k = t_k z'` and the family `ξ γ_k` idempotent, orthogonal and complete at `z'` (`CopyMemberLeaves`), both turned
actions read on the piece as the scalars `ξ t_k` (`cellBent_hUA_of_copyLaw`, `cellBent_turnedSideL_value_of_copyLaw`,
`CellBentData.turnedBlockScalars_of_member`): the blocks act as scalars forming a partition of `1`.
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

variable {vsel : ((X.bendWireDatum E false).Reg → X.L.K) →
  Fin (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum.slotMatePieces → (Ob).V}

open scoped Notation.BI_2 Notation.Ib

set_option hygiene false in
local notation "gamK" => fun k : Fin ((Rb).slots (Sum.inr zs)) =>
  (Rb).slotAction ((Ob).shift v) *ᵥ ε ((Ab).act ((Ob).shift v)⁻¹ k)

include Np hN hper hNe hNm hNu rest in
/-- **The member data of a live slot piece for the copy chart law** (Lemma 15.17, the checking rule): a central
`z' ≠ 0` to whose copy
the passage of `[dW]` carries the copy `L_(c₀) ⊗ A` of the range of the piece, scalars `t_k` with `z' γ_k = t_k z'`
for `γ_k = g · ε_(g⁻¹ k)` at the vacuum `v`, and the family `ξ γ_k` idempotent, orthogonal and complete at `z'`. -/
def CopyMemberLeaves (ε : Fin ((Rb).slots (Sum.inr zs)) → (Rb).Reg → X.L.K) (c₀ : (Rb).Reg → X.L.K)
    (A : Matrix (WordIdx (Rb).letterDim [dW]) (WordIdx (Rb).letterDim [dW]) ℂ)
    (v : (CuI).vacua.V) : Prop :=
  ∃ (z' : (Rb).Reg → X.L.K) (t : (CuI).vacua.ι v → X.L.K), z' ≠ 0 ∧ (Rb).IsCentral z' ∧
    ((Rb).wordPassC (lawsb) [dW]).c * ((Matrix.kroneckerMap (· * ·) ((Rb).leftMulC c₀) A)) =
      ((Matrix.kroneckerMap (· * ·) (1 : Matrix (WordIdx (Rb).letterDim [dW]) (WordIdx (Rb).letterDim [dW]) ℂ)
        ((Rb).leftMulC z'))) * ((Rb).wordPassC (lawsb) [dW]).c * ((Matrix.kroneckerMap (· * ·) (1 : Matrix (Rb).Reg
            (Rb).Reg ℂ) A)) ∧
    (∀ k, (Rb).prod z' ((gamK) k) = t k • z') ∧
    (∀ k, (Rb).prod z' ((Rb).prod (cellTurnedScale Y X • (gamK) k) (cellTurnedScale Y X • (gamK) k)) =
      (Rb).prod z' (cellTurnedScale Y X • (gamK) k)) ∧
    (∀ k k', k ≠ k' → (Rb).prod z' ((Rb).prod (cellTurnedScale Y X • (gamK) k) (cellTurnedScale Y X • (gamK) k')) =
      0) ∧
    ∑ k, (Rb).prod z' (cellTurnedScale Y X • (gamK) k) = z'

set_option maxHeartbeats 16000000

set_option maxHeartbeats 200000

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
