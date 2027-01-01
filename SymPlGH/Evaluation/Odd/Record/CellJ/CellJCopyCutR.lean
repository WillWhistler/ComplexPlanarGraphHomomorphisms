module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCopyChartR
public import SymPlGH.Evaluation.Odd.Record.HostFactorMoves
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceChartCut
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The cut pinned comparison-code factor and the whole turned right action (Lemma 15.17)

Lemma 15.17.

The uncut copy of the comparison code (`z = 1`, passing every letter) gives the commutation of the conjugate of
`Σ_(t, h) F_t R(y_J(h)) ⊗ X_(t h)` with the chart of the whole turned right action (`RNatCell.chartCommR_jCopy_zero`,
`RNatCell.chartCommR_jCopy_one`). A central cut `c₀` passing the fused letter of the left shore passes the host and
the wire pair (`ResolvedChargedData.rightCutMat_wireHost_central`, `ResolvedChargedData.rightCutMat_wirePair_central`)
and commutes with the twisted pins, so the cut factor `Σ_(t, h) F_t (L_(c₀) R(y_J(h))) ⊗ X_(t h)` commutes as well
(`RNatCell.chartCommR_jCopy_cut_zero`, `RNatCell.chartCommR_jCopy_cut_one`).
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

/-- **The commutation with the whole turned right action at a side equal to `true`** (Lemma 15.17): a pair word of a
side `s = true` is the pair word of `true`, and the commutation of a conjugate by `U` with the chart of the whole
turned right action at `s` is the one at `true`, `U` renumbered along the words. -/
theorem RecordVacua.chartCommR_wholeFusedRact_side {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
    (V : RecordVacua laws) {d : Fin R.letters} (B : V.BlockLetterActs d) (ξ : L.K) (v : V.V)
    (hH : V.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) {s : Bool} (hs : s = true)
    {Wp : Type} [Fintype Wp] [DecidableEq Wp] (U : Matrix (WordIdx R.letterDim [fusedX R d s, fusedY R d s]) Wp ℂ)
    (M : Matrix (R.Reg × Wp) (R.Reg × Wp) ℂ)
    (h : ChartCommR (wordMatChart laws (V.wholeFusedRact B ξ v hH true))
      (appendEquiv R.letterDim [fusedX R d true, fusedY R d true] (V.host v))
      (pieceConj (R := R) (U.submatrix (Equiv.cast (congrArg (fun b => WordIdx R.letterDim [fusedX R d b, fusedY R d b])
        hs)).symm id) M)) :
    ChartCommR (wordMatChart laws (V.wholeFusedRact B ξ v hH s))
      (appendEquiv R.letterDim [fusedX R d s, fusedY R d s] (V.host v)) (pieceConj (R := R) U M) := by
  subst hs
  exact h

end RecordDatum

namespace RNatCell

open SymPlGH.Even.Record

open scoped Notation.NN Notation.DtD Notation.Rn Notation.RLaws Notation.LObjY Notation.EActY Notation.Rb_3
  Notation.lawsb_3 Notation.Cfc_2 Notation.dW_2 Notation.HB Notation.wT Notation.wF

set_option hygiene false in
local notation "PkP" s:max => (show Matrix
    (WordIdx (Rb).letterDim (([dW] : List (Fin (Rb).letters)) ++ [(Rb).dual dW]))
    (WordIdx (Rb).letterDim ((([dW] : List (Fin (Rb).letters)) ++ cellWord Y (NN) R' X E H) ++
      (cellWord Y (NN) R' X E H ++ [(Rb).dual dW]))) ℂ from
  ((Matrix.of fun z w => pairReadAll Y (Y.cellLegRW χ ⊗ₘ Y.cellLegLW χ) (s, z) (s, w)).submatrix
    (cellWordEquiv Y (NN) R' X E (wT ⊗ wF)) (cellWordEquiv Y (NN) R' X E ((wT ⊗ H) ⊗ (H ⊗ wF)))).submatrix
    (Equiv.cast (congrArg (WordIdx (Rb).letterDim) (cellWord_tensor Y (NN) R' X E (wT) (wF))))
    (Equiv.cast (congrArg (WordIdx (Rb).letterDim)
      ((congrArg₂ (· ++ ·) (cellWord_tensor Y (NN) R' X E (wT) H) (cellWord_tensor Y (NN) R' X E H (wF))).trans
        (cellWord_tensor Y (NN) R' X E (wT ⊗ H) (H ⊗ wF))))))

set_option hygiene false in
local notation "FkP" k:max s:max =>
  rightMulM (show Matrix (Rb).Reg ((Rb).Reg × (Rb).Reg) ℂ from Cd.compMul R'.ι)
    (((Rb).slotAction k).map X.L.complexEmbedding *ᵥ
  fun tP => ((Cfc).K * pairPinCol Y.O.res (cellPairEquiv Y s)) tP ())

open scoped Notation.YB Notation.CBaseY Notation.AlphY Notation.PosEY

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  {hper : 2 < period} {sc : RNatSort → CellSortCode Y} {kc : Fin 2 → ℕ}
  {Dd : ∀ j, CellDiagData Y (sc (.comp j)).K (sc (.comp j)).Pw (kc j)}
  (L : CrossLaws (DtD)) {Cd : (NN).family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame ((NN).letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (NN).charged) (NN).letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (NN).G (NN).mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.WHH_Hc0 Notation.YPb Notation.Hc1D

/-- **The twisted pins commute with the left multiplications.** -/
theorem twistedPin_comm_leftMulC (g : (Rb).Perms) (c₀ : (Rb).Reg → X.L.K) (s : oneSlotPt S) :
    FkP g s * (Rb).leftMulC c₀ = (Rb).leftMulC c₀ * FkP g s := by
  have h := RecordDatum.leftMulC_comm_frobRight (lawsb) (m' := Cd.compMul R'.ι)
    (fun i a b => realize_hm (NN) R' X E i a b) c₀
    (Fine.colOf (((Rb).slotAction g).map X.L.complexEmbedding *ᵥ
      fun tP => ((Cfc).K * pairPinCol Y.O.res (cellPairEquiv Y s)) tP ()))
  exact h.symm

end RNatCell

end SymPlGH.Evaluation.Odd.Record
