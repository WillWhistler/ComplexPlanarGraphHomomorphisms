module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCopyChart
public import SymPlGH.Evaluation.Odd.Record.HostFactorMoves
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceChartCut
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The cut pinned comparison-code factor at the first fused letter (Lemma 15.17)

Lemma 15.17.

The uncut copy of the comparison code (`z = 1`, passing every letter) gives the commutation of the conjugate of
`Σ_(t, h) F_t R(y_J(h)) ⊗ X_(t h)` with the chart of the whole turned left action (`RNatCell.chartCommL_jCopy_zero`).
A central cut `c₀` passing the fused letter of the left shore passes the host and the wire pair
(`ResolvedChargedData.rightCutMat_wireHost_central`), and commutes with the twisted pins, so the cut factor
`Σ_(t, h) F_t (L_(c₀) R(y_J(h))) ⊗ X_(t h)` commutes as well (`RNatCell.chartCommL_jCopy_cut_zero`).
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

open scoped Notation.WHH_Hc0 Notation.YPb Notation.vJ_YzJ_etc

open scoped Notation.Hc1D

end RNatCell

end SymPlGH.Evaluation.Odd.Record
