module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCopyCutFactor
public import SymPlGH.Evaluation.Odd.Record.Bent.BentSlotTranslation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The pinned comparison-code factor of a slot piece in the form of the bent datum (Lemma 15.17)

Lemma 15.17.

The pinned comparison-code factor of a live slot piece of a fused letter is read at the bent datum on the lifted
images `R(1 y_L) R(1 y_R)` of the points of the two shores at the places of the corner, the cut image
`L_(c₀) R(1 y_J(h))` of the points of the comparison code at the place `j_J` of its head cut, and the slices of the
leg action of the readers, conjugated by the matrix of the piece on the pair word of its side. This factor commutes
with the chart of the whole turned left action when the matrix of the piece, renumbered to the side `true`, is the
selector of the matching of coordinates (first fused letter, `RNatCell.chartCommL_bentJ_zero`) or the unitary of the
second pair (second fused letter, `RNatCell.chartCommL_bentJ_one`), its coordinates being those of the slot piece. At a
place of another sort the images are zero; at a place of the sort of the comparison code they are the twisted images
of the copy (`RNatCell.yJ_twisted_or_zero`), the lifted place images are the twisted pins
(`RNatCell.placeLifts_mul_eq_twistedPin`) and the leg action is the action by the legs of the chart, so the cut factor
of the copy commutes (`RNatCell.chartCommL_jCopy_cut_zero`, `RNatCell.chartCommL_jCopy_cut_one`).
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


open scoped Notation.WHH_Hc0 Notation.YPb Notation.YPs_csd_etc

open scoped Notation.Hc1_opa1_etc

end RNatCell

end SymPlGH.Evaluation.Odd.Record
