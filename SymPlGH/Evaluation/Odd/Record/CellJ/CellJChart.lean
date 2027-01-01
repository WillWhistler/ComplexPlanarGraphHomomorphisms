module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLastPairCross
public import SymPlGH.Evaluation.Odd.Structure.CellPadChart
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJBridge
public import SymPlGH.Evaluation.Odd.Chains.CutPassage
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The chart of the host letters of the cell on the pad (Section 15)

Lemma 15.16 (`G` is an algebra isomorphism from the fine host `C := D_R ⊗ D_L` onto
`Z`), Section 15 (`C := S Sᵛ = e F_A(V) F_A(V)ᵛ e` `C` is the fine host `C_0` of Lemma 15.16
with its product), Lemma 15.17 (the C-actions on `Wᵛ e` and `eW`).

At the cell of the last pair of slots, with the corner data of the joint crossing (`cellExtCornerE`):

* `cellJHostChart`: **the chart of the host letters `C = Q P` on the pad `S Sᵛ` of the cell**: the corners `e calD`,
  `e calA` of the two probes (the adjoint of `i_B ⊗ i_A`), their splittings into `F(D_R) ⊗ F(D_L)`, and the chart of
  the fine host on the pad (`cellPadChart`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  {r' : ℕ} {Ve : Matrix (Fin r) (Fin r') ℂ} (hVe : CornerData (cornerAlg hV) Ve)
  (hpe : Ve * Veᴴ ∈ cornerAlg hV) (hVz : Ve * Veᴴ = (M.cellPos O hV (l₀, r₀) : Matrix (Fin r) (Fin r) ℂ))


open scoped Notation.ExtC Notation.JC

/-- **The chart of the host letters of the cell on the pad** (for Lemma 15.17): the corners of the two probes
(the adjoint of `i_B ⊗ i_A`), their splittings into `F(D_R) ⊗ F(D_L)` and the chart of the fine host on `S Sᵛ`. -/
def cellJHostChart :=
  BimCat.adj ((JC).iB ⊗ₘ (JC).iA) ≫
    ((M.cellSplitCalARight O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz).j ⊗ₘ
      (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz).j) ≫
    M.cellPadChart O hV hp pDL pDR pAL pR1 pRv pAR pL1 (l₀, r₀)


namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2

set_option hygiene false in
local notation "ReadY" => (ReadWords.extRead (cellOpenedAct Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
        (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
        (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
        (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots C finite)
        (pairPreCell Y.M Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
        (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
        (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
        (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.lastSlotL Y.lastSlotR).toShores.read)

open scoped Notation.LObjY

set_option hygiene false in
local notation "PosY" => BimCat.centralUnit (Y.M.cellPos Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
  (Y.M.cellPos_central Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))

open scoped Notation.WY Notation.padιY

set_option hygiene false in
local notation "JRY" => Words.real (ReadY) (Detectors.Alpha.aread (C := ReadWords.Words (ReadY)) (LObjY) Y.jWord)

set_option hygiene false in
local notation "BDY" => BimCat.bimMonoidalDagger (F := cornerRefFrobenius (corner_one Y.O.res))

/-- **The position of the cell acts equally on both sides of the word of the comparison code**, the word of the
two probes twice (the positions of the corner, Section 15). -/
abbrev JWordPos : Prop :=
  Chains.UnitCommutes (C := BimCat (cornerRefFrobenius (corner_one Y.O.res))) (PosY) (JRY)

open scoped Notation.JCY

open scoped Notation.Pair3Y Notation.JRgY

/-- **The chart of the host letters on the pad at the cell** (`cellJHostChart` at the corner data of the cell). -/
abbrev jHostChart :=
  cellJHostChart Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos

end RNatCell

end SymPlGH.Evaluation.Odd.Record
