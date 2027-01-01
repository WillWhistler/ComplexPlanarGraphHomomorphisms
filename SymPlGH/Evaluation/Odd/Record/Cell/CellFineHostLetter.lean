module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCornerSplitActual
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJHostChartActual
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The fine host of the cell as a letter, and its corner map into the probes (Lemmas 15.16 and 15.17)

Lemma 15.17 (`S = e F_A(V)`, the subalgebras `e calA_A e`, `e calD_A e`; `C` is the fine host
`C_0`), Lemma 15.16 (the fine host `C = D_R ⊗ D_L`), Section 15 (the ranges of actual
orthogonal projections are objects).

At the cell of the last pair of slots, on the words with the projection letters (`cellExt`):

* `cellFineProj`, `cellFineWord`: **the fine host `F(D_R) ⊗ F(D_L)` as a projection letter** (the identity of the base
  word of the two letters `D_R`, `D_L`);
* `cellCornerMapE`: the map `(j_R ⊗ j_L)^* (i_B ⊗ i_A)` from the fine host through the corners `e calD ⊗ e calA` into
  the two descended probes, as a map of words; `cellCornerMapE_actual`: **it is a supported actual map** (its transport
  is the range-actual map of `JointBase.rangeActual_cellCornerSplit`).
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

open scoped RNatCell.Notation.Core Notation.ExtC Notation.PRC RNatCell.Notation.EActC

set_option hygiene false in
local notation "OActC" => cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite

set_option hygiene false in
local notation "JRd" => jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1
  pRv pDR

/-- **The fine host `F(D_R) ⊗ F(D_L)` as a projection letter**: the identity of the base word `D_R D_L`. -/
def cellFineProj : ReadWords.ProjLetter (OActC) :=
  ⟨.tensor (.letter (Sum.inr true)) (.letter (Sum.inr false)), 𝟙 _,
    (OActC).id_mem _, Category.comp_id _, (BimCat.bimMonoidalDagger).adjoint_id _⟩

/-- **The corner map of the fine host into the two descended probes** (Lemma 15.17): `(j_R ⊗ j_L)^* (i_B ⊗ i_A)` after
the inclusion of the fine host letter. -/
def cellCornerMapE :
    @Quiver.Hom (ReadWords.Words (ReadWords.extRead (OActC)
        (pairPreCell M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀).toShores.read)) _
      (Word.letter (Sum.inr (cellFineProj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
        (C := C) (finite := finite)))) ((ExtC).Q.obj ⊗ (ExtC).P.obj) :=
  InducedCategory.homMk (ReadWords.projJ (cellFineProj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
      roots (C := C) (finite := finite)) ≫
    BimCat.adj ((M.cellSplitCalARight O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz).j ⊗ₘ
      (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz).j) ≫
    (cellIncB M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (l₀, r₀) hVe hpe hVz ⊗ₘ
      cellIncA M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (l₀, r₀) hVe hpe hVz))

set_option maxHeartbeats 1600000 in
/-- **The corner map of the fine host into the probes is a supported actual map** (Lemma 15.17): its transport
to the base words is the range-actual map `(j_R ⊗ j_L)^* (i_B ⊗ i_A)` of `JointBase.rangeActual_cellCornerSplit`. -/
theorem cellCornerMapE_actual :
    cellCornerMapE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe hVz
      (C := C) (finite := finite) ∈ (EActC).actual := by
  have hR := (jointBase_cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
      (C := C) (finite := finite)).rangeActual_cellCornerSplit hw (l₀, r₀)
    (cellOpenedAct_posUnitCell M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots r₀ hr₀)
    (cellOpenedAct_posUnitCellL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀)
    (cellOpenedAct_cellPos M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀)
    hVe hpe hVz
    (cellRangeActual_gaugeL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (cellRangeActual_gaugeR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
  refine mem_rangeLetterAct_of_transport _ (baseHom_mem_of_eq (OActC) ?_ hR)
  change BimCat.adj (ReadWords.projJ (cellFineProj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
      roots (C := C) (finite := finite))) ≫ (ReadWords.projJ (cellFineProj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv
      pDR positive conj keep roots (C := C) (finite := finite)) ≫ _) ≫ _ = BimCat.adj (𝟙 _ ⊗ₘ 𝟙 _) ≫ _
  have hr : BimCat.adj (ReadWords.projJ (cellFineProj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
      keep roots (C := C) (finite := finite))) ≫ ReadWords.projJ (cellFineProj M xfer O hV hp pDL pAR pL1 pLv pAL pR1
      pRv pDR positive conj keep roots (C := C) (finite := finite)) = 𝟙 _ := BimCat.rangeι_range _ _ _
  rw [MonoidalCategory.id_tensorHom_id, ← Category.assoc, ← Category.assoc, hr, Category.id_comp]
  exact (congrArg (· ≫ _) ((BimCat.bimMonoidalDagger).adjoint_id _)).trans (Category.id_comp _) |>.symm

end SymPlGH.Evaluation.Odd.Record
