module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPadC
public import SymPlGH.Evaluation.Odd.Record.PairReadPadCut
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The reading at the cell of a map padded by the pads of the matching cut (Lemmas 15.16 and 15.17)

Lemma 15.17 (at the matching cut `e := z_(i,j)`: `S := eF_A(V)`, `Sᵛ = F_A(V)ᵛ e`),
Lemma 15.17 (`e = l p` the image of the copied points), Lemma 15.16, Lemma 13.25 (the tensor rules).

At an outer opening whose last two slots carry the cell, on the words with the projection letters, for an actual map
`φ` and the pads `S = eW`, `Sᵛ = Wᵛe` as projection letters:

* `cell_extHom_padCut`: the transport of `S φ Sᵛ` to the base words is `W φ Wᵛ` (with `φ` transported) followed by
  the left and the right action of the matching cut `e`;
* `cellRead_padCut`: **its reading at the cell** is the reading of the right action of `e`, the indicator of the
  copied point pair `cellPt`, and the left and right tensor rules of the reading of `φ`;
* `cellRead_padCut_lSupp`, `cellRead_padCut_rSupp`: the padded map lives over `cellPt` on both sides;
* `pointBlock_cellRead_padCut`: **its block over `cellPt`** is `uᴴ u` times the block over `cellPt` of the reading of
  `φ` moved past `W` by the passage of the frame, tensored with the identity of `Wᵛ`, `u` the block at `cellPt` of
  the passage of the frame past the base word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open SymPlGH.Decision.Spaces.Pair (lact ract)
open scoped Kronecker

section PadCut

open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors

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

open scoped RNatCell.Notation.Rng Notation.EW_2 RNatCell.Notation.EActC RNatCell.Notation.BWd_eQ_etc
  RNatCell.Notation.BB_3 RNatCell.Notation.CR_2 RNatCell.Notation.BW RNatCell.Notation.PB RNatCell.Notation.YB_3
  Notation.LetM Notation.LetH

/-- **The transport of a map padded by the pads of the matching cut**: the transported map whiskered by `W` and `Wᵛ`,
followed by the left and the right action of the matching cut. -/
theorem cell_extHom_padCut {u w : EW} (φ : u ⟶ w) :
    ReadWords.extHom (fun a => ((Rng) a).j)
        (@MonoidalCategoryStruct.whiskerRight (EW) _ _ _ _
          (@MonoidalCategoryStruct.whiskerLeft (EW) _ _ (.letter (Sum.inr (LetM))) u w φ)
          (.letter (Sum.inr (LetH)))) =
      @MonoidalCategoryStruct.whiskerRight (BWd) _ _ _ _
          (@MonoidalCategoryStruct.whiskerLeft (BWd) _ _ (.letter (Sum.inl ShoreCharged.V)) _ _
            (ReadWords.extHom (fun a => ((Rng) a).j) φ))
          (.letter (Sum.inl ShoreCharged.Vd)) ≫ lact (eQ) (ZW w) ≫ ract (eQ) (ZW w) := by
  apply InducedCategory.hom_ext
  have hS : (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint (ReadWords.projJ (LetM)) ≫
      ReadWords.projJ (LetM) = lact (cellCutE M O hV l₀ r₀) (carrierData O.res M.L1 hV hp pL1).letter :=
    BimCat.rangeι_range _ _ _
  have hH : (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint (ReadWords.projJ (LetH)) ≫
      ReadWords.projJ (LetH) = ract (cellCutE M O hV l₀ r₀) (carrierData O.res M.Lv hV hp pLv).letter :=
    (BimCat.rangeι_range _ _ _).trans (cellDualCut_range M O hV hp pL1 pLv l₀ r₀)
  exact padTransport_eq (d := BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)) (ReadWords.projJ (LetM))
    (ReadWords.projJ (LetH)) _ _ φ.hom (cellCutE M O hV l₀ r₀) hS hH

include hw in
/-- **The matching cut reads at the cell as the indicator of the copied point pair** (Lemma 15.17). -/
theorem cellCutE_pairRead (h_vv : V * Vᴴ = 1) :
    Fine.pairRead O.res hV hp _ _ (BB) (eQ) = pointProj (cellPt M O l₀ hl₀ r₀ hr₀) Unit := by
  have h := cellRead_cellPos_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
    hr₀ hw h_vv
  unfold cellRead at h
  rw [cell_extHom_cellPosE] at h
  have e : (InducedCategory.homMk (M.leftPosS O hV l₀) : @Quiver.Hom (BWd) _ .empty .empty) ≫
      (InducedCategory.homMk (M.rightPosS O hV r₀) : @Quiver.Hom (BWd) _ .empty .empty) = eQ :=
    InducedCategory.hom_ext (cellCutE_eq M O hV l₀ r₀)
  rw [e] at h
  exact h

/-- The padded map reads over the copied point pair on the rows. -/
theorem cellRead_padCut_lSupp (h_vv : V * Vᴴ = 1) {u w : EW} {φ : u ⟶ w} (hφ : φ ∈ (EActC).actual) :
    LSupp (cellPt M O l₀ hl₀ r₀ hr₀) ((CR) (@MonoidalCategoryStruct.whiskerRight (EW) _ _ _ _
          (@MonoidalCategoryStruct.whiskerLeft (EW) _ _ (.letter (Sum.inr (LetM))) u w φ)
          (.letter (Sum.inr (LetH))))) := by
  have hg := ReadWords.extHom_actual (fun a => ((Rng) a).iso) (fun a => ((Rng) a).proj) _ hφ
  have r := pairRead_padCut_lSupp (fun s => (O.full s).le) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv
    (cellCutE_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀)
    (cellCutE_pairRead M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv)
    (.letter (Sum.inl ShoreCharged.V)) (.letter (Sum.inl ShoreCharged.Vd)) hg
  unfold cellRead
  rw [cell_extHom_padCut]
  exact r

/-- The padded map reads over the copied point pair on the columns. -/
theorem cellRead_padCut_rSupp (h_vv : V * Vᴴ = 1) {u w : EW} {φ : u ⟶ w} (hφ : φ ∈ (EActC).actual) :
    RSupp (cellPt M O l₀ hl₀ r₀ hr₀) ((CR) (@MonoidalCategoryStruct.whiskerRight (EW) _ _ _ _
          (@MonoidalCategoryStruct.whiskerLeft (EW) _ _ (.letter (Sum.inr (LetM))) u w φ)
          (.letter (Sum.inr (LetH))))) := by
  have hg := ReadWords.extHom_actual (fun a => ((Rng) a).iso) (fun a => ((Rng) a).proj) _ hφ
  have r := pairRead_padCut_rSupp (fun s => (O.full s).le) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv
    (cellCutE_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀)
    (cellCutE_pairRead M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv)
    (.letter (Sum.inl ShoreCharged.V)) (.letter (Sum.inl ShoreCharged.Vd)) hg
  unfold cellRead
  rw [cell_extHom_padCut]
  exact r

/-- **The block over the copied point pair of the padded map** (Lemma 15.17): `uᴴ u` times the block over the
pair of the reading of `φ` moved past `W` by the passage of the frame, tensored with the identity of `Wᵛ`; `u` is the
block at the pair of the passage of the frame past the base word of the target. -/
theorem pointBlock_cellRead_padCut (h_vv : V * Vᴴ = 1) {u w : EW} {φ : u ⟶ w} (hφ : φ ∈ (EActC).actual) :
    pointBlock (cellPt M O l₀ hl₀ r₀ hr₀) ((CR) (@MonoidalCategoryStruct.whiskerRight (EW) _ _ _ _
          (@MonoidalCategoryStruct.whiskerLeft (EW) _ _ (.letter (Sum.inr (LetM))) u w φ)
          (.letter (Sum.inr (LetH))))) =
      HMul.hMul (β := Matrix (Fine.wordTy (YB) (ZW w)) (Fine.wordTy (YB) (ZW u)) ℂ)
        ((passageBlock (S.outer.framePassage (wordCar (PB) (ZW w)) (Fine.lastTwo O.sort))
            (cellPt M O l₀ hl₀ r₀ hr₀) (cellPt M O l₀ hl₀ r₀ hr₀))ᴴ *
          passageBlock (S.outer.framePassage (wordCar (PB) (ZW w)) (Fine.lastTwo O.sort))
            (cellPt M O l₀ hl₀ r₀ hr₀) (cellPt M O l₀ hl₀ r₀ hr₀))
        (pointBlock (cellPt M O l₀ hl₀ r₀ hr₀) (ltensorMat (S.outer.framePassage
            (wordCar (PB) (.letter (Sum.inl ShoreCharged.V))) (Fine.lastTwo O.sort)) ((CR) φ)) ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) (.letter (Sum.inl ShoreCharged.Vd) : BWd))
            (Fine.wordTy (YB) (.letter (Sum.inl ShoreCharged.Vd) : BWd)) ℂ)) := by
  have hg := ReadWords.extHom_actual (fun a => ((Rng) a).iso) (fun a => ((Rng) a).proj) _ hφ
  have r := pointBlock_pairRead_padCut (fun s => (O.full s).le) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv
    (cellCutE_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀)
    (cellCutE_pairRead M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv)
    (.letter (Sum.inl ShoreCharged.V)) (.letter (Sum.inl ShoreCharged.Vd)) hg
  unfold cellRead
  rw [cell_extHom_padCut]
  exact r

end PadCut

end SymPlGH.Evaluation.Odd.Record
