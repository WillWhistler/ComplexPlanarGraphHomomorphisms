module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLiftPosCommutes
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCrossActual
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The position of the cell commutes with the lift ranges (Lemma 15.16)

Lemma 15.16 (the positions of the cell commute with both probes).

* `cellPosE_lift_unitCommutes`: **the position `e = z^L_{l₀} z^R_{r₀}` of the cell acts equally on both sides of the
  range of each vacuum lift**: the product of the two slot positions, each of which does;
* `Chains.exists_rightInv_of_smul`, `cellPosE_gram_inv`: the Gram of the cup of the wire cut by the position of the
  cell is invertible.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory

/-- An endomorphism equal to a nonzero multiple of the identity has a right inverse. -/
theorem exists_rightInv_of_smul {C : Type*} [Category C] [Preadditive C] [Linear ℂ C] {X : C} {g : X ⟶ X} {s : ℂ}
    (h : g = s • 𝟙 X) (hs : s ≠ 0) : ∃ y : X ⟶ X, g ≫ y = 𝟙 X :=
  ⟨s⁻¹ • 𝟙 X, by rw [h, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, mul_inv_cancel₀ hs, one_smul]⟩

end SymPlGH.Evaluation.Odd.Chains

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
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
  (d : FineCodeData M.X S.charts.right S.charts.left)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))

open scoped Notation.ExtC RNatCell.Notation.EDagC Notation.Lifts_cellJ

/-- **The position of the cell acts equally on both sides of the range of each vacuum lift.** -/
theorem cellPosE_lift_unitCommutes (a : Bool) :
    UnitCommutes (cellPosE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
      ((Lifts) a).range := by
  have h := unitCommutes_comp_of
    (cellLiftRange_unitCommutes M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
      hr₀ hw a true)
    (cellLiftRange_unitCommutes M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
      hr₀ hw a false)
  unfold cellPosE
  rw [ReadWords.inlHom_comp]
  exact h


/-- **The Gram of the cup of the wire cut by the position of the cell is invertible** (`cell_ext_gram`: it is the
nonzero scalar `|S| |T| / q`). -/
theorem cellPosE_gram_inv :
    ∃ y : 𝟙_ _ ⟶ 𝟙_ _, CutCancel.gram (d := EDagC) (ExtC).cup
      (cellPosE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw) ≫ y =
        𝟙 _ :=
  Chains.exists_rightInv_of_smul
    (cell_ext_gram M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    M.cellScale_ne

end SymPlGH.Evaluation.Odd.Record
