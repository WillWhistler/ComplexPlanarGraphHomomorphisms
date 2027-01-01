module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeFlips
public import SymPlGH.Evaluation.Odd.Record.Cell.CellOldUnit
public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeSortCode
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The mixed point flips of the grade code of the cell (Theorem 15.1 and Lemma 15.17)

Lemma 15.17 (the action of the positions on each new code, the mixed point
flip), Lemma 15.16 (the positions act equally on both sides of the two probes).

Every position of a copied point acts equally on both sides of each probe of the cell (`cellRightPosW_P`,
`cellLeftPosW_P`, `cellRightPosW_Q`, `cellLeftPosW_Q`), hence on both sides of every letter of the word
`(P_R P_R)(P_L P_L)` of the grade code and of the word itself (`probe_unitCommutes`, `letter_unitCommutes`,
`gradeWord_posComm`); the same holds on the letters of the vacuum lifts and on every tensor of such words
(`vac_unitCommutes`, `posComm_probe`, `posComm_vac`, `PosComm.tensor`). So the copied
points of both outer codes cross the grade code literally (`gradeFlipL`, `gradeFlipR`). With the old naturality of the
readings of actual maps (`rhat_oldNatural`) and of the product and the unit of a code of the cell
(`CellWordCode.oldMul`, `CellWordCode.oldUnit`) this gives the data of the grade code at its opened word
(`gradeLetterDataOld`).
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
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

/-- **A closed arrow acting equally on both sides of a letter acts so on the letter as a word.** -/
theorem letter_unitCommutes {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] {L : Type} {f : L → C}
    (z : 𝟙_ (Detectors.Alpha.AWords f) ⟶ 𝟙_ (Detectors.Alpha.AWords f)) {a : L} (h : UnitCommutes z.hom (f a)) :
    UnitCommutes z (FreeMonoidalCategory.of a : Detectors.Alpha.AWords f) :=
  InducedCategory.hom_ext h

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.KG_PG

/-- **The positions on both sides of the probe letters** (for Lemma 15.17): every position of a copied point acts
equally on both sides of each probe of the cell. -/
theorem probe_unitCommutes (s : Bool) (j : Fin (S.outer.slotCount Y.O.sort s)) (b : Bool) :
    UnitCommutes (cellPosA Y s j).hom (LObjY (Sum.inr (Sum.inl b))) := by
  cases s <;> cases b
  · exact cellLeftPosW_P Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw j
  · exact cellLeftPosW_Q Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw j
  · exact cellRightPosW_P Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw j
  · exact cellRightPosW_Q Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw j

/-- **Every position of a copied point acts equally on both sides of the word of the grade code.** -/
theorem gradeWord_posComm : Y.PosComm Y.gradeWord := fun s j =>
  Fine.unitCommutes_tensor
    (Fine.unitCommutes_tensor (letter_unitCommutes _ (Y.probe_unitCommutes s j true))
      (letter_unitCommutes _ (Y.probe_unitCommutes s j true)))
    (Fine.unitCommutes_tensor (letter_unitCommutes _ (Y.probe_unitCommutes s j false))
      (letter_unitCommutes _ (Y.probe_unitCommutes s j false)))

/-- **Words of probes and vacuum lifts**: every position of a copied point acts equally on both sides of the tensor of
two words on which it does. -/
theorem PosComm.tensor {U W : Detectors.Alpha.AWords (LObjY)} (hU : Y.PosComm U) (hW : Y.PosComm W) :
    Y.PosComm (U ⊗ W) := fun s j => Fine.unitCommutes_tensor (hU s j) (hW s j)

/-- Every position of a copied point acts equally on both sides of a probe letter. -/
theorem posComm_probe (b : Bool) :
    Y.PosComm (FreeMonoidalCategory.of (Sum.inr (Sum.inl b)) : Detectors.Alpha.AWords (LObjY)) := fun s j =>
  letter_unitCommutes _ (Y.probe_unitCommutes s j b)

/-- **The mixed point flip of the left outer code through the grade code** (for Lemma 15.17). -/
theorem gradeFlipL : oldMix S (KG).codeR (keptWord Y Y.gradeWord) (KG).embR false *
      (Matrix.single (id S.charts.left.referenceClass : S.outer.X false) () (1 : ℂ) ⊗ₖ (KG).codeR.P) =
    ((KG).codeR.P ⊗ₖ Matrix.single (id S.charts.left.referenceClass : S.outer.X false) () (1 : ℂ)).submatrix id
      (Equiv.prodComm _ _) :=
  CellWordCode.flipL_copied (KG) Y.gradeWord_posComm

/-- **The mixed point flip of the right outer code through the grade code** (for Lemma 15.17). -/
theorem gradeFlipR : oldMix S (KG).codeR (keptWord Y Y.gradeWord) (KG).embR true *
      (Matrix.single (id S.charts.right.referenceClass : S.outer.X true) () (1 : ℂ) ⊗ₖ (KG).codeR.P) =
    ((KG).codeR.P ⊗ₖ Matrix.single (id S.charts.right.referenceClass : S.outer.X true) () (1 : ℂ)).submatrix id
      (Equiv.prodComm _ _) :=
  CellWordCode.flipR_copied (KG) Y.gradeWord_posComm

/-- **The data of the grade code at its opened word** (Lemma 15.17): the old naturality of the readings of
actual maps, of the product and of the unit, and the mixed point flips `gradeFlipL`, `gradeFlipR`. -/
theorem gradeLetterDataOld : CellLetterData Y (KG) (PG) :=
  Y.gradeLetterData (CellWordCode.oldMul (KG)) (CellWordCode.oldUnit (KG)) Y.gradeFlipL Y.gradeFlipR

end RNatCell

end SymPlGH.Evaluation.Odd.Record
