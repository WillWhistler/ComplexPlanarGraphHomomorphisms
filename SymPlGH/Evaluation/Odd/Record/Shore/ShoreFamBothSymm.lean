module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamVacSymm
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Shore.Notation

/-!
# The symmetry of the crossings of the total-zero and the vacuum lifts of all the shores (Section 15)

Lemma 15.16 (the total-zero lifts of both chains generate a symmetric C*-tensor category:
`c_(Y,X) c_(X,Y) = 1` for any two of its objects, and the splitting of intertwining projections keeps these
properties), Lemma 15.16 (the mutual symmetries of the lifts at different slots).

On the chain datum of a cell `c₀` with the letters of all the shores (`famExt`), the total-zero lifts (`inl k`) and the
vacuum lifts (`inr k`) of all the shores form one family (`famBoth_fix`, `famBoth_law`):

* `famBothLifts_symm`: **(Section 15) for every pair of lifts of the family**: two total-zero lifts by `famLifts_symm`,
  two vacuum lifts by `famVacLifts_symm`, and a vacuum lift with a total-zero lift by the split inclusion of the
  vacuum lift into the total-zero lift of its shore, natural in both arguments (`liftCross_symm_of_retract` with the
  identity on the total-zero lift).
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

section Generic

without_info_trees
variable {Cc : Type*} [Category Cc] [MonoidalCategory Cc] [Preadditive Cc] [Linear ℂ Cc] [MonoidalPreadditive Cc]
  [MonoidalLinear ℂ Cc]

omit [Preadditive Cc] [Linear ℂ Cc] [MonoidalPreadditive Cc] [MonoidalLinear ℂ Cc] in
/-- A map commutes with the identities whiskered on the left of its source and on the right of its target. -/
theorem whiskerLeft_id_natural {A B B' A' : Cc} (f : A ⊗ B ⟶ B' ⊗ A') : (A ◁ 𝟙 B) ≫ f = f ≫ (𝟙 B' ▷ A') := by
  simp

omit [Preadditive Cc] [Linear ℂ Cc] [MonoidalPreadditive Cc] [MonoidalLinear ℂ Cc] in
/-- A map commutes with the identities whiskered on the right of its source and on the left of its target. -/
theorem id_whiskerRight_natural {A B B' A' : Cc} (f : A ⊗ B ⟶ B' ⊗ A') : (𝟙 A ▷ B) ≫ f = f ≫ (B' ◁ 𝟙 A') := by
  simp

end Generic

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr) (d : FineCodeData M.X S.charts.right S.charts.left)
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
  (h_vv : V * Vᴴ = 1)
  (c₀ : Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hL ×
    Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hR)

without_info_trees
local notation "Fm" => M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv

without_info_trees
local notation "Act" => pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite

without_info_trees
open scoped Notation.Ext

without_info_trees
open scoped Notation.Sides

without_info_trees
open scoped Notation.VacLift

without_info_trees
open scoped Notation.VacE

without_info_trees
open scoped Notation.UReal

without_info_trees
set_option hygiene false in
local notation "Lift" => M.famLift d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (Act)
  (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (famCup_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famCap_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famSeed_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famZL_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (famZR_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (fam_shore_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (pairAct_finite M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots) c₀
  (famHb M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀)

without_info_trees
set_option hygiene false in
local notation "VU" k => Detectors.Alpha.retractIncl ((Sides) k) ((VacLift) k).incl ((Lift) k).incl

without_info_trees
set_option hygiene false in
local notation "VV" k => Detectors.Alpha.retractProj ((Sides) k) ((VacLift) k).incl ((Lift) k).incl
  ((UReal) k).retract

without_info_trees
set_option hygiene false in
local notation "Both" => fun (x : (Fin (Fm).hR ⊕ Fin (Fm).hL) ⊕ (Fin (Fm).hR ⊕ Fin (Fm).hL)) =>
  Sum.rec (motive := fun x => TotalZeroLift ((Sides) (Sum.elim id id x))) (fun k => (Lift) k)
    (fun k => (VacLift) k) x

without_info_trees
set_option hygiene false in
local notation "LC" => Detectors.Alpha.liftCross (D := Ext) (S := Sides) (side := Sum.elim id id)
  (fun k => ((UReal) k).toReal) (Both)

include l₀ hl₀ r₀ hr₀ h_vv in
/-- The crossings of two total-zero lifts of the shores are symmetric. -/
theorem famBoth_symm_inl (lxfer : LocalToFine D period M.X hl hr) (a b : Fin (Fm).hR ⊕ Fin (Fm).hL) :
    (LC) (.inl a) (.inl b) ≫ (LC) (.inl b) (.inl a) = 𝟙 _ :=
  liftCross_pair_reindex (fun k => ((UReal) k).toReal) (Both)
    (fun x : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL) =>
      (Sum.inl (ofLex x) : (Fin (Fm).hR ⊕ Fin (Fm).hL) ⊕ (Fin (Fm).hR ⊕ Fin (Fm).hL)))
    (toLex a) (toLex b) (.inl a) (.inl b) rfl rfl
    (famLifts_symm M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
      hw h_vv c₀ lxfer
      (famLifts_anchorLaw M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
        h_vv c₀ lxfer) (toLex a) (toLex b))

include l₀ hl₀ r₀ hr₀ h_vv in
/-- The crossing of a vacuum lift through a total-zero lift and back is the identity. -/
theorem famBoth_symm_inr_inl (lxfer : LocalToFine D period M.X hl hr) (a b : Fin (Fm).hR ⊕ Fin (Fm).hL) :
    (LC) (.inr a) (.inl b) ≫ (LC) (.inl b) (.inr a) = 𝟙 _ :=
  Detectors.Alpha.liftCross_symm_of_retract (D := Ext) (S := Sides) (side := Sum.elim id id)
    (fun k => ((UReal) k).toReal) (Both) (x := .inr a) (x' := .inl b) (z := .inl a) (z' := .inl b)
    (VU a) (VV a) (𝟙 _) (𝟙 _)
    (famVacU_V M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀
      (famVacE_unit M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw d c₀) a)
    (Category.comp_id _)
    (whiskerLeft_id_natural _)
    (famVac_right_natural M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      h_vv c₀ lxfer (famVacLift_fix M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw d c₀)
      a (.inl b))
    (famVac_left_natural M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ a (.inl b))
    (id_whiskerRight_natural _)
    (famBoth_symm_inl M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
      c₀ lxfer a b)

include l₀ hl₀ r₀ hr₀ h_vv in
/-- The crossing of a total-zero lift through a vacuum lift and back is the identity. -/
theorem famBoth_symm_inl_inr (lxfer : LocalToFine D period M.X hl hr) (a b : Fin (Fm).hR ⊕ Fin (Fm).hL) :
    (LC) (.inl a) (.inr b) ≫ (LC) (.inr b) (.inl a) = 𝟙 _ :=
  Detectors.Alpha.liftCross_symm_of_retract (D := Ext) (S := Sides) (side := Sum.elim id id)
    (fun k => ((UReal) k).toReal) (Both) (x := .inl a) (x' := .inr b) (z := .inl a) (z' := .inl b)
    (𝟙 _) (𝟙 _) (VU b) (VV b) (Category.comp_id _)
    (famVacU_V M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀
      (famVacE_unit M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw d c₀) b)
    (famVac_right_natural M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      h_vv c₀ lxfer (famVacLift_fix M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw d c₀)
      b (.inl a))
    (whiskerLeft_id_natural _)
    (id_whiskerRight_natural _)
    (famVac_left_natural M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ b (.inl a))
    (famBoth_symm_inl M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
      c₀ lxfer a b)

include l₀ hl₀ r₀ hr₀ h_vv in
/-- The crossings of two vacuum lifts of the shores are symmetric. -/
theorem famBoth_symm_inr (lxfer : LocalToFine D period M.X hl hr) (a b : Fin (Fm).hR ⊕ Fin (Fm).hL) :
    (LC) (.inr a) (.inr b) ≫ (LC) (.inr b) (.inr a) = 𝟙 _ :=
  liftCross_pair_reindex (fun k => ((UReal) k).toReal) (Both) Sum.inr a b (.inr a) (.inr b) rfl rfl
    (famVacLifts_symm M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
      c₀ lxfer a b)

include l₀ hl₀ r₀ hr₀ h_vv in
/-- **(Section 15) for every pair of lifts of the total-zero and the vacuum lifts of all the shores.** -/
theorem famBothLifts_symm (lxfer : LocalToFine D period M.X hl hr) :
    Detectors.Alpha.LiftSymm (D := Ext) (S := Sides) (side := Sum.elim id id) (fun k => ((UReal) k).toReal) (Both) := by
  intro x y
  rcases x with a | a <;> rcases y with b | b
  · exact famBoth_symm_inl M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
      r₀ hr₀ hw h_vv c₀ lxfer a b
  · exact famBoth_symm_inl_inr M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
      hl₀ r₀ hr₀ hw h_vv c₀ lxfer a b
  · exact famBoth_symm_inr_inl M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
      hl₀ r₀ hr₀ hw h_vv c₀ lxfer a b
  · exact famBoth_symm_inr M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
      r₀ hr₀ hw h_vv c₀ lxfer a b

end SymPlGH.Evaluation.Odd.Record
