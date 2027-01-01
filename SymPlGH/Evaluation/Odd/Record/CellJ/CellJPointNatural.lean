module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJDiagCell
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.FamilyNatural
public import SymPlGH.Evaluation.Odd.Detectors.PassNaturalTensor
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The diagonal of the centre at the cell is natural for the lift detectors (Lemmas 15.16 and 15.17)

Lemma 15.16 (an actual map carrying the product state to the product state is natural),
Lemma 15.17 (the inclusion of their units uses the diagonal of Z; J lifts to the
transported pair of C letters, Section 15).

Over the alphabet of the total-zero lifts, one host letter is the word `P_R P_L` of the two probes, whose product state
is the host unit `η`. Each part of the diagonal `η m^* (e ⊗ e) (Λ ⊗ 1)` is actual and carries the product state to the
product state: `η` (`cellJHostUnit_wordNat`), the host product `m` (`cellJHostMul_wordNat`: `m (η ⊗ η) = η`), the
vacuum `e` (`cellJVacE_wordNat`: `η e = η`) and `Λ` (`cellJLambda_wordNat`: `η Λ = η`). So the diagonal is natural
for every lift detector (`cellJDiag_wordNat`), and so is the endomorphism `1 ⊗ η^* η` of two host letters
(`cellJUnitCut_wordNat`), which takes the diagonal to the pair of units.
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
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed


without_info_trees
open scoped Notation.Shc

without_info_trees
open scoped Notation.actc

without_info_trees
open scoped Notation.ExtC

without_info_trees
open scoped Notation.EDagC

without_info_trees
open scoped Notation.UReal_cellJ

without_info_trees
open scoped Notation.Real_cellJ

without_info_trees
open scoped Notation.Retr

without_info_trees
open scoped Notation.URet

without_info_trees
open scoped Notation.Hut_cellJ

without_info_trees
open scoped Notation.PLift

without_info_trees
open scoped Notation.PFam

without_info_trees
open scoped Notation.Co

without_info_trees
open scoped Notation.CrossE

without_info_trees
open scoped Notation.muC

without_info_trees
open scoped Notation.etaC

without_info_trees
open scoped Notation.Ev

without_info_trees
open scoped RNatCell.Notation.Lam

without_info_trees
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
  (h_vv : V * Vᴴ = 1) (lxfer : LocalToFine D period M.X hl hr)
  {r' : ℕ} {Ve : Matrix (Fin r) (Fin r') ℂ} (hVe : CornerData (cornerAlg hV) Ve)
  (hpe : Ve * Veᴴ ∈ cornerAlg hV) (hVz : Ve * Veᴴ = (M.cellPos O hV (l₀, r₀) : Matrix (Fin r) (Fin r) ℂ))

/-- **One host letter** `P_R P_L` over the alphabet of the total-zero lifts. -/
abbrev cellHostLetterW : FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool)) :=
  .tensor (.of (Sum.inr (Sum.inl true))) (.of (Sum.inr (Sum.inl false)))

/-- **The host unit is natural for the lift detectors**: it is the product state of the host letter. -/
theorem cellJHostUnit_wordNat : (PFam).WordNat (U := .unit) (V := cellHostLetterW) (etaC) :=
  Detectors.Alpha.DetectorFamily.wordNat_of_state _ (Category.id_comp _)
    (Detectors.Alpha.DetectorFamily.realize_actual (cellJHostUnit_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv
      pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw))

set_option maxHeartbeats 400000 in
/-- **The host product is natural for the lift detectors**: it carries the pair of units to the unit. -/
theorem cellJHostMul_wordNat :
    (PFam).WordNat (U := .tensor cellHostLetterW cellHostLetterW) (V := cellHostLetterW) (muC) := by
  have hl := (cellLastCross_twist M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
    hr₀ hw hVe hpe hVz).laws.2.1
  have hs := Detectors.unit_tensor_unit_mul (etaC) (muC) hl
  exact Detectors.Alpha.DetectorFamily.wordNat_of_state _ hs
    (Detectors.Alpha.DetectorFamily.realize_actual (cellJHostMul_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv
      pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe hVz))

/-- **The vacuum of the host letter is natural for the lift detectors**: it fixes the host unit. -/
theorem cellJVacE_wordNat (c : Fine.FineCut d.conjMirror) :
    (PFam).WordNat (U := cellHostLetterW) (V := cellHostLetterW) (Ev) :=
  Detectors.Alpha.DetectorFamily.wordNat_of_state _
    (cellJEta_vac M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw c)
    (Detectors.Alpha.DetectorFamily.realize_actual (Detectors.Alpha.actual_tensorHom _
      (cellVacE_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw true)
      (cellVacE_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
        false)))

/-- **The projection `Λ` onto the crossed commutant is natural for the lift detectors**: it fixes the host unit. -/
theorem cellJLambda_wordNat (c : Fine.FineCut d.conjMirror)
    (hv : CellJVacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer) :
    (PFam).WordNat (U := cellHostLetterW) (V := cellHostLetterW) (Lam) :=
  Detectors.Alpha.DetectorFamily.wordNat_of_state _
    (cellJEta_lambda M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer hVe hpe hVz c hv)
    (Detectors.Alpha.DetectorFamily.realize_actual (cellLambda_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
      positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz))

set_option maxHeartbeats 400000 in
/-- **The adjoint of the host product is natural for the lift detectors.** -/
theorem cellJHostComul_wordNat :
    (PFam).WordNat (U := cellHostLetterW) (V := .tensor cellHostLetterW cellHostLetterW)
      ((EDagC).adjoint (muC)) := by
  have hm := cellJHostMul_wordNat M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw h_vv lxfer hVe hpe hVz
  exact Detectors.Alpha.DetectorFamily.WordNat.adjoint hm

set_option maxHeartbeats 400000 in
/-- **The vacuum on two host letters is natural for the lift detectors.** -/
theorem cellJVacE2_wordNat (c : Fine.FineCut d.conjMirror) :
    (PFam).WordNat (U := .tensor cellHostLetterW cellHostLetterW) (V := .tensor cellHostLetterW cellHostLetterW)
      ((Ev) ⊗ₘ (Ev)) := by
  have he := cellJVacE_wordNat M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw h_vv lxfer c
  exact Detectors.Alpha.DetectorFamily.WordNat.tensor he he

set_option maxHeartbeats 400000 in
/-- **`Λ` on the first of two host letters is natural for the lift detectors.** -/
theorem cellJLambdaW_wordNat (c : Fine.FineCut d.conjMirror)
    (hv : CellJVacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer) :
    (PFam).WordNat (U := .tensor cellHostLetterW cellHostLetterW) (V := .tensor cellHostLetterW cellHostLetterW)
      ((Lam) ▷ (Co)) := by
  have hΛ := cellJLambda_wordNat M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw h_vv lxfer hVe hpe hVz c hv
  have h := Detectors.Alpha.DetectorFamily.WordNat.tensor hΛ (Detectors.Alpha.DetectorFamily.WordNat.id cellHostLetterW)
  rw [MonoidalCategory.tensorHom_id] at h
  exact h

set_option maxHeartbeats 1000000 in
/-- **The diagonal of the centre at the cell is natural for the lift detectors** (Lemmas 15.16 and 15.17): it is
composed of the host unit, the adjoint of the host product, the vacuum and `Λ`, each natural. -/
theorem cellJDiag_wordNat (c : Fine.FineCut d.conjMirror)
    (hv : CellJVacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer) :
    (PFam).WordNat (U := .unit) (V := .tensor cellHostLetterW cellHostLetterW)
      (cellJDiag M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer
        hVe hpe hVz) := by
  have hη := cellJHostUnit_wordNat M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw h_vv lxfer
  have hA := cellJHostComul_wordNat M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
    r₀ hr₀ hw h_vv lxfer hVe hpe hVz
  have hB := cellJVacE2_wordNat M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw h_vv lxfer c
  have hC := cellJLambdaW_wordNat M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw h_vv lxfer hVe hpe hVz c hv
  have h := Detectors.Alpha.DetectorFamily.WordNat.comp
    (Detectors.Alpha.DetectorFamily.WordNat.comp hη (Detectors.Alpha.DetectorFamily.WordNat.comp hA hB)) hC
  exact h

set_option maxHeartbeats 400000 in
/-- **The counit contraction of the second host letter followed by the unit is natural for the lift detectors.** -/
theorem cellJUnitCut_wordNat :
    (PFam).WordNat (U := .tensor cellHostLetterW cellHostLetterW) (V := .tensor cellHostLetterW cellHostLetterW)
      ((Co) ◁ ((EDagC).adjoint (etaC) ≫ (etaC))) := by
  have hη := cellJHostUnit_wordNat M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw h_vv lxfer
  have h := Detectors.Alpha.DetectorFamily.WordNat.tensor (Detectors.Alpha.DetectorFamily.WordNat.id cellHostLetterW)
    (Detectors.Alpha.DetectorFamily.WordNat.comp (Detectors.Alpha.DetectorFamily.WordNat.adjoint hη) hη)
  rw [MonoidalCategory.id_tensorHom] at h
  exact h

end SymPlGH.Evaluation.Odd.Record
