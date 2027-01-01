module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamVacLaws
public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacProjRule
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Shore.Notation

/-!
# The projection rule of the one-letter vacuum lifts at every shore of the family (Section 15)

Lemma 15.16 (the projection rule of the word passages of a lift at the idempotent multiples of realisable maps;
the padded densities pass on the vacuum range), Lemma 15.17 (the projection rule for every lift and every realisable
projection).

At a full corner (`V Vᴴ = 1`), on the chain datum of a cell `c₀` with the projection letters (`famExt`), the word
passages of the one-letter vacuum lift at every shore are natural for every idempotent multiple of a supported actual
map of the words in the wire over the joint opening: `PaddingPresentations.projRule_of_reads` with the readings of the
vacuum and the vacuum reads at `P¹` used for the anchor laws.

* `famVacLift_projRule_inl`, `famVacLift_projRule_inr`, `famVacLift_projRule`: **the projection rule of the vacuum lift
  of every shore**.
-/

@[expose] public section


noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open SymPlGH.Evaluation.Odd.Detectors (stateCol paddedBent)
open SymPlGH.Evaluation.Odd.Detectors.Alpha (AnchorLaw)
open SymPlGH.Evaluation.Odd.Detectors.Density (tens tens' vecOf)
open scoped Kronecker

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

local notation "Fm" => M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv

local notation "Act" => pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite

local notation "Pad" => famPadding M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots

local notation "Cut" => famCut M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR

local notation "CutPass" => famCutPass M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR

local notation "Cutι" => famCutι M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR

local notation "rlf" => famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw

variable (c₀ : Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hL ×
  Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hR)

open scoped Notation.Ext Notation.Sides Notation.VacLift Notation.VacE

/-! ### The left shores -/

section Left

variable (j : Fin (M.outerFamily.slotCount O.sort true))

include l₀ hl₀ r₀ hr₀ h_vv in
/-- **The projection rule of the word passages of the vacuum lift at a left shore of the family** (Lemma 15.16). -/
theorem famVacLift_projRule_inl (lxfer : LocalToFine D period M.X hl hr) {T : List Bool}
    {A : (Ext).wordObj T ⟶ (Ext).wordObj T}
    (hA : A ∈ (ReadWords.extAct (Fm).toShores.read (fun a => (rlf a).base) (fun a => (rlf a).j)
      (fun a => (rlf a).iso) (fun a => (rlf a).proj)).actual) (t : ℂ) (idem : (t • A) ≫ (t • A) = t • A) :
    Detectors.WordNatural ((VacLift) (.inl j)).wordPassage (t • A) :=
  Detectors.PaddingPresentations.projRule_of_reads (s := (Sides) (.inl j)) ((Pad) (.inl j)) ((VacLift) (.inl j))
    (famLeft_presCommute M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots j)
    (famLeft_mateUnitary M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
      c₀ j)
    (Φ := famVacΦL M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots j)
    (Detectors.unitorConj_adjoint (Coord.hom_ext (d.vacuumProj_hermitian false).eq))
    (Detectors.unitorConj_idem (Coord.hom_ext (d.vacuumProj_idem false).eq))
    (famVacLift_readsL_inl M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ j)
    (famVacLift_readsR_inl M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ j)
    (Detectors.PaddingPresentations.vacuumReads_power_one ((Sides) (.inl j)) ((Pad) (.inl j))
      (fun T => (Ext).cablePassage ((Sides) (.inl j)).letterPassage T)
      (famLeft_vacuumReadsOne M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
        hw h_vv c₀ j lxfer))
    hA t idem

end Left

section Mirror

variable (l : Fin (M.outerFamily.slotCount O.sort false))

include l₀ hl₀ r₀ hr₀ h_vv in
/-- **The projection rule of the word passages of the vacuum lift at a mirror shore of the family** (Lemma 15.16, the
mirror statement). -/
theorem famVacLift_projRule_inr (lxfer : LocalToFine D period M.X hl hr) {T : List Bool}
    {A : (Ext).wordObj T ⟶ (Ext).wordObj T}
    (hA : A ∈ (ReadWords.extAct (Fm).toShores.read (fun a => (rlf a).base) (fun a => (rlf a).j)
      (fun a => (rlf a).iso) (fun a => (rlf a).proj)).actual) (t : ℂ) (idem : (t • A) ≫ (t • A) = t • A) :
    Detectors.WordNatural ((VacLift) (.inr l)).wordPassage (t • A) :=
  Detectors.PaddingPresentations.projRule_of_reads (s := (Sides) (.inr l)) ((Pad) (.inr l)) ((VacLift) (.inr l))
    (famRight_presCommute M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l)
    (famRight_mateUnitary M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
      c₀ l)
    (Φ := famVacΦR M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l)
    (Detectors.unitorConj_adjoint (Coord.hom_ext (d.vacuumProj_hermitian true).eq))
    (Detectors.unitorConj_idem (Coord.hom_ext (d.vacuumProj_idem true).eq))
    (famVacLift_readsL_inr M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ l)
    (famVacLift_readsR_inr M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ l)
    (Detectors.PaddingPresentations.vacuumReads_power_one ((Sides) (.inr l)) ((Pad) (.inr l))
      (fun T => (Ext).cablePassage ((Sides) (.inr l)).letterPassage T)
      (famRight_vacuumReadsOne M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
        hw h_vv c₀ l lxfer))
    hA t idem

end Mirror

include l₀ hl₀ r₀ hr₀ h_vv in
/-- **The projection rule of the word passages of the one-letter vacuum lifts at every shore of the family**
(Section 15): natural for every idempotent multiple of a supported actual map of the words in the wire over
the joint opening. -/
theorem famVacLift_projRule (lxfer : LocalToFine D period M.X hl hr) (k : Fin (Fm).hR ⊕ Fin (Fm).hL) {T : List Bool}
    {A : (Ext).wordObj T ⟶ (Ext).wordObj T}
    (hA : A ∈ (ReadWords.extAct (Fm).toShores.read (fun a => (rlf a).base) (fun a => (rlf a).j)
      (fun a => (rlf a).iso) (fun a => (rlf a).proj)).actual) (t : ℂ) (idem : (t • A) ≫ (t • A) = t • A) :
    Detectors.WordNatural ((VacLift) k).wordPassage (t • A) := by
  cases k with
  | inl j =>
    exact famVacLift_projRule_inl M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
      hr₀ hw h_vv c₀ j lxfer hA t idem
  | inr l =>
    exact famVacLift_projRule_inr M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
      hr₀ hw h_vv c₀ l lxfer hA t idem

end SymPlGH.Evaluation.Odd.Record
