module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacSelf
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJVacCableWire
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The self-passage of the vacuum at the cell is the restriction of the wire cable (Lemma 15.16)

Lemma 15.16 (the self-passage of the vacuum is the cable of the strands through the host),
Section 15 (the realization of a word inside an independent word on `W` and `Wᵛ`), Lemma 15.17.

`cellVacSelf_relates`: the self-passage of the twisted vacuum at the cell (`cellLastHostN_self_map`), read in the
bimodules, is intertwined by the realization inclusion of the host word with the cable, through the realization word,
of the passages of the two vacuum lifts through `W` and `Wᵛ`, the passages of the host through the wire letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Structure.Passage

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- Intertwining depends only on the map of the first passage. -/
theorem Relates.of_map_eq_left {X A B : C} {p p' : Passage d X A} {q : Passage d X B} {g : A ⟶ B}
    (h : p'.Relates q g) (hp : p.map = p'.map) : p.Relates q g := by
  unfold Relates at *
  rw [hp]
  exact h

end SymPlGH.Evaluation.Odd.Structure.Passage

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
  (vacLaw : ∀ x, Detectors.Alpha.AnchorLaw
    ((cellVacLift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      x).wordPassage))
  (symm : Detectors.Alpha.LiftSymm
    (D := cellExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (S := (cellExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw).side)
    (side := id)
    (fun k => (cellUnitReal M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      k).toReal)
    (cellVacLift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw))

open scoped Notation.ExtC Notation.Pre Notation.Lifts_cellJ Notation.UReal_cellJ Notation.Fix_cellJ Notation.Hut_cellJ
  RNatCell.Notation.BraidedN RNatCell.Notation.HostN Notation.IncC RNatCell.Notation.VacU RNatCell.Notation.IotaU
  RNatCell.Notation.PassW RNatCell.Notation.PassWd

set_option hygiene false in
local notation "FamV" => Detectors.Alpha.liftFamily (D := ExtC) (S := (ExtC).side) (side := id)
  (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract) (Fix)
  (Hut) vacLaw
set_option hygiene false in
local notation "AFamV" => Detectors.Alpha.liftAlphabet (D := ExtC) (S := (ExtC).side) (side := id)
  (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract) (Fix)

/-- **The self-passage of the vacuum at the cell is the restriction of the wire cable** (Lemma 15.16):
the realization inclusion of the host word intertwines the self-passage of the twisted vacuum with the cable, through
the realization word, of the passages of the two vacuum lifts through `W` and `Wᵛ`. -/
theorem cellVacSelf_relates :
    (Detectors.Alpha.areadPassage (BraidedN).hostCable).Relates
      ((ExtC).cablePassage (fun b => (((Lifts) true).letterPassage b).tensorLeft (((Lifts) false).letterPassage b))
        ((AFamV).rword (FreeMonoidalCategory.of (.inr (.inr true)) ⊗ FreeMonoidalCategory.of (.inr (.inr false)))))
      ((AFamV).rincl (FreeMonoidalCategory.of (.inr (.inr true)) ⊗ FreeMonoidalCategory.of (.inr (.inr false)))) := by
  have h := fun k => Detectors.Alpha.Realized.relates_rincl _ ((FamV).rule k)
    (FreeMonoidalCategory.of (.inr (.inr true)) ⊗ FreeMonoidalCategory.of (.inr (.inr false)))
  refine Passage.Relates.of_map_eq_left ((Passage.Relates.tensorLeft (h true) (h false)).of_map_eq
    ((ExtC).tensorLeft_cablePassage_map _ _ _)) ?_
  rfl

end SymPlGH.Evaluation.Odd.Record
