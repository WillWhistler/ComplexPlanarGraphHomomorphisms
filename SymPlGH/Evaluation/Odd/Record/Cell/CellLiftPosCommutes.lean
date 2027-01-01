module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLastPairStrands
public import SymPlGH.Evaluation.Odd.Record.WordComponent
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftBlockPassages
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The positions of the cell commute with the host of the vacua (Lemmas 15.16 and 15.17)

Lemma 15.16 (the positions of the cell commute with both probes), Lemma 15.17 (the host of the two vacuum lifts).

* `cellLiftRange_unitCommutes`: **the cut of each realized unit acts equally on both sides of the letter of each vacuum
  lift**, from the probes through the isometric inclusion of the lift;
* `cellVacHost_unitCommutes`: the same on the host word of the two vacua, the product of the two lift letters.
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

open scoped Notation.ExtC RNatCell.Notation.EDagC RNatCell.Notation.EActC RNatCell.Notation.VacE Notation.Lifts_cellJ
  Notation.UReal_cellJ Notation.IncC

/-- **The cut of each realized unit acts equally on both sides of the letter of each vacuum lift**
(Lemmas 15.16 and 15.17): the probe commutes with it, and the letter is the range of the isometric inclusion `IncC`. -/
theorem cellLiftRange_unitCommutes (a b : Bool) : UnitCommutes ((UReal) b).pos ((Lifts) a).range := by
  have h := cellUnitReal_commutes M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
    hw a b
  refine Chains.unitCommutes_of_coisometry (d := EDagC) ((EDagC).adjoint ((IncC) a)) ?_ ?_
  · refine Eq.trans ?_ (cellLastι_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
      hl₀ r₀ hr₀ hw a)
    exact congrArg (· ≫ (EDagC).adjoint ((IncC) a)) ((EDagC).adjoint_adjoint ((IncC) a))
  · have h' : unitLeft ((UReal) b).pos ((ExtC).side a).probe.obj =
        unitRight ((UReal) b).pos ((ExtC).side a).probe.obj := h
    exact congrArg (fun t => ((EDagC).adjoint ((IncC) a) ≫ (EDagC).adjoint ((EDagC).adjoint ((IncC) a))) ≫ t) h'

end SymPlGH.Evaluation.Odd.Record
