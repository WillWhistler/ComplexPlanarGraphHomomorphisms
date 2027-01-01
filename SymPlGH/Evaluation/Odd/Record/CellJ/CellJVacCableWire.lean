module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJHost
public import SymPlGH.Evaluation.Odd.Record.Cut.CutHostChart
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The passage of the vacuum through the host is the restriction of the wire cable (Section 15)

Lemma 15.17 (the crossed centralizer through the passage `c` of the vacuum through the
host), Section 15 (this realises `Q` inside an independent word on `W` and `Wᵛ` by an actual
isometric inclusion), Lemma 15.17 (the passage through a word is the cable of the passages through
its letters).

* `Passage.Relates.tensorLeft`: intertwining is kept by the passage of a tensor product;
* `ChainData.tensorLeft_cablePassage_map`: passing a tensor product through a word letter by letter of the word or
  factor by factor gives the same map;
* `cellJVacCable_relates`: **the passage of the vacuum through the host**, the one in the projection `Λ`
  (`cellLambda`), is intertwined by the realization inclusion of the host word with the cable, through the
  realization word, of the passages of the two vacuum lifts through `W` and `Wᵛ`: the passages of the host through
  the wire letters (`cellHost_wire_lifts`).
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

/-- **Intertwining is kept by the passage of a tensor product.** -/
theorem Relates.tensorLeft {A B Z Z' : C} {p : Passage d A Z} {p' : Passage d A Z'} {q : Passage d B Z}
    {q' : Passage d B Z'} {g : Z ⟶ Z'} (hp : p.Relates p' g) (hq : q.Relates q' g) :
    (p.tensorLeft q).Relates (p'.tensorLeft q') g := by
  unfold Relates at *
  simp only [Passage.tensorLeft, MonoidalCategory.tensor_whiskerLeft, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, hq, MonoidalCategory.whiskerLeft_comp_assoc,
    MonoidalCategory.associator_inv_naturality_middle_assoc, ← MonoidalCategory.comp_whiskerRight_assoc, hp,
    MonoidalCategory.comp_whiskerRight_assoc, MonoidalCategory.associator_naturality_left]

/-- Intertwining depends only on the maps of the passages. -/
theorem Relates.of_map_eq {X A B : C} {p : Passage d X A} {q q' : Passage d X B} {g : A ⟶ B}
    (h : p.Relates q g) (hq : q.map = q'.map) : p.Relates q' g := by
  unfold Relates at *
  rw [← hq]
  exact h

end SymPlGH.Evaluation.Odd.Structure.Passage

namespace SymPlGH.Evaluation.Odd.Chains.ChainData

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d} (D : ChainData d act)

/-- **A tensor product passes a word factor by factor or letter by letter alike.** -/
theorem tensorLeft_cablePassage_map {A B : C} (p : ∀ b, Passage d A (D.letter b)) (q : ∀ b, Passage d B (D.letter b)) :
    ∀ T, ((D.cablePassage p T).tensorLeft (D.cablePassage q T)).map =
      (D.cablePassage (fun b => (p b).tensorLeft (q b)) T).map
  | [] => by
    simp only [ChainData.cablePassage, Passage.tensorLeft, Passage.throughUnit]
    monoidal
  | b :: T => by
    refine (tensorLeft_cable_cable (p b) (D.cablePassage p T) (q b) (D.cablePassage q T)).trans ?_
    simp only [ChainData.cablePassage, Passage.cable]
    rw [tensorLeft_cablePassage_map p q T]

end SymPlGH.Evaluation.Odd.Chains.ChainData

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open SymPlGH.Evaluation.Odd.Detectors.LiftDagger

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

open scoped Notation.Pre Notation.Shc Notation.actc Notation.rlc Notation.ExtC Notation.EDagC Notation.EActC_3
  Notation.PLift Notation.Lifts_cellJ RNatCell.Notation.VacE Notation.IncC Notation.Law Notation.Fam Notation.CrossE
  RNatCell.Notation.XC_2 Notation.Qo Notation.Po_cellJ Notation.Co Notation.UReal_cellJ
set_option hygiene false in
local notation "AFam" => Detectors.Alpha.liftAlphabet (D := ExtC) (S := (ExtC).side) (side := id)
  (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract)
  (cellLastLift_fix M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)

end SymPlGH.Evaluation.Odd.Record
