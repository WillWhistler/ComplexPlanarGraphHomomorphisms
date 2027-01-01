module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLiveUnitColumn
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedPointRelUnitsPass
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairFirstRel
public import SymPlGH.Evaluation.Odd.Codes.RelUnitSum
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Whole.Notation

/-!
# The heads at the relative units of the comparison codes of the whole bundle (Lemma 15.17)

Lemma 15.17 (the relative units; the pairs of points sum to the unit of the one-slot algebra),
Lemma 15.17 (the opened code is the whole bundle), Lemma 15.17 (the legs act at the copied pin).

At the codes of the cell with the whole bundles as comparison codes (`CellDiagData.ofWhole`):

* `whole_relUnit_sum`: the scaled relative units sum to the unit of the code, `Σ_p e_p = η`, from the relative left
  action `E L_(e_p) = D_p E` (`whole_relLeft`), `P = 1` and the isometry `E` (`relUnit_sum_of_rel`);
* `jHostLegs_offPin`: the scaled action by the legs of the chart of the host letters vanishes off the copied point
  pair (`jLegs_dead`);
* `whole_relUnit_heads`: **`ρ(e_t) = F_t`**: for the action `ρ` of the comparison codes by `c` times these legs, a
  place action, and relative units natural from an old pair passage `B` to the passage of the code through the first
  letter of the pair, `Σ_x (e_t)_x ρ_x = B_(o t) ⊗ 1` (`openedPointAction_relUnit_of_passUnit`, with the unit law of
  the first-letter passage `sortsLeftD_pairFirst_unit`; no condition on the rows of `B`);
* `wholeHead_eq_relUnit_zero`, `wholeHead_eq_relUnit_one`: **the head `F_t` is `ρ(e_t)`** at the two comparison
  codes, with the old pair passages through the first letters `W_(N−1)` (pair `0`) and `V_(N−1)` (pair `1`)
  (`sortsLeftD_pairFirst_rel_zero`, `sortsLeftD_pairFirst_rel_one`).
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.XW Notation.kcW_DdW_etc

/-- **The scaled action by the legs of the chart of the host letters vanishes off the copied point pair**
(Lemma 15.17). -/
theorem jHostLegs_offPin {Dt : RNatSort → OpenedCode S}
    (hw : ∀ j, (Dt (RNatSort.comp j)).word = keptWord Y ((XW) ⊗ (XW))) (c : ℂ) (j : Fin 2) (t : oneSlotPt S)
    (v : WordIdx (fun _ : Fin (Charged.dLetters period) => q) (Dt (RNatSort.comp j)).word) (ht : t ≠ cellPairPt S) :
    c • Y.cellLegsAct Dt Y.jHostChartW hw j (t, v) = 0 := by
  have hx : (cellPinProdE Y (hw j) (t, v)).1 ≠ cellPairPt S := by
    rw [cellPinProdE_fst_of_eq Y (hw j) (t, v)]
    exact ht
  have e := Y.jLegs_dead hw j (cellPinProdE Y (hw j) (t, v)) hx
  rw [Equiv.symm_apply_apply] at e
  rw [e, smul_zero]

variable (hper : 2 < period) (sc : RNatSort → CellSortCode Y)

/-- **The scaled relative units of a comparison code of the whole bundle sum to its unit** (Lemma 15.17):
`Σ_p e_p = η`. -/
theorem whole_relUnit_sum (j : Fin 2) (x : (DtW (.comp j)).code.H) :
    ∑ p, Y.sortsRelD hper sc kcW DdW (.comp j) x p = (DtW (.comp j)).code.η x () :=
  relUnit_sum_of_rel (DtW (.comp j)).code (DtW (.comp j)).emb (DtW (.comp j)).embIso
    (fun h p => Y.sortsRelD hper sc kcW DdW (.comp j) h p) (fun p => Y.whole_relLeft hper sc j p)
    (fun p => by rw [Y.sortsLeftD_code_P hper sc kcW DdW (.comp j), Matrix.one_mul]) x

/-- **`ρ(e_t) = F_t` at the whole bundle**: the action of a comparison code by `c` times the legs of
the chart of the host letters, read at the scaled relative unit `e_t`, is the head `B_(o t) ⊗ 1` at the copied point
pair `o`. -/
theorem whole_relUnit_heads (L : CrossLaws (DtW))
    (hw : ∀ j, ((DtW) (RNatSort.comp j)).word = keptWord Y ((XW) ⊗ (XW))) (c : ℂ) (j : Fin 2)
    (B : Matrix (Fin q × (S.outer.X false × S.outer.X true)) ((S.outer.X false × S.outer.X true) × Fin q) ℂ)
    (hpass : MatrixPassNatural B
      ((pairFirstCarrier period (openedNewCodes (DtW) L).V' (openedNewCodes (DtW) L).W' j).pass
        (Sum.inr (RNatSort.comp j))) (Y.sortsRelD hper sc kcW DdW (.comp j)))
    (hρ : ((openedNewCodes (DtW) L).family.code (Sum.inr (RNatSort.comp j))).PlaceAction
      (openedPointAction (DtW) L (fun j x => c • Y.cellLegsAct (DtW) Y.jHostChartW hw j x) j))
    (t : S.outer.X false × S.outer.X true) :
    ∑ x, Y.sortsRelD hper sc kcW DdW (.comp j) x t •
        placeSlice (openedPointAction (DtW) L (fun j x => c • Y.cellLegsAct (DtW) Y.jHostChartW hw j x) j) x =
      passageBlock B (cellPairPt S) t ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ) :=
  openedPointAction_relUnit_of_passUnit (Dt := DtW) (L := L)
    (fun j x => c • Y.cellLegsAct (DtW) Y.jHostChartW hw j x) j B (Y.sortsRelD hper sc kcW DdW (.comp j))
    (cellPairPt S) hpass (fun t v ht => Y.jHostLegs_offPin hw c j t v ht) (fun p => Y.whole_relLeft hper sc j p)
    (Y.sortsLeftD_code_P hper sc kcW DdW (.comp j)) (Y.whole_relUnit_sum hper sc j) hρ.unit
    (Y.sortsLeftD_pairFirst_unit hper sc kcW DdW L j (.comp j)) t

/-- **The head of the pair `0` is the action at the relative unit**: `F_t = ρ(e_t)` with
`F_t = B_(o t) ⊗ 1`, `B` the pair passage through the left carrier `W_(N−1)` of the first letter `l(L, −1)`. -/
theorem wholeHead_eq_relUnit_zero (L : CrossLaws (DtW))
    (hw : ∀ j, ((DtW) (RNatSort.comp j)).word = keptWord Y ((XW) ⊗ (XW))) (c : ℂ)
    (hρ : ((openedNewCodes (DtW) L).family.code (Sum.inr (RNatSort.comp 0))).PlaceAction
      (openedPointAction (DtW) L (fun j x => c • Y.cellLegsAct (DtW) Y.jHostChartW hw j x) 0))
    (t : S.outer.X false × S.outer.X true) :
    passageBlock (pairPassage (chargedDCarrier period S.V S.W
        (shoreDLetter period (SymPlGH.Evaluation.Odd.Record.wireLetter true))))
        (cellPairPt S) t ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ) =
      ∑ x, Y.sortsRelD hper sc kcW DdW (.comp 0) x t •
        placeSlice (openedPointAction (DtW) L (fun j x => c • Y.cellLegsAct (DtW) Y.jHostChartW hw j x) 0) x :=
  (Y.whole_relUnit_heads hper sc L hw c 0 _ (Y.sortsLeftD_pairFirst_rel_zero hper sc kcW DdW L (.comp 0)) hρ t).symm

/-- **The head of the pair `1` is the action at the relative unit**: `F_t = ρ(e_t)` with
`F_t = B_(o t) ⊗ 1`, `B` the pair passage through the right carrier `V_(N−1)` of the first letter `l(R, 1)`. -/
theorem wholeHead_eq_relUnit_one (L : CrossLaws (DtW))
    (hw : ∀ j, ((DtW) (RNatSort.comp j)).word = keptWord Y ((XW) ⊗ (XW))) (c : ℂ)
    (hρ : ((openedNewCodes (DtW) L).family.code (Sum.inr (RNatSort.comp 1))).PlaceAction
      (openedPointAction (DtW) L (fun j x => c • Y.cellLegsAct (DtW) Y.jHostChartW hw j x) 1))
    (t : S.outer.X false × S.outer.X true) :
    passageBlock (pairPassage (S.V (Charged.KeptGrade.last period).1)) (cellPairPt S) t ⊗ₖ
        (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ) =
      ∑ x, Y.sortsRelD hper sc kcW DdW (.comp 1) x t •
        placeSlice (openedPointAction (DtW) L (fun j x => c • Y.cellLegsAct (DtW) Y.jHostChartW hw j x) 1) x :=
  (Y.whole_relUnit_heads hper sc L hw c 1 _ (Y.sortsLeftD_pairFirst_rel_one hper sc kcW DdW L 1) hρ t).symm

end RNatCell

end SymPlGH.Evaluation.Odd.Record
