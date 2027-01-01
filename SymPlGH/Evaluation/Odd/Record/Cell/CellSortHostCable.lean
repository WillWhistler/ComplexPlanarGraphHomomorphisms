module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeCutBridge
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTreeHostCable
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The cut crossing of a sort code is the cable of the code carried along its realization (Lemma 15.17)

Lemma 15.17 (a code of the cell read on the word of its realization list; the passage of a
word through a word is the cable of the passages through its letters), Section 15 (the
realization of the word of a code in the word of its realization list is an isometric inclusion).

For a code `c` of the cell on a word `U` with projection `e` and passages `π b` through the letters, realized on the
word of its realization list along the isometry `ι` (`sortIota`), the crossing of the realized code through a tree of
letters cut by its projection, `(Π ▷ T) ≫ cab x` with the passages cut by `Π` at their outputs (the cut crossing
`RealizedCode.cutCab x` of the realized code), is the host cable of the code (`RNatCell.treeHostCab`) carried along
`ι` (`RNatCell.sortCutCab_conj`; as maps of words over the alphabet of the cell `RNatCell.sortCutCab_conjW`). So the
cut crossing forms a square with a map of trees of letters exactly when the host cable does
(`RNatCell.treeHostCab_square`, `RNatCell.sortCutCab_square_of_host`).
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.EDagY Notation.LObjY Notation.AWY Notation.RY

variable (c : Y.CellSortCode)

/-- The projection of a code of the cell is idempotent, in the ambient. -/
theorem sortCode_e_idem : c.e.hom ≫ c.e.hom = c.e.hom :=
  congrArg InducedCategory.Hom.hom (CellWordCode.e_idem c.K)

/-- The host cable of a code of the cell is fixed by its projection at the output, in the ambient. -/
theorem sortHostCab_cut (x : WireTree) :
    (treeHostCab Y c.Pw x).hom ≫ (Y.treeObj x ◁ c.e.hom) = (treeHostCab Y c.Pw x).hom :=
  congrArg InducedCategory.Hom.hom (treeHostCab_cut Y c.Pw (CellWordCode.e_idem c.K) x)

set_option maxHeartbeats 460000 in
/-- **The crossing of a code of the cell through a tree of letters, cut by its projection, is its host cable carried
along the realization of its word** (Lemma 15.17): `(Π ▷ T) ≫ cab x = (ιᴴ ▷ T) ≫ hostCab x ≫ (T ◁ ι)`. -/
theorem sortCutCab_conj : ∀ x : WireTree,
    ((Y.sortProj c).hom.hom ▷ Y.treeObj x) ≫ ((RY).cab (Y.sortCutPass c) x).hom.hom =
      ((EDagY).adjoint (Y.sortIota c).hom ▷ Y.treeObj x) ≫ (treeHostCab Y c.Pw x).hom ≫
        (Y.treeObj x ◁ (Y.sortIota c).hom)
  | .unit => isoCable_unit
  | .letter b => isoCable_letter (Y.sortIota_iso c) (Y.sortCode_e_idem c) _ (c.Pw.natE b)
  | .tensor x y => isoCable_tensor (Y.sortIota_iso c) (sortCutCab_conj x) (Y.sortHostCab_cut c x)
      (sortCutCab_conj y)

/-- **The crossing of a code of the cell through a tree of letters, cut by its projection, is its host cable carried
along the realization of its word** (Lemma 15.17), as maps of words over the alphabet of the cell:
`cutCab x = (ιᴴ ▷ T) ≫ hostCab x ≫ (T ◁ ι)`. -/
theorem sortCutCab_conjW (x : WireTree) :
    ((Y.sortProj c ▷ (RY).evalTree x) ≫ (RY).cab (Y.sortCutPass c) x).hom =
      ((AWY).adjoint (Y.sortIota c) ▷ ((RY).evalTree x).obj) ≫ treeHostCab Y c.Pw x ≫
        (((RY).evalTree x).obj ◁ Y.sortIota c) :=
  InducedCategory.hom_ext (Y.sortCutCab_conj c x)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
