module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellColumnChartBase
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The product of the middle pair is the right action on the second letter (Lemma 15.17)

Lemma 15.17 (the cups and caps of the wire).

On the words over the alphabet of the cell, the product `(dᵛ d)(dᵛ d) → dᵛ d` of the middle pair, the cap of `d` with
`dᵛ` on the two middle letters, is the associator followed by `dᵛ` whiskered with the right action of the pair on `d`:

* `RNatCell.cellPairMid_eq_rightAct`: `cellPairMid = α ≫ (dᵛ ◁ cellRightActD)`;
* `RNatCell.cellPhi_eq_rightAct`: the chart of the two blocks through the passage is the passage, the charts of the two
  blocks, the associator and `dᵛ ◁ cellRightActD`.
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.LObjY Notation.AlphY Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2
  Notation.HutY_2 Notation.StrandY_2


set_option hygiene false in

/-- The comparisons of `dᵛ d dᵛ d` split as `(dᵛ d)(dᵛ d)` and reassociated, then rejoined at `d dᵛ d` and split at
`(d dᵛ) d`, are the split at `dᵛ (d dᵛ d)` followed by the split at `(d dᵛ) d`. -/
theorem pairMid_appendIso_assoc :
    ((ExtCY).appendIso [false, true] [false, true]).hom ≫
        (((ExtCY).appendIso [false] [true]).hom ▷ (ExtCY).wordObj [false, true]) ≫ (α_ _ _ _).hom ≫
        ((ExtCY).wordObj [false] ◁ ((ExtCY).appendIso [true] [false, true]).inv) ≫
        ((ExtCY).wordObj [false] ◁ ((ExtCY).appendIso [true, false] [true]).hom) =
      ((ExtCY).appendIso [false] [true, false, true]).hom ≫
        ((ExtCY).wordObj [false] ◁ ((ExtCY).appendIso [true, false] [true]).hom) := by
  simp only [Chains.ChainData.appendIso, Chains.ChainData.appendHom, Chains.ChainData.appendInv,
    Chains.ChainData.wordObj, List.cons_append, List.nil_append]
  monoidal

/-- **The product of the middle pair is the right action of the pair on the second letter**:
`cellPairMid = α ≫ (dᵛ ◁ cellRightActD)` on the words over the alphabet of the cell. -/
theorem cellPairMid_eq_rightAct :
    cellPairMid Y = (α_ (wireListWord Y [false]) (wireListWord Y [true])
      (wireListWord Y [false] ⊗ wireListWord Y [true])).hom ≫ (wireListWord Y [false] ◁ cellRightActD Y) := by
  apply InducedCategory.hom_ext
  apply Detectors.Alpha.Realized.realize_injective (AlphY)
  have e1 := realize_cellPairMid Y
  have e2 := Detectors.Alpha.Realized.realize_comp (AlphY) (α_ (wireListWord Y [false]) (wireListWord Y [true])
      (wireListWord Y [false] ⊗ wireListWord Y [true])).hom.hom (wireListWord Y [false] ◁ cellRightActD Y).hom
  have e3 := realize_associator_hom_wire Y (U := wireListWord Y [false]) (V := wireListWord Y [true])
    (W := wireListWord Y [false] ⊗ wireListWord Y [true]) (wireListWord_wire Y [false]) (wireListWord_wire Y [true])
    ⟨wireListWord_wire Y [false], wireListWord_wire Y [true]⟩
  have e4 : (AlphY).realize (wireListWord Y [false] ◁ cellRightActD Y).hom =
      ((ExtCY).appendIso [false] [true, false, true]).hom ≫
        ((ExtCY).wordObj [false] ◁ (AlphY).realize (cellRightActD Y).hom) ≫
          ((ExtCY).appendIso [false] [true]).inv :=
    realize_whiskerLeft_of_rproj (AlphY) (rproj_wire Y (wireListWord_wire Y [false])) (cellRightActD Y).hom
  have e5 := realize_cellRightActD Y
  have e45 : (AlphY).realize (wireListWord Y [false] ◁ cellRightActD Y).hom =
      ((ExtCY).appendIso [false] [true, false, true]).hom ≫
        ((ExtCY).wordObj [false] ◁ (eqToHom (congrArg (ExtCY).wordObj (rword_rightActD Y)) ≫ rightWireD Y ≫
          eqToHom (congrArg (ExtCY).wordObj (rword_dR Y)).symm)) ≫ ((ExtCY).appendIso [false] [true]).inv :=
    e4.trans (congrArg (fun z => ((ExtCY).appendIso [false] [true, false, true]).hom ≫
      ((ExtCY).wordObj [false] ◁ z) ≫ ((ExtCY).appendIso [false] [true]).inv) e5)
  refine e1.trans (Eq.trans ?_ (e2.trans (congrArg₂ (· ≫ ·) e3 e45)).symm)
  show 𝟙 _ ≫ (((ExtCY).appendIso [false] [true, false, true]).hom ≫
      (𝟙 ((ExtCY).wordObj [false]) ⊗ₘ (((ExtCY).appendIso [true, false] [true]).hom ≫
        (capWireT Y ⊗ₘ 𝟙 ((ExtCY).wordObj [true])) ≫ ((ExtCY).appendIso [] [true]).inv)) ≫
      ((ExtCY).appendIso [false] [true]).inv) ≫ 𝟙 _ =
    (((ExtCY).appendIso [false, true] [false, true]).hom ≫
        (((ExtCY).appendIso [false] [true]).hom ▷ (ExtCY).wordObj [false, true]) ≫ (α_ _ _ _).hom ≫
        ((ExtCY).wordObj [false] ◁ ((ExtCY).appendIso [true] [false, true]).inv) ≫
        ((ExtCY).appendIso [false] [true, false, true]).inv) ≫
      (((ExtCY).appendIso [false] [true, false, true]).hom ≫
        ((ExtCY).wordObj [false] ◁ (𝟙 _ ≫ (((ExtCY).appendIso [true, false] [true]).hom ≫
          (capWireT Y ⊗ₘ 𝟙 ((ExtCY).wordObj [true])) ≫ ((ExtCY).appendIso [] [true]).inv) ≫ 𝟙 _)) ≫
        ((ExtCY).appendIso [false] [true]).inv)
  simp only [Category.id_comp, Category.comp_id]
  have ea := pairMid_appendIso_assoc Y
  simp only [MonoidalCategory.id_tensorHom, Category.assoc, Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp]
  exact ((reassoc_of% ea) _).symm

end RNatCell

end SymPlGH.Evaluation.Odd.Record
