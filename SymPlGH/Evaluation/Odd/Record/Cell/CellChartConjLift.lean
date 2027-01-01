module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartConjLift
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedActs
public import SymPlGH.Evaluation.Odd.Record.Cell.CellStrandSquares
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation

/-!
# The chart of a block is carried by the lifts with its slot-conjugate class (Section 15)

Lemma 15.16 (the anchor rule at the position of the cut), Lemma 15.17 (the leg `F_b` of a
block: the letter of its lift beside the unit of the other lift, then the chart of the host letters),
Lemma 15.17.

At the cell, for the chart `F_b` of the block `b` into the middle pair `W Wᵛ` (`RNatCell.cellChart`), with the
anchor the unscaled unit of the vacuum `b`:

* `anchor_rightUnitor`, `anchor_leftUnitor`, `comp_ract_of_ract₃`, `rightUnitors_tensor_inv_hom`, `comp_iso_comp`:
  the monoidal steps, in any monoidal category;
* `RNatCell.cellUnitWord_liftIncl`: the unscaled unit of a vacuum followed by the inclusion of its letter is the unit
  of the probe;
* `RNatCell.cellChart_anchor`: **the anchor of the chart is the anchor of the chart of the host letters**: the unit
  of the vacuum followed by `F_b` is the unit `ι` of the host followed by `χ`, read on `W Wᵛ`;
* `RNatCell.cellPadUnitors_rincl`, `RNatCell.realize_comp_cellPadUnitors`: reading `W Wᵛ` as the one-letter words
  does not change the realization;
* `RNatCell.cutState_cellChartAnchor`, `RNatCell.cellChartBack`, `RNatCell.cellChartAnchor_gram`,
  `RNatCell.jHostChartL_ract`, `RNatCell.realize_cellChart_ract`: the target anchor factors, its Gram with the map
  back is a nonzero multiple of the position, and the realization of `F_b` absorbs the position;
* `RNatCell.conjLift_cellChart`: **B2 at the chart of a block**: the realization of `F_b` and its slot-conjugate
  class are natural for the lifts of the cell.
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
open scoped Kronecker

open SymPlGH.Evaluation.Odd.Detectors.Alpha

section Anchor

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **The anchor of a map beside a unit, then through a pair of maps** (first factor): for `u ≫ i = p`,
`u' ≫ i' = p'`, `u ≫ (ρ⁻¹ ≫ (A ◁ u') ≫ (i ⊗ i') ≫ k) = (λ⁻¹ ≫ (p ⊗ p')) ≫ k`. -/
theorem anchor_rightUnitor {A B P Q Z : C} (u : 𝟙_ C ⟶ A) (u' : 𝟙_ C ⟶ B) (i : A ⟶ P) (i' : B ⟶ Q)
    (k : P ⊗ Q ⟶ Z) {p : 𝟙_ C ⟶ P} {p' : 𝟙_ C ⟶ Q} (h : u ≫ i = p) (h' : u' ≫ i' = p') :
    u ≫ ((ρ_ A).inv ≫ (A ◁ u') ≫ (i ⊗ₘ i') ≫ k) = ((λ_ (𝟙_ C)).inv ≫ (p ⊗ₘ p')) ≫ k := by
  rw [rightUnitor_inv_naturality_assoc, ← tensorHom_def_assoc, tensorHom_comp_tensorHom_assoc, h, h',
    unitors_inv_equal, Category.assoc]

/-- **The anchor of a map beside a unit, then through a pair of maps** (second factor): for `u ≫ i = p`,
`u' ≫ i' = p'`, `u' ≫ (λ⁻¹ ≫ (u ▷ B) ≫ (i ⊗ i') ≫ k) = (λ⁻¹ ≫ (p ⊗ p')) ≫ k`. -/
theorem anchor_leftUnitor {A B P Q Z : C} (u : 𝟙_ C ⟶ A) (u' : 𝟙_ C ⟶ B) (i : A ⟶ P) (i' : B ⟶ Q)
    (k : P ⊗ Q ⟶ Z) {p : 𝟙_ C ⟶ P} {p' : 𝟙_ C ⟶ Q} (h : u ≫ i = p) (h' : u' ≫ i' = p') :
    u' ≫ ((λ_ B).inv ≫ (u ▷ B) ≫ (i ⊗ₘ i') ≫ k) = ((λ_ (𝟙_ C)).inv ≫ (p ⊗ₘ p')) ≫ k := by
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, ← tensorHom_def_assoc,
    tensorHom_comp_tensorHom_assoc, h, h', Category.assoc]

/-- **The one-letter unitors of a pair are an isomorphism**: `(ρ⁻¹ ⊗ ρ⁻¹) ≫ (ρ ⊗ ρ) = 𝟙`. -/
theorem rightUnitors_tensor_inv_hom (P Q : C) :
    ((ρ_ P).inv ⊗ₘ (ρ_ Q).inv) ≫ ((ρ_ P).hom ⊗ₘ (ρ_ Q).hom) = 𝟙 _ := by
  rw [tensorHom_comp_tensorHom, Iso.inv_hom_id, Iso.inv_hom_id, MonoidalCategory.id_tensorHom_id]

/-- **A composite of three maps, then a map absorbing the right action of a closed arrow, then another map,
absorbs it.** -/
theorem comp_ract_of_ract₃ [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    {X₀ X₁ X₂ X Y' Z : C} (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂) (c : X₂ ⟶ X) (χ : X ⟶ Y') (pad : Y' ⟶ Z)
    (z : 𝟙_ C ⟶ 𝟙_ C) (h : χ ≫ ract z Y' = χ) :
    (a ≫ b ≫ c ≫ χ ≫ pad) ≫ ract z Z = a ≫ b ≫ c ≫ χ ≫ pad := by
  simp only [Category.assoc]
  rw [← ract_natural, ← Category.assoc χ, h]

/-- A map followed by an isomorphism and its inverse. -/
theorem comp_iso_comp {X₀ X Y' Z : C} (a : X₀ ⟶ X) (p : X ⟶ Y') (p' : Y' ⟶ X) (r : X ⟶ Z) (h : p ≫ p' = 𝟙 _) :
    (a ≫ p) ≫ (p' ≫ r) = a ≫ r := by
  rw [Category.assoc, ← Category.assoc p, h, Category.id_comp]

end Anchor

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.passcY Notation.BBY Notation.LObjY Notation.AlphY Notation.RngY
  Notation.ExtCY_2 Notation.CBaseY Notation.FullCY Notation.EActY Notation.CRY Notation.cellLiftOfExtY
  Notation.cellExtOfCompressY Notation.cellTransport_cellLiftOfExt_smulY Notation.realize_cellLiftOfExtY
  Notation.cellExtOfCompress_actualY Notation.cellExtOfCompress_smul_idemY Notation.cell_wordObj_coisoY
  Notation.cellExt_whiskerLeft_transportY Notation.cellExt_whiskerRight_transportY Notation.jCY Notation.DWY
  Notation.TrWY Notation.CompY Notation.CTY Notation.EDagY Notation.AWY Notation.CTinjY Notation.CTcompY Notation.CTadjY
  Notation.PosEY Notation.LPosY_ArgsY Notation.WLY Notation.eBY Notation.cSY Notation.padInclY Notation.VacY

/-! ### The anchor of the chart of a block -/

/-- **The unscaled unit of a vacuum followed by the inclusion of its letter is the unit of the probe.** -/
theorem cellUnitWord_liftIncl (b : Bool) : cellUnitWord Y b ≫ cellLiftIncl Y b = probeLetterUnit (Y := Y) b := by
  apply InducedCategory.hom_ext
  have h1 := ((VacY) b).unit
  have h2 := ((VacY) b).state
  exact (congrArg (fun t => t ≫ ((VacY) b).ι) h1).trans h2

/-- **The anchor of the chart of a block** (Lemma 15.17): the unscaled unit of the vacuum `b` followed by `F_b` is the
unit of the host followed by the chart of the host letters, read on the one-letter words of `W Wᵛ`. -/
theorem cellChart_anchor (b : Bool) :
    cellUnitWord Y b ≫ cellChart Y b = (hostLetterUnit (Y := Y) ≫ Y.jHostChartL) ≫ cellPadUnitors Y := by
  cases b
  · have a := anchor_leftUnitor (cellUnitWord Y true) (cellUnitWord Y false) (cellLiftIncl Y true)
      (cellLiftIncl Y false) (Y.jHostChartL ≫ cellPadUnitors Y) (cellUnitWord_liftIncl Y true)
      (cellUnitWord_liftIncl Y false)
    exact a.trans (Category.assoc _ _ _).symm
  · have a := anchor_rightUnitor (cellUnitWord Y true) (cellUnitWord Y false) (cellLiftIncl Y true)
      (cellLiftIncl Y false) (Y.jHostChartL ≫ cellPadUnitors Y) (cellUnitWord_liftIncl Y true)
      (cellUnitWord_liftIncl Y false)
    exact a.trans (Category.assoc _ _ _).symm

/-! ### The anchor read on the one-letter words -/

set_option maxHeartbeats 600000 in
/-- **The one-letter words of `W Wᵛ` realize as the letters**: the unitors followed by the realization of the
one-letter words are the realization of `W Wᵛ`. -/
theorem cellPadUnitors_rincl :
    (cellPadUnitors Y).hom ≫ (AlphY).rincl (wireListWord Y [false] ⊗ wireListWord Y [true]) =
      (AlphY).rincl (FreeMonoidalCategory.of (Sum.inl false) ⊗ FreeMonoidalCategory.of (Sum.inl true) :
        Detectors.Alpha.AWords (LObjY)) := by
  have e1 : (AlphY).rincl (wireListWord Y [false]) = 𝟙 _ := (rincl_wire Y [false]).trans (eqToHom_refl _ _)
  have e2 : (AlphY).rincl (wireListWord Y [true]) = 𝟙 _ := (rincl_wire Y [true]).trans (eqToHom_refl _ _)
  change (cellPadUnitors Y).hom ≫ (((AlphY).rincl (wireListWord Y [false]) ⊗ₘ
    (AlphY).rincl (wireListWord Y [true])) ≫ ((ExtCY).appendIso _ _).inv) = _
  simp only [e1, e2]
  erw [MonoidalCategory.id_tensorHom_id, Category.id_comp]
  rfl

set_option maxHeartbeats 600000 in
/-- **Reading `W Wᵛ` as the one-letter words does not change the realization of a state.** -/
theorem realize_comp_cellPadUnitors
    (g : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ (FreeMonoidalCategory.of (Sum.inl false) ⊗
      FreeMonoidalCategory.of (Sum.inl true) : Detectors.Alpha.AWords (LObjY))) :
    (AlphY).realize (g ≫ cellPadUnitors Y).hom = (AlphY).realize g.hom := by
  rw [realize_state (AlphY), realize_state (AlphY)]
  change (g.hom ≫ (cellPadUnitors Y).hom) ≫ _ = _
  rw [Category.assoc]
  exact congrArg (g.hom ≫ ·) (cellPadUnitors_rincl Y)

set_option maxHeartbeats 330000 in
/-- **The target anchor of the chart of a block factors** as a state passed literally by the lifts followed by an
actual idempotent: it realizes as the target anchor of the chart of the host letters. -/
theorem cutState_cellChartAnchor (b : Bool) : CutState (Y := Y) (cellUnitWord Y b ≫ cellChart Y b) := by
  obtain ⟨φ, E, h, h1, h2, h3, h4⟩ := cutState_hostAnchor Y
  refine ⟨φ, E, ?_, h1, h2, h3, h4⟩
  rw [cellChart_anchor, realize_comp_cellPadUnitors]
  exact h

/-- The map back from the target anchor of the chart of a block. -/
abbrev cellChartBack : wireListWord Y [false] ⊗ wireListWord Y [true] ⟶ 𝟙_ (Detectors.Alpha.AWords (LObjY)) :=
  ((ρ_ _).hom ⊗ₘ (ρ_ _).hom) ≫ (AWY).adjoint (hostLetterUnit (Y := Y) ≫ Y.jHostChartL)

/-- The back chart of the cell is actual. -/
theorem cellChartBack_actual : (cellChartBack Y).hom ∈ (EActY).actual :=
  (EActY).comp_mem (actual_tensorHom_cell Y ((EActY).rightUnitor_mem _) ((EActY).rightUnitor_mem _))
    ((EActY).adjoint_mem ((EActY).comp_mem hostLetterUnit_actual (jHostChartL_actual Y)))

/-- **The Gram of the target anchor of the chart of a block** is the Gram of the target anchor of the chart of the
host letters, a nonzero multiple of the position of the cell. -/
theorem cellChartAnchor_gram (b : Bool) :
    (cellUnitWord Y b ≫ cellChart Y b) ≫ cellChartBack Y = ((cSY) * star (cSY) * (q : ℂ)) • (LPosY) := by
  have e := congrArg (· ≫ cellChartBack Y) (cellChart_anchor Y b)
  have k := comp_iso_comp (hostLetterUnit (Y := Y) ≫ Y.jHostChartL) (cellPadUnitors Y)
    ((ρ_ _).hom ⊗ₘ (ρ_ _).hom) ((AWY).adjoint (hostLetterUnit (Y := Y) ≫ Y.jHostChartL))
    (rightUnitors_tensor_inv_hom _ _)
  exact e.trans (k.trans (hostAnchor_gram Y))

set_option maxHeartbeats 650000 in
/-- The chart of the host letters absorbs the position of the cell on the right, on the words of the cell. -/
theorem jHostChartL_ract : Y.jHostChartL.hom ≫ ract (LPosY).hom _ = Y.jHostChartL.hom := by
  have ha := cellJHostChart_ract Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
  apply InducedCategory.hom_ext
  rw [InducedCategory.comp_hom, jHostChartL_hom, ract_lpos_hom Y]
  exact ha

set_option maxHeartbeats 300000 in
/-- **The realization of the chart of a block absorbs the position of the cell on the right.** -/
theorem realize_cellChart_ract (b : Bool) :
    (AlphY).realize (cellChart Y b).hom ≫ ract ((AlphY).realize (LPosY).hom) _ =
      (AlphY).realize (cellChart Y b).hom := by
  rw [realize_closed (AlphY)]
  refine realize_ract_of_ract (AlphY) _ _ ?_
  cases b
  · exact comp_ract_of_ract₃ _ _ _ Y.jHostChartL.hom (cellPadUnitors Y).hom _ (jHostChartL_ract Y)
  · exact comp_ract_of_ract₃ _ _ _ Y.jHostChartL.hom (cellPadUnitors Y).hom _ (jHostChartL_ract Y)

/-- **B2 at the chart of a block** (Lemma 15.16 at the position of the cut, Lemma 15.17): the realization of the
chart `F_b` and its slot-conjugate class are natural for the lifts of the cell, from the anchor `η_b ↦ η_b F_b`, the
target anchor being that of the chart of the host letters. -/
theorem conjLift_cellChart (b : Bool) : ConjLiftForm (Y := Y) (Y.realizeWire (cellChart Y b)) :=
  conjLift_of_cutAnchorZ (cellChart_actual Y b) rfl (cutState_vacUnit₀ Y b) (cutState_cellChartAnchor Y b)
    (cellChartBack_actual Y) (hostAnchor_scale_ne Y) (posE_actual Y) (InducedCategory.hom_ext (posE_idem Y))
    (cellChartAnchor_gram Y b) (realize_cellChart_ract Y b)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
