module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedSideLifts
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJHostChartW
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBlockPasses
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The chart of a vacuum block read in the bimodules (Lemma 15.17)

Lemma 15.17 (one supported vacuum block `B` with its chart leg `F_B`).

The chart of the block `b` as a map of words is the letter of the lift `b` beside the unscaled unit of the other lift
`b'`, both included into their probes, followed by the chart of the host letters on the pad included into `W Wᵛ`.
Read in the bimodules it is `κ_b • (F_b ≫ ι_pad)`, with `F_b = (w_b ≫ ι) ≫ E ≫ χ` the chart leg of the block on its
range `w_b` (the letter beside the normalized unit state of `b'`) and `κ_b = √|S_{b'}|` the square root of the Gram of
the unit of `b'`:

* `unitRight_incl_smul`, `unitLeft_incl_smul`: in any linear monoidal category, the unscaled unit beside a letter,
  followed by two inclusions fixed by their projections, is `κ` times the normalized unit followed by the inclusions
  and the projections;
* `RNatCell.cellChartWord_read`: **the reading of the chart word of the block `b`**, followed by any map of words out
  of `W Wᵛ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Decision.Spaces.Pair

section Generic

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- **The unscaled unit to the right of a letter**, followed by two inclusions fixed by their projections, is `c`
times the normalized unit `s = c⁻¹ g` followed by the inclusions and the projections. -/
theorem unitRight_incl_smul {R R' P P' Q : C} (g s : 𝟙_ C ⟶ R') (i : R ⟶ P) (j : R' ⟶ P') (e : P ⟶ P)
    (e' : P' ⟶ P') (hi : i ≫ e = i) (hj : j ≫ e' = j) (c : ℂ) (hc : c ≠ 0) (hs : s = c⁻¹ • g) (T : P ⊗ P' ⟶ Q) :
    (ρ_ R).inv ≫ (R ◁ g) ≫ (i ⊗ₘ j) ≫ T = c • (((((ρ_ R).inv ≫ (R ◁ s)) ≫ (i ⊗ₘ j)) ≫ (e ⊗ₘ e')) ≫ T) := by
  subst hs
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, hi, hj, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- **The unscaled unit to the left of a letter**, followed by two inclusions fixed by their projections, is `c`
times the normalized unit `s = c⁻¹ g` followed by the inclusions and the projections. -/
theorem unitLeft_incl_smul {R R' P P' Q : C} (g s : 𝟙_ C ⟶ R') (i : R ⟶ P) (j : R' ⟶ P') (e : P ⟶ P)
    (e' : P' ⟶ P') (hi : i ≫ e = i) (hj : j ≫ e' = j) (c : ℂ) (hc : c ≠ 0) (hs : s = c⁻¹ • g) (T : P' ⊗ P ⟶ Q) :
    (λ_ R).inv ≫ (g ▷ R) ≫ (j ⊗ₘ i) ≫ T = c • (((((λ_ R).inv ≫ (s ▷ R)) ≫ (j ⊗ₘ i)) ≫ (e' ⊗ₘ e)) ≫ T) := by
  subst hs
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, hi, hj, MonoidalLinear.smul_whiskerRight,
    Linear.smul_comp, Linear.comp_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]

end Generic

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.EDagCY Notation.EWY Notation.LObjY Notation.LiftsY_2 Notation.VacY Notation.VIY
  Notation.EvY Notation.padIncl

/-- **The square root of the Gram of the unit of the vacuum lift `b`**, `κ = √|S_b|`. -/
abbrev cellUnitScale (b : Bool) : ℂ := ((Real.sqrt (cellVacSupport Y.M b) : ℝ) : ℂ)

/-- The unit scale of the cell is nonzero. -/
theorem cellUnitScale_ne_zero (b : Bool) : Y.cellUnitScale b ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (cellVacSupport_pos Y.M b)))

/-- The inclusion of the letter of a vacuum lift into its probe is fixed by the vacuum projection. -/
theorem cellVacIncl_proj (b : Bool) : ((VacY) b).ι ≫ ((VacY) b).E = ((VacY) b).ι :=
  (congrArg (fun t => ((VacY) b).ι ≫ t) ((VacY) b).proj.symm).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ ((VacY) b).ι) ((VacY) b).iso).trans (Category.id_comp _)))

/-- The normalized unit state of a vacuum lift is the unscaled unit divided by `κ`. -/
theorem cellVacUnitState_eq (b : Bool) : Y.cellVacUnitState b =
    (Y.cellUnitScale b)⁻¹ • (((ExtCY).side b).probe.unit ≫ (EDagCY).adjoint ((VacY) b).ι) := rfl

/-- **The chart word of the first block in the words of the cell**, followed by a map `T`: the letter of the lift
beside the unscaled unit of the second lift, included into the probes, is `κ` times the range of the block followed by
the inclusion and the projection of the two vacua. -/
theorem cellChartWord_core_true {Q : EWY} (T : ((ExtCY).side true).probe.obj ⊗ ((ExtCY).side false).probe.obj ⟶ Q) :
    (ρ_ ((LiftsY) true).range).inv ≫ (((LiftsY) true).range ◁
        (((ExtCY).side false).probe.unit ≫ (EDagCY).adjoint ((VacY) false).ι)) ≫
      (((VacY) true).ι ⊗ₘ ((VacY) false).ι) ≫ T =
    Y.cellUnitScale false • (((((ρ_ ((LiftsY) true).range).inv ≫
      (((LiftsY) true).range ◁ Y.cellVacUnitState false)) ≫ (VIY)) ≫ (EvY)) ≫ T) :=
  unitRight_incl_smul _ _ _ _ _ _ (Y.cellVacIncl_proj true) (Y.cellVacIncl_proj false) _
    (Y.cellUnitScale_ne_zero false) (Y.cellVacUnitState_eq false) T

/-- **The chart word of the second block in the words of the cell**, followed by a map `T`: the unscaled unit of the
first lift beside the letter of the second lift, included into the probes, is `κ` times the range of the block followed
by the inclusion and the projection of the two vacua. -/
theorem cellChartWord_core_false {Q : EWY} (T : ((ExtCY).side true).probe.obj ⊗ ((ExtCY).side false).probe.obj ⟶ Q) :
    (λ_ ((LiftsY) false).range).inv ≫
        ((((ExtCY).side true).probe.unit ≫ (EDagCY).adjoint ((VacY) true).ι) ▷ ((LiftsY) false).range) ≫
      (((VacY) true).ι ⊗ₘ ((VacY) false).ι) ≫ T =
    Y.cellUnitScale true • (((((λ_ ((LiftsY) false).range).inv ≫
      (Y.cellVacUnitState true ▷ ((LiftsY) false).range)) ≫ (VIY)) ≫ (EvY)) ≫ T) :=
  unitLeft_incl_smul _ _ _ _ _ _ (Y.cellVacIncl_proj false) (Y.cellVacIncl_proj true) _
    (Y.cellUnitScale_ne_zero true) (Y.cellVacUnitState_eq true) T

/-- **The reading of the chart word of the first block** (Lemma 15.17): the letter of the lift beside the
unscaled unit of the second lift, included into the probes, then the chart of the host letters on the pad included
into `W Wᵛ` and any map `Pd` of words, reads in the bimodules as `κ • (F_t ≫ ι_pad ≫ Pd)` with the chart leg
`F_t = (w_t ≫ ι) ≫ E ≫ χ`. -/
theorem cellChartWord_read_true {Z : Detectors.Alpha.AWords (LObjY)}
    (Pd : (FreeMonoidalCategory.of (Sum.inl false) ⊗ FreeMonoidalCategory.of (Sum.inl true) :
      Detectors.Alpha.AWords (LObjY)) ⟶ Z) :
    ((ρ_ (blockWord Y true)).inv ≫ (blockWord Y true ◁ (InducedCategory.homMk
        (((ExtCY).side false).probe.unit ≫ (EDagCY).adjoint ((VacY) false).ι) : 𝟙_ _ ⟶ blockWord Y false)) ≫
      (((VacY) true).ιW ⊗ₘ ((VacY) false).ιW) ≫ Y.jHostChartL ≫ Pd).hom.hom =
    Y.cellUnitScale false • ((((Y.cellBlockRange true ≫ (VIY).hom) ≫ (EvY).hom ≫ Y.jHostChart) ≫ (padIncl)) ≫
      Pd.hom.hom) := by
  have h := congrArg InducedCategory.Hom.hom (Y.cellChartWord_core_true (Y.jHostChartL ≫ Pd).hom)
  refine h.trans (congrArg (Y.cellUnitScale false • ·) ?_)
  show ((Y.cellBlockRange true ≫ (VIY).hom) ≫ (EvY).hom) ≫ ((Y.jHostChart ≫ (padIncl)) ≫ Pd.hom.hom) = _
  simp only [Category.assoc]

/-- **The reading of the chart word of the second block** (Lemma 15.17): the unscaled unit of the first lift
beside the letter of the second lift, included into the probes, then the chart of the host letters on the pad included
into `W Wᵛ` and any map `Pd` of words, reads in the bimodules as `κ • (F_f ≫ ι_pad ≫ Pd)` with the chart leg
`F_f = (w_f ≫ ι) ≫ E ≫ χ`. -/
theorem cellChartWord_read_false {Z : Detectors.Alpha.AWords (LObjY)}
    (Pd : (FreeMonoidalCategory.of (Sum.inl false) ⊗ FreeMonoidalCategory.of (Sum.inl true) :
      Detectors.Alpha.AWords (LObjY)) ⟶ Z) :
    ((λ_ (blockWord Y false)).inv ≫ ((InducedCategory.homMk
        (((ExtCY).side true).probe.unit ≫ (EDagCY).adjoint ((VacY) true).ι) : 𝟙_ _ ⟶ blockWord Y true) ▷
          blockWord Y false) ≫
      (((VacY) true).ιW ⊗ₘ ((VacY) false).ιW) ≫ Y.jHostChartL ≫ Pd).hom.hom =
    Y.cellUnitScale true • ((((Y.cellBlockRange false ≫ (VIY).hom) ≫ (EvY).hom ≫ Y.jHostChart) ≫ (padIncl)) ≫
      Pd.hom.hom) := by
  have h := congrArg InducedCategory.Hom.hom (Y.cellChartWord_core_false (Y.jHostChartL ≫ Pd).hom)
  refine h.trans (congrArg (Y.cellUnitScale true • ·) ?_)
  show ((Y.cellBlockRange false ≫ (VIY).hom) ≫ (EvY).hom) ≫ ((Y.jHostChart ≫ (padIncl)) ≫ Pd.hom.hom) = _
  simp only [Category.assoc]

end RNatCell

end SymPlGH.Evaluation.Odd.Record
