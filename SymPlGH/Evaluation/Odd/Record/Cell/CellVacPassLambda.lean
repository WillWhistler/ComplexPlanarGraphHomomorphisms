module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacPassLeft
public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacLambdaRange
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostReaderLeft
public import SymPlGH.Evaluation.Odd.Chains.TurnedSideComm
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The passage of a vacuum range is `Λ`-equivariant; the one-letter turned action commutes with the chart leg
(Lemma 15.17)

Lemma 15.17 (the vacuum passes the range of `Λ`), Lemma 15.17 (`J′ = T₀ (Λ ⊗ Λ)`, the unit of
the comparison code in its range), Lemma 15.17 (the legs of `J` act on the vacua), Lemma 15.17 (a
vacuum acts by its right
action turned left by the passage), Lemma 15.16 (the anchor rule).

For a unitary passage `V` of `R` through `X` natural for an endomorphism `g` of `X`, the reverse of the compression of
`V^*` to a range `L` of `R` is natural for `g` (`reverse_restrictCarrier_passNatural`). At the cell (`RNatCell`):

* `cellLambda_unit`: **`Λ` fixes the unit `η_C`** of the host, from `J′ (Λ ⊗ 1) = J′`, `J′` fixing `η_C ⊗ η_C` and the
  right unit law of the twisted product;
* `cellJVacCable_passLambda`: **the vacuum is natural for `Λ`** (the anchor rule at `η_C ↦ η_C`);
* `cellVacRDL_lambda`: **the passage `r_D^*` of a range `D` of the vacuum through the host is `Λ`-equivariant**,
  `(D ◁ Λ) r_D^* = r_D^* (Λ ▷ D)`;
* `hostLeg_crossed_out`: **the crossed law with `Λ` on the output**, `(F ⊗ Λχ) m = r_D^* (Λχ ⊗ F) m` for
  `F = g Ev χ`, `g = w ι`;
* `turnedBlock_comm`: **a block acting on the dual letter `Sᵛ` by its passage and the right action of its leg `F`
  commutes with the right action of the chart leg `Λχ`**, when its passage is natural for that action through `r_D^*`;
* `turnedSide_comm`: **the same for the two blocks in turn after the record cut and a scale** (the turned left action
  of the host on the dual letter).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure LiftDagger

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **The reverse of a compressed reverse passage is natural for a map natural for the passage**: if
`(R ◁ g) V = V (g ▷ R)`, then `(L ◁ g) r_L^* = r_L^* (g ▷ L)`, `r_L` the compression of `V^*` to `L`. -/
theorem reverse_restrictCarrier_passNatural {X R L : C} (V : Passage d R X) (w : L ⟶ R)
    (iso : w ≫ d.adjoint w = 𝟙 L)
    (rule : (X ◁ (d.adjoint w ≫ w)) ≫ (Passage.reverse V).map = (Passage.reverse V).map ≫ ((d.adjoint w ≫ w) ▷ X))
    (g : X ⟶ X) (h : PassNatural V V g) :
    (L ◁ g) ≫ (Passage.reverse ((Passage.reverse V).restrictCarrier w iso rule)).map =
      (Passage.reverse ((Passage.reverse V).restrictCarrier w iso rule)).map ≫ (g ▷ L) := by
  unfold PassNatural at h
  change (L ◁ g) ≫ d.adjoint ((X ◁ w) ≫ d.adjoint V.map ≫ (d.adjoint w ▷ X)) =
    d.adjoint ((X ◁ w) ≫ d.adjoint V.map ≫ (d.adjoint w ▷ X)) ≫ (g ▷ L)
  simp only [adjoint_comp', adjoint_whiskerLeft', adjoint_whiskerRight', adjoint_adjoint', Category.assoc]
  rw [MonoidalCategory.whisker_exchange_assoc, reassoc_of% h, MonoidalCategory.whisker_exchange]

end SymPlGH.Evaluation.Odd.Detectors

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **A state beside a unit, multiplied, is the state**: `ρ⁻¹ (x ⊗ η) m = x` from the right unit law. -/
theorem tensor_unit_mul_right {X : C} (x η : 𝟙_ C ⟶ X) (m : X ⊗ X ⟶ X)
    (h : (ρ_ X).inv ≫ (X ◁ η) ≫ m = 𝟙 X) : ((λ_ (𝟙_ C)).inv ≫ (x ⊗ₘ η)) ≫ m = x := by
  rw [MonoidalCategory.unitors_inv_equal, MonoidalCategory.tensorHom_def, Category.assoc, Category.assoc,
    ← Category.assoc (ρ_ (𝟙_ C)).inv, ← MonoidalCategory.rightUnitor_inv_naturality, Category.assoc, h,
    Category.comp_id]

/-- **A map fixing `η ⊗ η` on its first leg fixes the unit** `η`, by the right unit law. -/
theorem unit_fixed_of_first_leg {X : C} (η : 𝟙_ C ⟶ X) (m : X ⊗ X ⟶ X) (g : X ⟶ X)
    (h : (ρ_ X).inv ≫ (X ◁ η) ≫ m = 𝟙 X)
    (hg : ((λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ η)) ≫ (g ▷ X) = (λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ η)) : η ≫ g = η := by
  have e : ((λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ η)) ≫ (g ▷ X) = (λ_ (𝟙_ C)).inv ≫ ((η ≫ g) ⊗ₘ η) := by
    simp only [MonoidalCategory.tensorHom_def', MonoidalCategory.comp_whiskerRight, Category.assoc]
  have a := tensor_unit_mul_right (η ≫ g) η m h
  have b := tensor_unit_mul_right η η m h
  rw [← e, hg] at a
  exact a.symm.trans b

end SymPlGH.Evaluation.Odd.Structure

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Decision.Spaces.Pair

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.QPY_2 Notation.CrossEY Notation.EDagCY Notation.JRgY Notation.etaY Notation.dltY
  Notation.muCY Notation.ShcY_ActcY Notation.RlY Notation.RCoY_2 Notation.dBY Notation.LiftsY_2 Notation.RvY
  Notation.VIY Notation.VpY Notation.VY Notation.LawY Notation.FamY_2 Notation.VCY_RwY Notation.wQP Notation.AY
  Notation.EvY Notation.LamY Notation.HvY

/-- **`Λ` fixes the unit of the host** (Lemma 15.17): `η_C Λ = η_C`, since `J′` fixes `η_C ⊗ η_C` and
`J′ (Λ ⊗ 1) = J′`, by the right unit law of the twisted product. -/
theorem cellLambda_unit (c : FineCut Y.d.conjMirror) (n : ℕ) (h : Y.JCodeLaws c n) : (etaY) ≫ (LamY) = (etaY) := by
  have hR := Fine.twisted_mul_unit (ExtCY).Q (ExtCY).P (CrossEY)
    (cellLastCross_twist Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos).unit_r'
  have hJ := Y.cJRange_fixes_unit c n h
  have hL := Y.cJRange_lambda c
  have hg : ((λ_ (𝟙_ _)).inv ≫ ((etaY) ⊗ₘ (etaY))) ≫ ((LamY) ▷ ((ExtCY).Q.obj ⊗ (ExtCY).P.obj)) =
      (λ_ (𝟙_ _)).inv ≫ ((etaY) ⊗ₘ (etaY)) :=
    (congrArg (· ≫ ((LamY) ▷ ((ExtCY).Q.obj ⊗ (ExtCY).P.obj))) hJ).symm.trans
      ((Category.assoc _ _ _).trans ((congrArg (((λ_ (𝟙_ _)).inv ≫ ((etaY) ⊗ₘ (etaY))) ≫ ·) hL).trans hJ))
  exact unit_fixed_of_first_leg (etaY) (muCY) (LamY) hR hg

/-- **The vacuum is natural for `Λ`** (Lemma 15.16 at the anchor `η_C ↦ η_C`), given that `Λ` fixes `η_C`. -/
theorem cellJVacCable_passLambda (hΛ : (etaY) ≫ (LamY) = (etaY)) : PassNatural (VCY) (VCY) (LamY) := by
  have ha := cellLambda_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
  have hx := fun x : Bool => Detectors.Alpha.Realized.natural_of_state _ ((FamY).law x) ((FamY).rule x)
    ((FamY).states x) (U := wQP) (V := wQP) (LamY) hΛ (Detectors.Alpha.DetectorFamily.realize_actual ha)
  exact PassNatural.congr rfl rfl (PassNatural.tensorLeft (hx true) (hx false))

/-- **The passage of a range `D` of the vacuum through the host is `Λ`-equivariant** (Lemma 15.17):
`(D ◁ Λ) r_D^* = r_D^* (Λ ▷ D)`. -/
theorem cellVacRDL_lambda (c : FineCut Y.d.conjMirror) (n : ℕ) (h : Y.JCodeLaws c n)
    {Dc : BimCat (cornerRefFrobenius (corner_one Y.O.res))} (w : Dc ⟶ RvY)
    (iso : w ≫ (dBY).adjoint w = 𝟙 Dc)
    (rule : ((RCoY) ◁ ((dBY).adjoint w ≫ w)) ≫ (Structure.Passage.reverse (VY)).map =
      (Structure.Passage.reverse (VY)).map ≫ (((dBY).adjoint w ≫ w) ▷ (RCoY))) :
    (Dc ◁ (LamY).hom) ≫ (Y.cellVacRDL w iso rule).map = (Y.cellVacRDL w iso rule).map ≫ ((LamY).hom ▷ Dc) := by
  have hn := congrArg InducedCategory.Hom.hom (Y.cellJVacCable_passLambda (Y.cellLambda_unit c n h))
  exact reverse_restrictCarrier_passNatural (VY) w iso rule (LamY).hom hn

/-- **The crossed law of the vacuum read through `g = w ι` with `Λ` on the output** (Lemma 15.17):
`(g Ev χ ⊗ Λχ) m = r_D^* (Λχ ⊗ g Ev χ) m` in `E = S Sᵛ`. -/
theorem hostLeg_crossed_out (c : FineCut Y.d.conjMirror) (n : ℕ) (h : Y.JCodeLaws c n) (hv : HvY)
    {Dc : BimCat (cornerRefFrobenius (corner_one Y.O.res))} (w : Dc ⟶ RvY)
    (iso : w ≫ (dBY).adjoint w = 𝟙 Dc)
    (rule : ((RCoY) ◁ ((dBY).adjoint w ≫ w)) ≫ (Structure.Passage.reverse (VY)).map =
      (Structure.Passage.reverse (VY)).map ≫ (((dBY).adjoint w ≫ w) ▷ (RCoY))) :
    (((w ≫ (VIY).hom) ≫ (EvY).hom ≫ Y.jHostChart) ⊗ₘ ((LamY).hom ≫ Y.jHostChart)) ≫ (AY).mul =
      (Y.cellVacRDL w iso rule).map ≫ (((LamY).hom ≫ Y.jHostChart) ⊗ₘ ((w ≫ (VIY).hom) ≫ (EvY).hom ≫
        Y.jHostChart)) ≫ (AY).mul := by
  have hc := hostLeg_crossed_left Y c hv (w ≫ (VIY).hom) (Y.cellVacRDL w iso rule).map
    (Y.cellVacRDL_vacPass w iso rule)
  have hΛ := Y.cellVacRDL_lambda c n h w iso rule
  exact crossed_out_of_equivariant _ (LamY).hom Y.jHostChart _ hc hΛ

end RNatCell

end SymPlGH.Evaluation.Odd.Record
