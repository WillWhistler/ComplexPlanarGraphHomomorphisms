module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacUnitRange
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftLetterUnit
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftBlockFacts
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The passage of a vacuum lift through the host passes its unit state literally (Section 15)

See Section 15.

A state of the passing object natural for the passages of `A` through `Z₁`, `Z₂` (from the passage of the unit) is
natural for their cable, at any scale (`objNatural_ofUnit_cable`). At the cell (`RNatCell`), the normalized unit state
of the vacuum lift `b` passes the cable of the passages of the lift through the two probe letters of the host
literally (`cellVacUnitState_pass`), from the vacuum `cellLastVacuum b` of the lift (`LiftVacuum.letter_unitState`):
the premise `hq` of `cellUnitRangeT_rule` (`b = false`) and `hp` of `cellUnitRangeF_rule` (`b = true`). The ranges of
the two blocks therefore carry their data `iso`, `rule` outright (`cellUnitRangeT_rule'`, `cellUnitRangeF_rule'`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **A state passed literally through two carriers, at any scale, is passed literally through their tensor
product.** -/
theorem objNatural_ofUnit_cable {A Z₁ Z₂ : C} {p : Passage d A Z₁} {q : Passage d A Z₂} {e : 𝟙_ C ⟶ A}
    (hp : ObjNatural (Passage.ofUnit Z₁) p e) (hq : ObjNatural (Passage.ofUnit Z₂) q e) (c : ℂ) :
    ((c • e) ▷ (Z₁ ⊗ Z₂)) ≫ (p.cable q).map = (λ_ (Z₁ ⊗ Z₂)).hom ≫ (ρ_ (Z₁ ⊗ Z₂)).inv ≫ ((Z₁ ⊗ Z₂) ◁ (c • e)) := by
  have h := objNatural_smul c (ObjNatural.cable hp hq)
  unfold ObjNatural at h
  rw [h, ofUnit_cable_map]
  change ((λ_ (Z₁ ⊗ Z₂)).hom ≫ (ρ_ (Z₁ ⊗ Z₂)).inv) ≫ _ = _
  rw [Category.assoc]

end SymPlGH.Evaluation.Odd.Detectors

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
  Notation.EvY Notation.LamY Notation.HvY Notation.EDagRY Notation.IncLY Notation.CabY Notation.CoW Notation.VacLY

/-- **The normalized unit state of a vacuum lift passes the cable of its passages through the host literally**
(Section 15). -/
theorem cellVacUnitState_pass (b : Bool) :
    (Y.cellVacUnitState b ▷ (CoW)) ≫ (CabY b).map =
      (λ_ (CoW)).hom ≫ (ρ_ (CoW)).inv ≫ ((CoW) ◁ Y.cellVacUnitState b) := by
  have hQ : ObjNatural (Passage.ofUnit (ExtCY).Q.obj) ((FamY).letters b (.inr (.inl true)))
      (((ExtCY).side b).probe.unit ≫ (EDagCY).adjoint ((IncLY) b)) :=
    Detectors.Alpha.LiftVacuum.letter_unitState (VacLY b) (.inr (.inl true))
  have hP : ObjNatural (Passage.ofUnit (ExtCY).P.obj) ((FamY).letters b (.inr (.inl false)))
      (((ExtCY).side b).probe.unit ≫ (EDagCY).adjoint ((IncLY) b)) :=
    Detectors.Alpha.LiftVacuum.letter_unitState (VacLY b) (.inr (.inl false))
  exact objNatural_ofUnit_cable hQ hP _

/-- **The range projection of the lift `t` beside the unit state of the lift `f` commutes with the reverse of the
vacuum passage** (Lemma 15.17): `rule` at `w_t`, outright. -/
theorem cellUnitRangeT_rule' :
    ((RCoY) ◁ ((dBY).adjoint ((ρ_ ((LiftsY) true).range).inv ≫
        (((LiftsY) true).range ◁ Y.cellVacUnitState false)).hom ≫
        ((ρ_ ((LiftsY) true).range).inv ≫ (((LiftsY) true).range ◁ Y.cellVacUnitState false)).hom)) ≫
        (Structure.Passage.reverse (VY)).map =
      (Structure.Passage.reverse (VY)).map ≫
        (((dBY).adjoint ((ρ_ ((LiftsY) true).range).inv ≫ (((LiftsY) true).range ◁ Y.cellVacUnitState false)).hom ≫
          ((ρ_ ((LiftsY) true).range).inv ≫ (((LiftsY) true).range ◁ Y.cellVacUnitState false)).hom) ▷ (RCoY)) :=
  Y.cellUnitRangeT_rule _ (Y.cellVacUnitState_pass false)

/-- **The range projection of the lift `f` beside the unit state of the lift `t` commutes with the reverse of the
vacuum passage** (Lemma 15.17): `rule` at `w_f`, outright. -/
theorem cellUnitRangeF_rule' :
    ((RCoY) ◁ ((dBY).adjoint ((λ_ ((LiftsY) false).range).inv ≫
        (Y.cellVacUnitState true ▷ ((LiftsY) false).range)).hom ≫
        ((λ_ ((LiftsY) false).range).inv ≫ (Y.cellVacUnitState true ▷ ((LiftsY) false).range)).hom)) ≫
        (Structure.Passage.reverse (VY)).map =
      (Structure.Passage.reverse (VY)).map ≫
        (((dBY).adjoint ((λ_ ((LiftsY) false).range).inv ≫ (Y.cellVacUnitState true ▷ ((LiftsY) false).range)).hom ≫
          ((λ_ ((LiftsY) false).range).inv ≫ (Y.cellVacUnitState true ▷ ((LiftsY) false).range)).hom) ▷ (RCoY)) :=
  Y.cellUnitRangeF_rule _ (Y.cellVacUnitState_pass true)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
