module

public import SymPlGH.Evaluation.Odd.Record.PadRestrict

/-!
# Coordinates of maps read by padded presentations (Lemma 15.16)

Lemma 15.16 (an equation between such lifted maps holds when it holds at the matching cut; the padding).

* `PaddingPresentations.UnitNonempty`, `readsL₂_coord_unique`, `readsL₂_coord_eq_of_eq`: a map read by two
  coordinates has equal coordinates when the padded unit has a coordinate;
* `eq_of_not_unitNonempty`: otherwise all maps out of the probe are equal.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors.PaddingPresentations

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Frames

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {d : MonoidalDagger C} {κ : PadCoordReading d} {M H : C}

/-- The padded unit has a coordinate. -/
def UnitNonempty {X : C} (_ : PaddingPresentations κ M H X) : Prop := Nonempty (κ.obj ((M ⊗ 𝟙_ C) ⊗ H)).ι

/-- **A map read by two coordinates has equal coordinates** when the padded unit has a coordinate. -/
theorem readsL₂_coord_unique {X Y : C} {Pr : PaddingPresentations κ M H X} {Pr' : PaddingPresentations κ M H Y}
    {φ : X ⟶ Y} {Φ Ψ : Pr.Xo ⟶ Pr'.Xo} (h : ReadsL₂ Pr Pr' φ Φ) (h' : ReadsL₂ Pr Pr' φ Ψ) (hY : Pr.UnitNonempty) :
    Φ = Ψ := by
  have e := (h (𝟙_ C)).symm.trans (h' (𝟙_ C))
  rw [cancel_epi, cancel_mono] at e
  obtain ⟨y⟩ := hY
  refine Coord.hom_ext (Matrix.ext fun i j => ?_)
  have e' := congrFun (congrFun (congrArg Coord.mat e) (i, y)) (j, y)
  simpa [Coord.mat_whiskerRight, Matrix.kroneckerMap_apply] using e'

/-- **Equal maps read by two coordinates have equal coordinates** when the padded unit has a coordinate. -/
theorem readsL₂_coord_eq_of_eq {X Y : C} {Pr : PaddingPresentations κ M H X} {Pr' : PaddingPresentations κ M H Y}
    {φ ψ : X ⟶ Y} {Φ Ψ : Pr.Xo ⟶ Pr'.Xo} (h : ReadsL₂ Pr Pr' φ Φ) (h' : ReadsL₂ Pr Pr' ψ Ψ) (e : φ = ψ)
    (hY : Pr.UnitNonempty) : Φ = Ψ := by
  subst e
  exact readsL₂_coord_unique h h' hY

/-- An isomorphism of coordinate spaces from an empty space has an empty source. -/
private theorem isEmpty_of_iso {A B : Coord} (e : A ≅ B) [IsEmpty B.ι] : IsEmpty A.ι := by
  refine ⟨fun a => ?_⟩
  have h := congrFun (congrFun (congrArg Coord.mat e.hom_inv_id) a) a
  rw [Coord.mat_comp, Coord.mat_id, Matrix.one_apply_eq, Matrix.mul_apply, Finset.univ_eq_empty,
    Finset.sum_empty] at h
  exact zero_ne_one h

/-- **When the padded unit has no coordinate, all maps out of the probe are equal.** -/
theorem eq_of_not_unitNonempty {X Y : C} (Pr : PaddingPresentations κ M H X) (hY : ¬ Pr.UnitNonempty)
    (φ ψ : X ⟶ Y) : φ = ψ := by
  have hE : IsEmpty (κ.obj ((M ⊗ 𝟙_ C) ⊗ H)).ι := not_nonempty_iff.mp hY
  have hT : IsEmpty (Pr.Xo ⊗ κ.obj ((M ⊗ 𝟙_ C) ⊗ H)).ι := by
    change IsEmpty (Pr.Xo.ι × (κ.obj ((M ⊗ 𝟙_ C) ⊗ H)).ι)
    infer_instance
  have hS : IsEmpty (κ.obj ((M ⊗ (X ⊗ 𝟙_ C)) ⊗ H)).ι := isEmpty_of_iso (Pr.presL (𝟙_ C))
  have e : κ.map ((M ◁ (φ ▷ 𝟙_ C)) ▷ H) = κ.map ((M ◁ (ψ ▷ 𝟙_ C)) ▷ H) :=
    Coord.hom_ext (Matrix.ext fun _ j => (hS.false j).elim)
  have e1 := Pr.right_cancel (κ.map_injective e)
  have e2 := Pr.left_cancel e1
  rw [MonoidalCategory.whiskerRight_id, MonoidalCategory.whiskerRight_id, cancel_epi, cancel_mono] at e2
  exact e2

end SymPlGH.Evaluation.Odd.Detectors.PaddingPresentations
