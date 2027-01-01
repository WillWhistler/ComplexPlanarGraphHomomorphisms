module

public import SymPlGH.Decision.Spaces.Pair.NaturalComponent
public import SymPlGH.Decision.Spaces.Pair.Lift

/-!
# Detectors as summands of chain words

Section 44 (`X` is the range of the projection on `P P` induced by the projection `P_B`; the detectors are
summands of chain words, and their passages are restricted to
`Tc`). Each detector is the range of a self-adjoint idempotent `p_x` on an object of `Tc`
carrying a passage; the projection satisfies the naturality equation and commutes with the passage, and the double
passages of the ranges are trivial. Then the ranges are central letters of the self-adjoint ranges
of `Tc` (`tcRangeCentralLetters`): the half-braidings are the passages restricted to the ranges
(`liftHalfBraiding`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Sharp
open SymPlGH.IdempotentCompletion

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {Ξ : Type} {Xs : Ξ → DetectorPassage d}
  {gens : Set (NaturalCat Xs)}

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

/-- The passage of a detector lying in `Tc`, as a half-braiding of `Tc`. -/
def tcHalfBraiding (pass_natural : ∀ (x y : Ξ) (T : C), (Xs y).Natural ((Xs x).pass T)) (x : Ξ)
    (hmem : TcProp Xs gens ⟨(Xs x).obj⟩) :
    HalfBraiding (tcDagger Xs gens) (⟨⟨(Xs x).obj⟩, hmem⟩ : NaturalComponent Xs gens) where
  hb Y := ObjectProperty.homMk ⟨(Xs x).pass Y.obj.obj, fun y => pass_natural x y Y.obj.obj⟩
  natural f := (tcObj Xs gens).ι.map_injective (WideSubcategory.hom_ext _ (f.hom.2 x))
  tensor Y Y' := (tcObj Xs gens).ι.map_injective (WideSubcategory.hom_ext _
    ((Xs x).tensor Y.obj.obj Y'.obj.obj))
  unit := (tcObj Xs gens).ι.map_injective (WideSubcategory.hom_ext _ (Xs x).unit)
  unitary Y := (tcObj Xs gens).ι.map_injective (WideSubcategory.hom_ext _
    ((Xs x).unitary Y.obj.obj))
  unitary' Y := (tcObj Xs gens).ι.map_injective (WideSubcategory.hom_ext _
    ((Xs x).unitary' Y.obj.obj))

/-- **The detector ranges and their obligations** (Section 44 and Lemma 15.16): an object of
`Tc` carrying each detector's passage, a self-adjoint idempotent on it satisfying the detector naturality condition and
commuting with the passage, and trivial double passages of the ranges. -/
structure DetectorRanges (Xs : Ξ → DetectorPassage d) (gens : Set (NaturalCat Xs)) where
  pass_natural : ∀ (x y : Ξ) (T : C), (Xs y).Natural ((Xs x).pass T)
  mem : ∀ x, TcProp Xs gens ⟨(Xs x).obj⟩
  proj : ∀ x, (Xs x).obj ⟶ (Xs x).obj
  proj_natural : ∀ x y, (Xs y).Natural (proj x)
  idem : ∀ x, proj x ≫ proj x = proj x
  sa : ∀ x, d.adjoint (proj x) = proj x
  proj_pass : ∀ (x : Ξ) (T : C), proj x ▷ T ≫ (Xs x).pass T = (Xs x).pass T ≫ T ◁ proj x
  symm : ∀ x y : Ξ, (proj x ⊗ₘ proj y) ≫ (Xs x).pass (Xs y).obj ≫ (Xs y).pass (Xs x).obj =
    proj x ⊗ₘ proj y

namespace DetectorRanges

variable (R : DetectorRanges Xs gens)

/-- The detector object of `Tc`. -/
abbrev tcObjOf (x : Ξ) : NaturalComponent Xs gens := ⟨⟨(Xs x).obj⟩, R.mem x⟩

/-- The projection as an arrow of `Tc`. -/
def tcProj (x : Ξ) : R.tcObjOf x ⟶ R.tcObjOf x :=
  ObjectProperty.homMk ⟨R.proj x, R.proj_natural x⟩

/-- Every detector range projection is idempotent. -/
theorem tcProj_idem (x : Ξ) : R.tcProj x ≫ R.tcProj x = R.tcProj x :=
  (tcObj Xs gens).ι.map_injective (WideSubcategory.hom_ext _ (R.idem x))

/-- Every detector range projection is self-adjoint. -/
theorem tcProj_sa (x : Ξ) : (tcDagger Xs gens).adjoint (R.tcProj x) = R.tcProj x :=
  (tcObj Xs gens).ι.map_injective (WideSubcategory.hom_ext _ (R.sa x))

/-- The projection of a detector commutes with its half-braiding. -/
theorem tcProj_comm (x : Ξ) (Y : NaturalComponent Xs gens) :
    R.tcProj x ▷ Y ≫ (tcHalfBraiding R.pass_natural x (R.mem x)).hb Y =
      (tcHalfBraiding R.pass_natural x (R.mem x)).hb Y ≫ Y ◁ R.tcProj x :=
  (tcObj Xs gens).ι.map_injective (WideSubcategory.hom_ext _ (R.proj_pass x Y.obj.obj))

/-- The cut passages of two detectors are inverse on the cut ranges. -/
theorem symm_C (x y : Ξ) : (R.proj x ⊗ₘ R.proj y) ≫ (Xs x).pass (Xs y).obj ≫
    (R.proj y ⊗ₘ R.proj x) ≫ (Xs y).pass (Xs x).obj = R.proj x ⊗ₘ R.proj y := by
  have hb : (R.proj x ⊗ₘ R.proj y) ≫ (Xs x).pass (Xs y).obj =
      (Xs x).pass (Xs y).obj ≫ (R.proj y ⊗ₘ R.proj x) := by
    rw [tensorHom_def, Category.assoc, (R.proj_natural y x), ← Category.assoc, R.proj_pass,
      Category.assoc, whisker_exchange, tensorHom_def]
  have hpp : (R.proj x ⊗ₘ R.proj y) ≫ (R.proj x ⊗ₘ R.proj y) = R.proj x ⊗ₘ R.proj y := by
    rw [tensorHom_comp_tensorHom, R.idem, R.idem]
  calc (R.proj x ⊗ₘ R.proj y) ≫ (Xs x).pass (Xs y).obj ≫ (R.proj y ⊗ₘ R.proj x) ≫
        (Xs y).pass (Xs x).obj
      = (((R.proj x ⊗ₘ R.proj y) ≫ (Xs x).pass (Xs y).obj) ≫ (R.proj y ⊗ₘ R.proj x)) ≫
          (Xs y).pass (Xs x).obj := by simp only [Category.assoc]
    _ = (R.proj x ⊗ₘ R.proj y) ≫ (Xs x).pass (Xs y).obj ≫ (Xs y).pass (Xs x).obj := by
        rw [hb]
        simp only [Category.assoc]
        rw [← Category.assoc (R.proj y ⊗ₘ R.proj x) (R.proj y ⊗ₘ R.proj x),
          tensorHom_comp_tensorHom, R.idem, R.idem, ← Category.assoc, ← hb, Category.assoc]
    _ = _ := R.symm x y

/-- The cut half-braidings of two detectors are inverse on the cut ranges. -/
theorem symm_tc (x y : Ξ) :
    (R.tcProj x ⊗ₘ R.tcProj y) ≫ (tcHalfBraiding R.pass_natural x (R.mem x)).hb (R.tcObjOf y) ≫
      (R.tcProj y ⊗ₘ R.tcProj x) ≫ (tcHalfBraiding R.pass_natural y (R.mem y)).hb (R.tcObjOf x) =
      R.tcProj x ⊗ₘ R.tcProj y :=
  (tcObj Xs gens).ι.map_injective (WideSubcategory.hom_ext _ (R.symm_C x y))

/-- The detector range, an object of the self-adjoint ranges of `Tc`. -/
def letter (x : Ξ) : DaggerKaroubi (tcDagger Xs gens).toComplexDagger :=
  rangeObj (R.tcProj x) (R.tcProj_idem x) (R.tcProj_sa x)

/-- **The detector ranges are central letters** of the self-adjoint ranges of `Tc`
(Section 44). -/
def tcRangeCentralLetters : CentralLetters R.letter (DaggerKaroubi.monoidalDagger (tcDagger Xs gens)) :=
  let H := fun x => liftHalfBraiding (tcHalfBraiding R.pass_natural x (R.mem x)) (R.tcProj x)
    (R.tcProj_idem x) (R.tcProj_sa x) (R.tcProj_comm x)
  { hb := fun x Y => (H x).hb Y
    natural := fun x _ _ f => (H x).natural f
    tensor := fun x Y Y' => (H x).tensor Y Y'
    unit := fun x => (H x).unit
    unitary := fun x Y => (H x).unitary Y
    unitary' := fun x Y => (H x).unitary' Y
    symm := fun x y => by
      apply ObjectProperty.hom_ext
      apply Karoubi.hom_ext
      show (cornerHom (X := (R.letter x ⊗ R.letter y).obj) (Y := (R.letter y ⊗ R.letter x).obj)
          ((tcHalfBraiding R.pass_natural x (R.mem x)).hb (R.tcObjOf y))
          (lift_balance _ _ (R.tcProj_comm x) (R.tcProj y)) ≫
        cornerHom (X := (R.letter y ⊗ R.letter x).obj) (Y := (R.letter x ⊗ R.letter y).obj)
          ((tcHalfBraiding R.pass_natural y (R.mem y)).hb (R.tcObjOf x))
          (lift_balance _ _ (R.tcProj_comm y) (R.tcProj x))).f = (R.letter x ⊗ R.letter y).obj.p
      rw [Karoubi.comp_f]
      erw [cornerHom_f, cornerHom_f]
      exact (Category.assoc _ _ _).trans (R.symm_tc x y) }

end DetectorRanges

end SymPlGH.Decision.Spaces.Pair
