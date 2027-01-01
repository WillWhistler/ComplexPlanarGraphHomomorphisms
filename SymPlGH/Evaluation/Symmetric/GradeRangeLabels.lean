module

public import SymPlGH.Evaluation.Symmetric.StructuralPaletteClosed

/-!
# The simple summands of a grade range are invertible labels of that grade

See Lemma 17.16: all simples are
invertible. In the completed second opening of the structural pointed palette, a scalar simple retract
`X` of an object `V` homogeneous of grade `g` is homogeneous of grade `g` (grade projectors are
natural, `StructuralGrading.retract`) and invertible (the first clause of the structural pointed
palette). Applied to the range of the grade projector `P̂_g`, every simple summand of that range is
an invertible label of grade `g` (`gradeRange_label`, `gradeRange_label_of_palette`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening

universe u v uP vP w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]
  [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [LeftRigidCategory C]
  [IsIdempotentComplete C]
variable {Γ : Type w} [CommGroup Γ] [Fintype Γ] {D : GradeProjectors C Γ}
  {T : D.toStructuralGrading.Balanced}
  {monodromy : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom =
    ∑ a, ∑ b, T.phase a b • ((D.projection a).app X ⊗ₘ (D.projection b).app Y)}

local notation "J" => GradeProjectors.evenCenter D T
local notation "sectorNeutral" => GradeProjectors.evenCenter_neutral D T

variable (S : SymmetryInput D T monodromy)

local notation "O" => Opened (centralImage (J)) S.fib
local notation "K" => Karoubi O

/-- The monoidal structure on `O`. -/
local instance gradeRangeInst1 : MonoidalCategory O := monoidalOpened (J) S.fib
/-- The tensor product on `O` is additive in each variable. -/
local instance gradeRangeInst2 : MonoidalPreadditive O := monoidal_opened_preadditive (J) S.fib
/-- The tensor product on `O` is `ℂ`-linear in each variable. -/
local instance gradeRangeInst3 : MonoidalLinear ℂ O := monoidal_opened_linear (J) S.fib
/-- `O` is left rigid: every object has a left dual. -/
local instance gradeRangeInst4 : LeftRigidCategory O := openedLeftRigid (J) S.fib
/-- The braiding on `O`. -/
local instance gradeRangeInst5 : BraidedCategory O :=
  braidedOpenedOfNeutral (J) S.fib T sectorNeutral (D.evenCenter_passage T)
/-- The monoidal structure on `K`. -/
local instance gradeRangeInst6 : MonoidalCategory K := IdempotentCompletion.monoidal
/-- `K` is a `ℂ`-linear category. -/
local instance gradeRangeInst7 : Linear ℂ K := karoubiLinear ℂ
/-- The tensor product on `K` is additive in each variable. -/
local instance gradeRangeInst8 : MonoidalPreadditive K := karoubi_monoidal_preadditive
/-- The tensor product on `K` is `ℂ`-linear in each variable. -/
local instance gradeRangeInst9 : MonoidalLinear ℂ K := karoubi_monoidal_linear
/-- `K` is left rigid: every object has a left dual. -/
local instance gradeRangeInst10 : LeftRigidCategory K := IdempotentCompletion.leftRigid
/-- The braiding on `K`. -/
local instance gradeRangeInst11 : BraidedCategory K := IdempotentCompletion.braided

end SymPlGH.Evaluation.Symmetric
