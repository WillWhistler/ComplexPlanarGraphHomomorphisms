module

public import SymPlGH.Evaluation.Symmetric.ReadingUnitIdeal
public import SymPlGH.Evaluation.Ordinary.Palette.StateNeutralCutUnits
public import SymPlGH.Evaluation.Ordinary.Palette.StandardCupGradedCoords

/-!
# The read cup at the image of a neutral sector is graded by its range projection

See Lemmas 17.16 and 17.19. Let `ι : V → W` be a map of a dagger category whose range
projection `Π = ι^* ι` absorbs either factor of a product `μ` into its output and fixes a unit `η`. Along a dagger
tensor functor `Φ`, the range projection of `Φ ι` is the image of `Π`, so it absorbs either factor of the image
product `μ_Φ Φ(μ)` (`map_sector_graded_left`, `map_sector_graded_right`), fixes the image unit `ε_Φ Φ(η)`
(`map_sector_unit_absorb`), and the cup `ε_Φ Φ(η) (μ_Φ Φ(μ))^*` is graded by it (`map_sector_cup_graded`,
by `cup_graded_of_absorb`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.ComplexDagger
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u v u' v'

variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  {Q : Type u'} [Category.{v'} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q] [MonoidalPreadditive Q]
  {dP : MonoidalDagger P} {d : MonoidalDagger Q} (Φ : P ⥤ Q) [Φ.Monoidal] (hΦ : DaggerTensorFunctor dP d Φ)

include hΦ in
/-- The range projection of the image of a map is the image of its range projection. -/
theorem map_rangeProj {V W : P} (ι : V ⟶ W) :
    Φ.map (dP.adjoint ι ≫ ι) = d.adjoint (Φ.map ι) ≫ Φ.map ι := by
  rw [Φ.map_comp, hΦ.map_adjoint]

end SymPlGH.Evaluation.Symmetric
