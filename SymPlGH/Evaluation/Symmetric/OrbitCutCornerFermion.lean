module

public import SymPlGH.Evaluation.Symmetric.OrbitCutUnitCorner
public import SymPlGH.Decision.Spaces.Pair.CornerRemainders

/-!
# A braided fermion of the pointed cut category, compressed to the corner of the selected unit point

See Lemmas 17.16 and 43.6. The
point idempotent `o` acts in the same way on both sides of a braided fermion (`CutFermion.point_comm`), so the
compression of the fermion to the corner of `o` (`cornerFermion`) has the compressed square as a unitary square
(`cornerFermionSquare`): the inclusion through the middle unit is unitary on a product whose first factor commutes
with `o` (`cmpTensorIncl_unitary`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Spaces.Words

universe u

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {d : ComplexDagger C} {N : CStarNorm d} [T : N.TensorContractive]
  {Ab : Type} [Group Ab] (S : CompletedOrbitSelection N Ab)

attribute [local instance] orbitFibreCompletedMonoidal orbitFibreCompletedPreadditive orbitFibreCompletedLinear
  orbitFibreResolves orbitFibreCongruence orbitFibreMonoidal orbitFibrePreadditive orbitFibreLinear
  orbitFibreKaroubiMonoidal' orbitFibreKaroubiLinear orbitFibreKaroubiPreadditive orbitFibreKaroubiMonoidalLinear
  orbitFibreProjectionMonoidal
attribute [local instance] Corner.monoidal

local notation "Dq" => completedOrbitMonoidalDagger N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "OC" => OrbitCut N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point
local notation "DOC" => orbitCutDagger N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point

/-- The fact `UnitProj (Dq) (orbitCutPoint S)`. -/
local instance orbitCutCornerFact : Fact (UnitProj (Dq) (orbitCutPoint S)) := orbitCutPoint_fact S

variable {squares : ∀ {W X : N.Completed} (f : W ⟶ X), ∃ g : W ⟶ W, f ≫ N.dagger.adjoint f = g ≫ N.dagger.adjoint g}

/-- **The point idempotent acts in the same way on both sides of a braided fermion**, as the unit action of the
corner. -/
theorem CutFermion.point_central (cf : CutFermion S squares) (hb : cf.Braided) :
    lact (unitK (Dq) (orbitCutPoint S)) cf.obj = ract (unitK (Dq) (orbitCutPoint S)) cf.obj :=
  cf.point_comm S hb

/-- **The fermion compressed to the corner of the selected unit point.** -/
abbrev cornerFermion (cf : CutFermion S squares) : OrbitCutCorner S := cmp (orbitCutPoint S) cf.obj

/-- **The square of the compressed fermion**: the inclusion through the middle unit, the compressed square and the
compressed unit. -/
def cornerFermionSquareHom (cf : CutFermion S squares) :
    cornerFermion S cf ⊗ cornerFermion S cf ⟶ 𝟙_ (OrbitCutCorner S) :=
  cmpTensorIncl (orbitCutPoint S) cf.obj cf.obj ≫ cmpMap (orbitCutPoint S) cf.square.hom ≫
    cmpUnitMap (d := Dq) (orbitCutPoint S)

/-- The square of the compressed fermion is unitary. -/
theorem cornerFermionSquareHom_unitary (cf : CutFermion S squares) (hb : cf.Braided) :
    IsUnitary (Corner.dagger (d := Dq) (o := orbitCutPoint S)) (cornerFermionSquareHom S cf) :=
  LetterPassages.isUnitary_comp (cmpTensorIncl_unitary cf.obj (cf.point_central S hb))
    (LetterPassages.isUnitary_comp (cmpMap_unitary ⟨by rw [cf.unitary, Iso.hom_inv_id],
      by rw [cf.unitary, Iso.inv_hom_id]⟩) cmpUnitMap_unitary)

/-- **The unitary square of the compressed fermion.** -/
def cornerFermionSquare (cf : CutFermion S squares) (hb : cf.Braided) :
    cornerFermion S cf ⊗ cornerFermion S cf ≅ 𝟙_ (OrbitCutCorner S) where
  hom := cornerFermionSquareHom S cf
  inv := (Corner.dagger (d := Dq) (o := orbitCutPoint S)).adjoint (cornerFermionSquareHom S cf)
  hom_inv_id := (cornerFermionSquareHom_unitary S cf hb).1
  inv_hom_id := (cornerFermionSquareHom_unitary S cf hb).2

/-- The square of a braided cut fermion on its corner is unitary. -/
theorem cornerFermionSquare_unitary (cf : CutFermion S squares) (hb : cf.Braided) :
    (Corner.dagger (d := Dq) (o := orbitCutPoint S)).adjoint (cornerFermionSquare S cf hb).hom =
      (cornerFermionSquare S cf hb).inv :=
  rfl

end SymPlGH.Evaluation.Symmetric
