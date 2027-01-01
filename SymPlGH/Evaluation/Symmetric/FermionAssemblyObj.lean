module

public import SymPlGH.Evaluation.Symmetric.FermionAssembly
public import SymPlGH.Evaluation.Symmetric.OrbitCutRightShift

/-!
# The fermion at the pointed cut category, exhibited

See Lemma 17.16 and Section 17.
The fermion of the pointed cut category built from a point-free summand of the opening (`exists_cutFermion`) is the
image of the summand: its image `L` in the completed projection palette, carried to the pointed cut category
(`exists_cutFermion_obj`). The left and right actions of the unit endomorphisms agree on the image of `L` in the orbit
quotient, the orbit projection being full (`unitEnd_eq_map`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger UniformSpace

universe u

variable {C : Type u} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  (D : MonoidalDagger C) (N : CStarNorm D.toComplexDagger) [T : N.TensorContractive]

attribute [local instance] fermionAsmCompletedMonoidal
attribute [local instance] fermionAsmCompletedPreadditive
attribute [local instance] fermionAsmCompletedLinear
attribute [local instance] fermionAsmKaroubiLinear
attribute [local instance] fermionAsmKaroubiMonoidal
attribute [local instance] fermionAsmKaroubiPreadditive
attribute [local instance] fermionAsmKaroubiMonoidalLinear
attribute [local instance] fermionAsmSourceLinear
attribute [local instance] fermionAsmSourceMonoidal

local notation "DC" => CStarNorm.monoidalDaggerCompleted D N T

attribute [local instance] fermionAsmProjectionMonoidal

local notation "M" => completedProjectionNorm N

attribute [local instance] fermionAsmProjectionTensor
attribute [local instance] fermionAsmProjectionCompletedMonoidal
attribute [local instance] fermionAsmProjectionCompletedPreadditive
attribute [local instance] fermionAsmProjectionCompletedLinear

local notation "F" => completedProjectionFunctor D N

variable {Ab : Type} [Group Ab] (S : CompletedOrbitSelection (completedProjectionNorm N) Ab)

attribute [local instance] fermionAsmResolves

local notation "J" => completedOrbitIdeal (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "O" => CategoryTheory.Quotient (closedOrbitRel (J))
local notation "q" => CategoryTheory.Quotient.functor (closedOrbitRel (J))
local notation "Dq" => completedOrbitMonoidalDagger (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "OC" => OrbitCut (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point
local notation "DOC" => orbitCutDagger (M) S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point

attribute [local instance] fermionAsmCongruence
attribute [local instance] fermionAsmMonoidal
attribute [local instance] fermionAsmPreadditive
attribute [local instance] fermionAsmLinear
attribute [local instance] fermionAsmProjection
attribute [local instance] fermionAsmOKaroubiMonoidal
attribute [local instance] fermionAsmOKaroubiLinear
attribute [local instance] fermionAsmOKaroubiPreadditive
attribute [local instance] fermionAsmOKaroubiMonoidalLinear
attribute [local instance] fermionAsmCutProjectionMonoidal
attribute [local instance] fermionAsmCutIncl

set_option maxHeartbeats 1200000 in
/-- **The fermion at the pointed cut category, exhibited** (Lemma 17.16 and Section 17): from a point-free
summand of the opening whose image `L` carries a contracting square, the image of `L` in the pointed cut category
carries a unitary contracting square and moves every roster cut, and the left and right actions of the unit
endomorphisms agree on the image of `L` in the orbit quotient. -/
theorem exists_cutFermion_obj
    (squares : ∀ {W X : (M).Completed} (f : W ⟶ X), ∃ g : W ⟶ W, f ≫ (M).dagger.adjoint f = g ≫ (M).dagger.adjoint g)
    {Z : C} (p : Z ⟶ Z) (hp : p ≫ p = p) (hvan : ∀ u : 𝟙_ C ⟶ Z, u ≫ p = 0)
    (hI1 : ∀ e : 𝟙_ C ⟶ 𝟙_ C, leftUnitEnd Z e = rightUnitEnd Z e)
    {L : (M).Completed} (i : L ≅ (F).obj ⟨Z, p, hp⟩) (ε₀ : L ⊗ L ≅ 𝟙_ (M).Completed)
    (hκ₀ : (α_ L L L).hom ≫ (L ◁ ε₀.hom) ≫ (ρ_ L).hom = (ε₀.hom ▷ L) ≫ (λ_ L).hom) :
    ∃ (f : OC) (ε : f ⊗ f ≅ 𝟙_ OC), (DOC).adjoint ε.hom = ε.inv ∧
      (α_ f f f).hom ≫ (f ◁ ε.hom) ≫ (ρ_ f).hom = (ε.hom ▷ f) ≫ (λ_ f).hom ∧
      (∀ r, (orbitRosterPointed S squares).labelShift ε r ≠ r) ∧ f = orbitCompletedCut S L ∧ OrbitUnitCentral S L := by
  let mF := completedProjectionFunctorMonoidal D N
  -- no nonzero arrow from the unit reaches `L`
  have hF := completedProjectionFunctor_pointFree D N p hp (N.completed_comp_eq_zero p hvan)
  have hLM : ∀ g : 𝟙_ (M).Completed ⟶ L, g = 0 := by
    intro g
    have z := hF ((Functor.Monoidal.εIso (F)).inv ≫ g ≫ i.hom)
    calc g = (Functor.Monoidal.εIso (F)).hom ≫ ((Functor.Monoidal.εIso (F)).inv ≫ g ≫ i.hom) ≫ i.inv := by
          simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
      _ = 0 := by rw [z, Limits.zero_comp, Limits.comp_zero]
  have hO : ∀ g : 𝟙_ (O) ⟶ (q).obj L, g = 0 := by
    intro g
    obtain ⟨g₀, rfl⟩ := (q).map_surjective g
    rw [hLM g₀, Functor.map_zero]
  -- the two unit actions agree on `L`
  have hI1M : ∀ e : 𝟙_ (M).Completed ⟶ 𝟙_ (M).Completed, leftUnitEnd L e = rightUnitEnd L e :=
    fun e => unitEnd_eq_of_iso i.symm e (completedProjectionFunctor_unitEnd D N p hp hI1 e)
  -- the unitary square in the completed projection palette
  obtain ⟨g, hg⟩ := squares ε₀.inv
  have hg' : ε₀.inv ≫ S.dagger.adjoint ε₀.inv = g ≫ S.dagger.adjoint g := by
    have e : ∀ {X Y : (M).Completed} (k : X ⟶ Y), S.dagger.adjoint k = (M).dagger.adjoint k := fun k => by
      rw [S.dagger_eq]
    rw [e, e]
    exact hg
  have hκ₁ := squareContracts_comp_unit ε₀ (unitarySquareUnit S.dagger ε₀ g hg') hκ₀
    (by rw [unitarySquareUnit_hom]; exact hI1M g)
  rw [← unitarySquare_eq] at hκ₁
  -- carried to the pointed cut category
  let Qf := (q) ⋙ projectionIncl (Dq)
  have hQ : DaggerTensorFunctor S.dagger (DOC) Qf :=
    (orbitProjection_daggerTensor S).comp (projectionIncl_daggerTensor (Dq))
  refine ⟨Qf.obj L, Functor.Monoidal.μIso Qf L L ≪≫ Qf.mapIso (unitarySquare S.dagger ε₀ g hg') ≪≫
    (Functor.Monoidal.εIso Qf).symm, hQ.square_unitary _ (unitarySquare_unitary S.dagger ε₀ g hg'),
    squareContracts_map Qf _ hκ₁, fun r h => ?_, rfl,
    unitEnd_eq_map (q) (fun e => (q).map_surjective e) hI1M⟩
  -- a fixed roster cut would be isomorphic to its translate
  let P := orbitRosterPointed S squares
  refine orbitRoster_not_shift S squares hO r ?_
  exact (P.labelShiftIso _ r).symm ≪≫ eqToIso (congrArg P.obj h)

end SymPlGH.Evaluation.Symmetric
