module

public import SymPlGH.Decision.Spaces.Pair.RangeDetector
public import SymPlGH.Decision.Spaces.Pair.NaturalFrobenius
public import SymPlGH.Decision.Spaces.Pair.CentralUnits
public import SymPlGH.Decision.Loops.Cut.Ranges
public import SymPlGH.Decision.Spaces.Pair.EnvelopeDetector
public import SymPlGH.Decision.Spaces.Pair.CornerPair

/-!
# Frobenius objects of the natural ranges, and the unit actions at a central unit component

See Section 43.

* `natRangeFrobenius`: a special dagger Frobenius algebra of the base is one of the ranges natural for a
  detector, on the range of the identity of its object (`natRangeId`), which is natural for every detector.
* `blockMap_isometry`: a one-block map of the matrix envelope between products of two one-summand objects is an
  isometry when its block is.
* `CentralUnit.lact_eq_ract`: a central unit component acts in the same way on both sides of every
  self-adjoint range, as required of the letters of the pair data compressed to its corner.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Symmetry
open SymPlGH.IdempotentCompletion SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces.Words

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C}

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

section NatRange

variable {X : DetectorPassage d}

/-- **The range of the identity of an object**, natural for every detector. -/
def natRangeId (Y : C) : NatRanges X :=
  ⟨⟨⟨Y, 𝟙 Y, Category.comp_id _⟩, d.adjoint_id Y⟩, DetectorPassage.natural_id _⟩

/-- **A special dagger Frobenius algebra of the base as one of the natural ranges**, on the range of the
identity of its object: the product, unit and laws are those of the base. -/
def natRangeFrobenius (B : FrobeniusAlgebra d) : FrobeniusAlgebra (natRangeDagger X) where
  obj := natRangeId B.obj
  mul := ObjectProperty.homMk (ObjectProperty.homMk ⟨B.mul, by
    change (𝟙 B.obj ⊗ₘ 𝟙 B.obj) ≫ B.mul ≫ 𝟙 B.obj = B.mul
    rw [MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.comp_id]⟩)
  unit := ObjectProperty.homMk (ObjectProperty.homMk ⟨B.unit, by
    change 𝟙 (𝟙_ C) ≫ B.unit ≫ 𝟙 B.obj = B.unit
    rw [Category.id_comp, Category.comp_id]⟩)
  mul_assoc := by
    apply natRangeUnd_injective
    change (B.mul ⊗ₘ 𝟙 B.obj) ≫ B.mul =
      (((𝟙 B.obj ⊗ₘ 𝟙 B.obj) ⊗ₘ 𝟙 B.obj) ≫ (α_ B.obj B.obj B.obj).hom) ≫ (𝟙 B.obj ⊗ₘ B.mul) ≫ B.mul
    rw [MonoidalCategory.id_tensorHom_id, MonoidalCategory.id_tensorHom_id, Category.id_comp,
      MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom]
    exact B.mul_assoc
  unit_mul := by
    apply natRangeUnd_injective
    change (𝟙 B.obj ≫ (λ_ B.obj).inv) ≫ (B.unit ⊗ₘ 𝟙 B.obj) ≫ B.mul = 𝟙 B.obj
    rw [Category.id_comp, MonoidalCategory.tensorHom_id]
    exact B.unit_mul
  mul_unit := by
    apply natRangeUnd_injective
    change (𝟙 B.obj ≫ (ρ_ B.obj).inv) ≫ (𝟙 B.obj ⊗ₘ B.unit) ≫ B.mul = 𝟙 B.obj
    rw [Category.id_comp, MonoidalCategory.id_tensorHom]
    exact B.mul_unit
  special := by
    apply natRangeUnd_injective
    change d.adjoint B.mul ≫ B.mul = 𝟙 B.obj
    exact B.special
  frobenius := by
    apply natRangeUnd_injective
    change (𝟙 B.obj ⊗ₘ d.adjoint B.mul) ≫ ((𝟙 B.obj ⊗ₘ (𝟙 B.obj ⊗ₘ 𝟙 B.obj)) ≫
        (α_ B.obj B.obj B.obj).inv) ≫ (B.mul ⊗ₘ 𝟙 B.obj) = B.mul ≫ d.adjoint B.mul
    rw [MonoidalCategory.id_tensorHom_id, MonoidalCategory.id_tensorHom_id, Category.id_comp,
      MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom]
    exact B.frobenius

end NatRange

section Envelope

open SymPlGH.MatrixEnvelope SymPlGH.Evaluation.Odd.Detectors

set_option backward.isDefEq.respectTransparency.types false

local notation "E" => Mat_.embedding C

/-- **A one-block map of the envelope between products of two one-summand objects is an isometry** when its
block is. -/
theorem blockMap_isometry {A B A' B' : C} (f : A ⊗ B ⟶ A' ⊗ B') (hf : f ≫ d.adjoint f = 𝟙 _) :
    route (X := (E).obj A ⊗ (E).obj B) (Y := (E).obj A' ⊗ (E).obj B') (Equiv.refl _) (fun _ => f) ≫
      (Envelope.monoidalDagger d).adjoint
        (route (X := (E).obj A ⊗ (E).obj B) (Y := (E).obj A' ⊗ (E).obj B') (Equiv.refl _) (fun _ => f)) =
      𝟙 _ := by
  apply Mat_.hom_ext
  rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩
  rw [route_comp, Envelope.monoidalDagger_adjoint_apply, route_apply, Mat_.id_apply_self]
  exact hf

end Envelope

/-- **A central unit component acts in the same way on both sides of every self-adjoint range.** -/
theorem CentralUnit.lact_eq_ract {o : 𝟙_ C ⟶ 𝟙_ C} (hc : CentralUnit d o) (Y : TargetRanges d) :
    lact (unitK d o) Y = ract (unitK d o) Y := by
  apply SymPlGH.Decision.Loops.Cut.und_injective
  rw [SymPlGH.Decision.Loops.Cut.und_lact_unitK, SymPlGH.Decision.Loops.Cut.und_ract_unitK]
  have h := hc.central Y.obj.X
  change lact o Y.obj.X = ract o Y.obj.X at h
  rw [h]


/-! ### Pair data from an isometry into a detector range -/

section PairData

attribute [local instance] Corner.monoidal

variable {Ξ : Type} {Xs : Ξ → DetectorPassage d} {gens : Set (NaturalCat Xs)} (R : DetectorRanges Xs gens)

/-- **The pair data of an object of `Tc` and a detector range with the identity projection** (Lemma 43.6,
with the pair isometry): an isometry `A A → X A` of the ambient natural for every detector, the
identity as reordering of `A`
with itself, and the half-braiding of the detector range with `A`. -/
theorem pairData_of_isometry (x : Ξ) (hproj : R.proj x = 𝟙 _) (A : NaturalComponent Xs gens)
    (j : A.obj.obj ⊗ A.obj.obj ⟶ (Xs x).obj ⊗ A.obj.obj) (hj : ∀ y, (Xs y).Natural j)
    (hiso : j ≫ d.adjoint j = 𝟙 _) :
    PairData (Ltr := Unit) (DaggerKaroubi.monoidalDagger (tcDagger Xs gens))
      (fun _ => incl (tcDagger Xs gens) A) (fun _ => R.letter x) where
  J _ := by
    let jtc : A ⊗ A ⟶ R.tcObjOf x ⊗ A := ObjectProperty.homMk ⟨j, hj⟩
    have htp : R.tcProj x = 𝟙 _ := (tcObj Xs gens).ι.map_injective (WideSubcategory.hom_ext _ hproj)
    refine ⟨ObjectProperty.homMk ⟨jtc, ?_⟩, ?_⟩
    · change (𝟙 A ⊗ₘ 𝟙 A) ≫ jtc ≫ (R.tcProj x ⊗ₘ 𝟙 A) = jtc
      rw [htp, MonoidalCategory.id_tensorHom_id, MonoidalCategory.id_tensorHom_id, Category.id_comp,
        Category.comp_id]
    · unfold IsIsometry
      apply SymPlGH.Decision.Loops.Cut.und_injective
      change jtc ≫ (tcDagger Xs gens).adjoint jtc = 𝟙 A ⊗ₘ 𝟙 A
      rw [MonoidalCategory.id_tensorHom_id]
      apply (tcObj Xs gens).ι.map_injective
      apply WideSubcategory.hom_ext
      exact hiso
  swap _ _ := ⟨𝟙 _, by rw [(DaggerKaroubi.monoidalDagger (tcDagger Xs gens)).adjoint_id, Category.comp_id],
    by rw [(DaggerKaroubi.monoidalDagger (tcDagger Xs gens)).adjoint_id, Category.comp_id]⟩
  half _ _ := ⟨R.tcRangeCentralLetters.hb x _, R.tcRangeCentralLetters.unitary' x _,
    R.tcRangeCentralLetters.unitary x _⟩

/-- **The pair data compressed to a central unit component**: `pairData_of_isometry` in the corner. -/
theorem cornerPairData_of_isometry {o : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens)}
    [Fact (UnitProj (tcDagger Xs gens) o)] (hc : CentralUnit (tcDagger Xs gens) o) (x : Ξ)
    (hproj : R.proj x = 𝟙 _) (A : NaturalComponent Xs gens)
    (j : A.obj.obj ⊗ A.obj.obj ⟶ (Xs x).obj ⊗ A.obj.obj) (hj : ∀ y, (Xs y).Natural j)
    (hiso : j ≫ d.adjoint j = 𝟙 _) :
    PairData (Ltr := Unit) (Corner.dagger (d := tcDagger Xs gens) (o := o))
      (fun _ => cmp o (incl (tcDagger Xs gens) A)) (fun _ => cmp o (R.letter x)) :=
  cornerPairData (pairData_of_isometry R x hproj A j hj hiso) (fun _ => hc.lact_eq_ract _)
    (fun _ => hc.lact_eq_ract _)

end PairData

end SymPlGH.Decision.Spaces.Pair
