module

public import SymPlGH.Literature.CompactOpeningDualSectors

/-!
# Contraction at the trivial sector

The product against a dual-sector coefficient has zero trivial read
away from the paired simple sector. On the paired sector the ambient
coefficient is bent by the cup and the fibre factor is contracted by
the normalized cap.
-/

@[expose] public section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal (ε μ)
open Functor.OplaxMonoidal (η δ)
open scoped TensorProduct

universe uS vS uC vC uJ

variable {S : Type uS} [Category.{vS} S] [MonoidalCategory S] [Preadditive S] [Linear ℂ S]
  [MonoidalPreadditive S] [MonoidalLinear ℂ S]
variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {I : S ⥤ C} [I.Monoidal] [I.Additive] [I.Linear ℂ]
  {F : S ⥤ ModuleCat.{0} ℂ} [F.Monoidal] [F.Additive] [F.Linear ℂ]
variable {J : Type uJ} {γ : J → S} {i k l : J} {X Y Z : C}

/-- The transported cup with the source monoidal unit and tensor identifications. -/
def transportedCup {A B : S} (cup : 𝟙_ S ⟶ A ⊗ B) : 𝟙_ C ⟶ I.obj A ⊗ I.obj B :=
  ε I ≫ I.map cup ≫ δ I A B

/-- Bend the sector leg of a coefficient, as in the diagonal square read. -/
def bentCoefficient {A B : S} (cup : 𝟙_ S ⟶ A ⊗ B) (s : I.obj B ⊗ X ⟶ Y) :
    X ⟶ I.obj A ⊗ Y :=
  (λ_ X).inv ≫ (transportedCup (I := I) cup ▷ X) ≫ (α_ (I.obj A) (I.obj B) X).hom ≫ I.obj A ◁ s

/-- The bent coefficient map is injective. -/
theorem bentCoefficient_injective {A B : S} [ExactPairing (I.obj A) (I.obj B)]
    (cup : 𝟙_ S ⟶ A ⊗ B) (hCup : transportedCup (I := I) cup = η_ (I.obj A) (I.obj B)) :
    Function.Injective (bentCoefficient (I := I) (X := X) (Y := Y) cup) := by
  intro s t h
  apply (tensorLeftHomEquiv X (I.obj A) (I.obj B) Y).injective
  simpa only [bentCoefficient, hCup, tensorLeftHomEquiv, Equiv.coe_fn_mk] using h

/-- The fibre contraction of a pair of vectors. -/
def fibreCap {A B : S} (cap : A ⊗ B ⟶ 𝟙_ S) (a : F.obj A) (b : F.obj B) : ℂ :=
  (μ F A B ≫ F.map cap ≫ η F) (a ⊗ₜ[ℂ] b)

/-- The expectation of a composite with the dual vanishes off the diagonal. -/
theorem expect_comp_dual_offdiag (R : SectorDecomposition γ) (hUnit : γ i ≅ 𝟙_ S)
    (hkl : k ≠ l) (dual : S) [ExactPairing dual (γ k)]
    (s : I.obj (γ l) ⊗ X ⟶ Y) (x : F.obj (γ l))
    (t : I.obj dual ⊗ Y ⟶ Z) (y : F.obj dual) :
    expect R hUnit (comp (of (γ l) s x) (of dual t y)) = 0 := by
  rw [comp_of, compPure]
  exact expect_of_no_unit_summand R hUnit (dualPair_hom_zero R hUnit hkl dual) _ _

/-- For a cap that is a left inverse of the unit of the pairing, the expectation of the composite
    of a `γ k` term with a dual term is the fibre cap of their points times the bent coefficient
    followed by `t`. -/
theorem expect_comp_dual (R : SectorDecomposition γ) (hUnit : γ i ≅ 𝟙_ S)
    (dual : S) [ExactPairing dual (γ k)]
    (cap : dual ⊗ γ k ⟶ 𝟙_ S) (hcap : η_ dual (γ k) ≫ cap = 𝟙 _)
    (s : I.obj (γ k) ⊗ X ⟶ Y) (x : F.obj (γ k))
    (t : I.obj dual ⊗ Y ⟶ Z) (y : F.obj dual) :
    expect R hUnit (comp (of (γ k) s x) (of dual t y)) =
      fibreCap cap y x • (bentCoefficient (η_ dual (γ k)) s ≫ t) := by
  rw [comp_of, compPure, expect_of_unit_resolution R hUnit
    (hUnit.hom ≫ η_ dual (γ k)) (cap ≫ hUnit.inv) (dualPair_unit_resolution R hUnit dual cap hcap),
    expect_of_unit]
  congr 1
  · change ((μ F dual (γ k) ≫ F.map (cap ≫ hUnit.inv) ≫ F.map hUnit.hom ≫ η F)
        (y ⊗ₜ[ℂ] x)) = _
    simp only [← F.map_comp_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, fibreCap]
  · simp only [unitCoefficientMap, Linear.leftComp_apply, bentCoefficient, compositionCoefficient,
      transportedCup, comp_whiskerRight, Category.assoc]
    rw [← comp_whiskerRight_assoc (I.map hUnit.inv) (I.map (hUnit.hom ≫ η_ dual (γ k))),
      ← I.map_comp, Iso.inv_hom_id_assoc]

end SymPlGH.CompactOpening
