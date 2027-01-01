module

public import SymPlGH.Literature.CompactOpeningDagger
public import SymPlGH.Literature.CompactOpeningBasisCoordinates

/-!
# The square read for the descended adjoint

The right-dual evaluation and conjugate fibre coordinates identify
the descended adjoint with the normalized-basis expression. The
faithful square calculation then applies to the descended map.
-/

@[expose] public section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory
open scoped Classical

universe uS vS uC vC uJ

variable {S : Type uS} [Category.{vS} S] [MonoidalCategory S] [Preadditive S] [Linear ℂ S]
  [MonoidalPreadditive S] [MonoidalLinear ℂ S] [RightRigidCategory S]
variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {I : S ⥤ C} [I.Monoidal] [I.Additive] [I.Linear ℂ]
  {F : S ⥤ ModuleCat.{0} ℂ} [F.Monoidal] [F.Additive] [F.Linear ℂ]
variable {dS : ComplexDagger S} {X Y : C} {J : Type uJ} {γ : J → S} {i : J}
variable (d : MonoidalDagger C) (V : ConjugateFibre F dS)
  (preserves : ∀ {A B : S} (f : A ⟶ B), d.adjoint (I.map f) = I.map (dS.adjoint f))

omit [Preadditive S] [Linear ℂ S] [MonoidalPreadditive S] [MonoidalLinear ℂ S] [RightRigidCategory S]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [I.Additive] [I.Linear ℂ] in
/-- The adjoint of the bent coefficient of `cup` and `s` is the adjoint of `s` whiskered by `A`,
    followed by the associator, the adjoint of the transported cup and the left unitor. -/
theorem adjoint_bentCoefficient {A B : S} (cup : 𝟙_ S ⟶ A ⊗ B) (s : I.obj B ⊗ X ⟶ Y) :
    d.adjoint (bentCoefficient cup s) =
      I.obj A ◁ d.adjoint s ≫ (α_ (I.obj A) (I.obj B) X).inv ≫
        d.adjoint (transportedCup cup) ▷ X ≫ (λ_ X).hom := by
  have unitor : d.adjoint (λ_ X).inv = (λ_ X).hom := by
    rw [← d.adjoint_leftUnitor, d.adjoint_adjoint]
  simp only [bentCoefficient, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight,
    d.adjoint_associator, unitor, Category.assoc]

omit [Preadditive S] [Linear ℂ S] [MonoidalPreadditive S] [MonoidalLinear ℂ S] [RightRigidCategory S]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [I.Additive] [I.Linear ℂ] in
/-- Precomposing a cap coefficient with `I.map a` gives the cap coefficient of the transported cap
    precomposed with `a`. -/
theorem precompose_capCoefficient {A A' B : S} (a : A' ⟶ A) (cap : A ⊗ B ⟶ 𝟙_ S)
    (g : Y ⟶ I.obj B ⊗ X) :
    (I.map a ▷ Y) ≫ capCoefficient cap g =
      I.obj A' ◁ g ≫ (α_ (I.obj A') (I.obj B) X).inv ≫
        ((I.map a ▷ I.obj B) ≫ transportedCap cap) ▷ X ≫ (λ_ X).hom := by
  simp only [capCoefficient, Category.assoc]
  rw [← whisker_exchange_assoc, associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc]

/-- For normalized simple-sector coordinates, the exact cups and fibre
conjugations determine the adjoint that was used in the square read. -/
theorem basisAdjoint_eq_openedAdjoint (B : NormalizedDualBasis F γ) (D : SectorDecomposition γ)
    (e : ∀ k, B.dual k ≅ (γ k)ᘁ)
    (cup : ∀ k, d.adjoint (transportedCup (I := I) (B.pairing k).coevaluation) =
      (I.map (e k).hom ▷ I.obj (γ k)) ≫ transportedCap (ε_ (γ k) ((γ k)ᘁ)))
    (vector : ∀ k (p : Fin (B.dim k)), F.map (e k).hom (B.dualVector k p) = V.conjugate (γ k) (B.basis k p))
    (f : Hom I F X Y) :
    basisAdjoint B D (fun _ => d.adjoint) f = openedAdjoint d V preserves f := by
  let c := (basisEquiv B D).symm f
  have write : basisSum B c.support c = f := by
    rw [← writeBasis_eq_basisSum]
    exact (basisEquiv B D).apply_symm_apply f
  change dualBasisSum B c.support (fun p => d.adjoint (bentCoefficient (B.pairing p.1).coevaluation (c p))) =
    openedAdjoint d V preserves f
  rw [← write]
  simp only [basisSum, dualBasisSum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [openedAdjoint_of, adjoint_bentCoefficient, cup, ← precompose_capCoefficient, of_balance, vector]

/-- The faithful source read is strictly positive on nonzero
coend squares formed by the descended adjoint. -/
theorem expect_openedAdjoint_pos (B : NormalizedDualBasis F γ) (D : SectorDecomposition γ) (hUnit : γ i ≅ 𝟙_ S)
    (e : ∀ k, B.dual k ≅ (γ k)ᘁ)
    (cup : ∀ k, d.adjoint (transportedCup (I := I) (B.pairing k).coevaluation) =
      (I.map (e k).hom ▷ I.obj (γ k)) ≫ transportedCap (ε_ (γ k) ((γ k)ᘁ)))
    (vector : ∀ k (p : Fin (B.dim k)), F.map (e k).hom (B.dualVector k p) = V.conjugate (γ k) (B.basis k p))
    (τ : (X ⟶ X) →ₗ[ℂ] ℂ)
    (nonneg : ∀ (Z : C) (a : X ⟶ Z), 0 ≤ (τ (a ≫ d.adjoint a)).re)
    (strict : ∀ (Z : C) (a : X ⟶ Z), a ≠ 0 → 0 < (τ (a ≫ d.adjoint a)).re)
    (bendInjective : ∀ k, Function.Injective (bentCoefficient (I := I) (X := X) (Y := Y) (B.pairing k).coevaluation))
    (f : Hom I F X Y) (hf : f ≠ 0) : 0 < (τ (expect D hUnit (comp f (openedAdjoint d V preserves f)))).re := by
  rw [← basisAdjoint_eq_openedAdjoint d V preserves B D e cup vector]
  exact expect_basisAdjoint_pos B D hUnit (fun _ => d.adjoint) τ nonneg strict bendInjective f hf

end SymPlGH.CompactOpening
