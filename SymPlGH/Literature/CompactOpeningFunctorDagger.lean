module

public import SymPlGH.Literature.CompactOpeningFunctor
public import SymPlGH.Literature.CompactOpeningDagger

/-!
# The change of ambient commutes with the coend daggers

Section 13, the extension of the first opening by extras (Lemma 16.4).
A strong monoidal, dagger-preserving change of ambient `K` with unitary tensor comparison, along a
unitary monoidal identification `τ` of the sector images, carries the conjugate-dual adjoint of the
compact coend to that of the target (`mapHom_openedAdjoint`). On a pure arrow both sides are pure
arrows on the conjugate vector; their coefficients agree because the transported evaluation of the
target is the image under `K` of the transported evaluation of the source, conjugated by `τ` and the
comparisons of `K` (`transportedCap_map`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal (ε μ)
open Functor.OplaxMonoidal (η δ)

universe uS vS uC vC uD vD

variable {S : Type uS} [Category.{vS} S] [MonoidalCategory S]
variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C]
variable {D : Type uD} [Category.{vD} D] [MonoidalCategory D]
variable {I : S ⥤ C} [I.Monoidal] {I' : S ⥤ D} [I'.Monoidal]
variable (K : C ⥤ D) [K.Monoidal]
variable (τ : I' ≅ I ⋙ K) [hτ : NatTrans.IsMonoidal τ.hom]
variable {X Y : C}

include hτ in
/-- The unit comparison of the target sector functor through `τ`. -/
theorem comparison_unit_eq : η I' = τ.hom.app (𝟙_ S) ≫ K.map (η I) ≫ η K := by
  have h : τ.hom.app (𝟙_ S) ≫ K.map (η I) = η I' ≫ ε K := by
    apply (cancel_epi (ε I')).mp
    simp only [← Category.assoc, NatTrans.IsMonoidal.unit, Functor.LaxMonoidal.comp_ε,
      Functor.Monoidal.ε_η, Category.id_comp]
    rw [Category.assoc, ← K.map_comp, Functor.Monoidal.ε_η, K.map_id, Category.comp_id]
  rw [reassoc_of% h, Functor.Monoidal.ε_η, Category.comp_id]

include hτ in
/-- **The transported evaluation through a change of ambient.** -/
theorem transportedCap_map {A B : S} (cap : A ⊗ B ⟶ 𝟙_ S) :
    transportedCap (I := I') cap =
      (τ.hom.app A ⊗ₘ τ.hom.app B) ≫ μ K _ _ ≫ K.map (transportedCap (I := I) cap) ≫ η K := by
  have ht : μ I' A B ≫ τ.hom.app (A ⊗ B) =
      (τ.hom.app A ⊗ₘ τ.hom.app B) ≫ μ K _ _ ≫ K.map (μ I A B) := by
    first | rw [NatTrans.IsMonoidal.tensor, Functor.LaxMonoidal.comp_μ] | (rw [NatTrans.IsMonoidal.tensor]; dsimp only; rw [Functor.LaxMonoidal.comp_μ])
  have hn : I'.map cap ≫ τ.hom.app (𝟙_ S) = τ.hom.app (A ⊗ B) ≫ K.map (I.map cap) :=
    τ.hom.naturality cap
  simp only [transportedCap, comparison_unit_eq K τ, K.map_comp, Category.assoc]
  rw [reassoc_of% hn, reassoc_of% ht]

include hτ in
/-- The cap coefficient after the change of ambient. -/
theorem mapCoefficient_capCoefficient {A B : S} (cap : A ⊗ B ⟶ 𝟙_ S) (g : Y ⟶ I.obj B ⊗ X) :
    mapCoefficient K τ (capCoefficient (I := I) cap g) =
      capCoefficient (I := I') cap (K.map g ≫ δ K _ _ ≫ τ.inv.app B ▷ K.obj X) := by
  rw [capCoefficient, capCoefficient, transportedCap_map K τ]
  simp only [mapCoefficient, K.map_comp]
  rw [← Functor.LaxMonoidal.μ_natural_right_assoc, Functor.Monoidal.map_associator_inv_assoc,
    Functor.Monoidal.μ_δ_assoc, ← Functor.LaxMonoidal.μ_natural_left_assoc,
    Functor.Monoidal.map_leftUnitor, Functor.Monoidal.μ_δ_assoc]
  simp only [whiskerLeft_comp, comp_whiskerRight, tensorHom_def, Functor.comp_obj, Category.assoc]
  rw [← associator_inv_naturality_left_assoc]
  simp only [whisker_exchange_assoc]
  rw [← associator_inv_naturality_middle_assoc,
    ← whiskerLeft_comp_assoc (K.obj (I.obj A)) (τ.inv.app B ▷ K.obj X), ← comp_whiskerRight,
    Iso.inv_hom_id_app]
  simp only [Functor.comp_obj, id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp]

variable [Preadditive C] [Linear ℂ C] [Preadditive D] [Linear ℂ D]
variable (dC : MonoidalDagger C) (dD : MonoidalDagger D)
variable (hK : ∀ {X Y : C} (f : X ⟶ Y), dD.adjoint (K.map f) = K.map (dC.adjoint f))
  (hμ : ∀ X Y : C, dD.adjoint (μ K X Y) = δ K X Y)
  (hτ' : ∀ A : S, dD.adjoint (τ.hom.app A) = τ.inv.app A)

omit [MonoidalCategory S] in
include hK hμ hτ' in
/-- The adjoint of a coefficient after the change of ambient. -/
theorem adjoint_mapCoefficient {A : S} (s : I.obj A ⊗ X ⟶ Y) :
    dD.adjoint (mapCoefficient K τ s) = K.map (dC.adjoint s) ≫ δ K _ _ ≫ τ.inv.app A ▷ K.obj X := by
  rw [mapCoefficient, dD.adjoint_comp, dD.adjoint_comp, dD.adjoint_whiskerRight, hK, hμ, hτ',
    Category.assoc]

variable [Preadditive S] [Linear ℂ S] [RightRigidCategory S]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [MonoidalPreadditive D] [MonoidalLinear ℂ D]
  [K.Additive] [K.Linear ℂ]
variable {dS : ComplexDagger S} {F : S ⥤ ModuleCat.{0} ℂ} [F.LaxMonoidal] (V : ConjugateFibre F dS)
  (preserves : ∀ {A B : S} (f : A ⟶ B), dC.adjoint (I.map f) = I.map (dS.adjoint f))
  (preserves' : ∀ {A B : S} (f : A ⟶ B), dD.adjoint (I'.map f) = I'.map (dS.adjoint f))

include hτ hK hμ hτ' in
/-- **The change of ambient commutes with the coend daggers.** A strong monoidal functor of the
ambient categories that preserves the adjoint and has unitary tensor comparison, along a unitary
monoidal identification of the sector images, intertwines the conjugate-dual adjoints of the two
compact coends. -/
theorem mapHom_openedAdjoint (f : Hom I F X Y) :
    mapHom K τ (openedAdjoint dC V preserves f) = openedAdjoint dD V preserves' (mapHom K τ f) := by
  induction f using hom_induction with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | pure A s x =>
    rw [openedAdjoint_of, mapHom_of, mapHom_of, openedAdjoint_of, mapCoefficient_capCoefficient,
      adjoint_mapCoefficient K τ dC dD hK hμ hτ']

end SymPlGH.CompactOpening
