module

public import SymPlGH.Literature.CompactOpeningComposition

/-!
# Arrows of the compact opening into the moved part of an endomorphism

Lemma 17.19 (`theta_N` is the parity of `N`), Lemma 17.16. Let `θ` be an endomorphism of the
identity functor of the ambient category fixing the objects `I A ⊗ X` of
the sectors. Every coefficient `I A ⊗ X ⟶ N` of an arrow of the compact opening is fixed by `θ` at `N`, by
naturality; so an endomorphism `p` of `N` killing the `θ`-fixed coefficients kills every arrow `X ⟶ N` of the
compact opening (`comp_source_eq_zero_of_fixed`). For `p = (1 - θ_N) / 2`: the arrows of the compact opening into the
`-1` part of an involution `θ_N` vanish (`comp_source_half_eq_zero`).
-/

@[expose] public section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory

universe uS vS uC vC

variable {S : Type uS} [Category.{vS} S] [MonoidalCategory S]
variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {I : S ⥤ C} [I.OplaxMonoidal] {F : S ⥤ ModuleCat.{0} ℂ} [F.LaxMonoidal]

/-- **An endomorphism killing the fixed coefficients kills the arrows of the compact opening**: when `θ` fixes the
objects `I A ⊗ X`, every coefficient `s : I A ⊗ X ⟶ N` satisfies `s ≫ θ_N = s`, and `p` kills those. -/
theorem comp_source_eq_zero_of_fixed (θ : 𝟭 C ⟶ 𝟭 C) {X N : C} (hI : ∀ A, θ.app (I.obj A ⊗ X) = 𝟙 _)
    {p : N ⟶ N} (hp : ∀ {Y : C} (s : Y ⟶ N), s ≫ θ.app N = s → s ≫ p = 0) (f : Hom I F X N) :
    comp f (source p) = 0 := by
  induction f using hom_induction with
  | zero => exact LinearMap.map_zero₂ _ _
  | add f g hf hg => rw [LinearMap.map_add₂, hf, hg, add_zero]
  | pure A s x =>
    rw [comp_of_source]
    have hs : s ≫ θ.app N = s := by
      have h := θ.naturality s
      simp only [Functor.id_map] at h
      rw [h, hI, Category.id_comp]
    rw [hp s hs, of_zero_left]

/-- **The arrows of the compact opening into the `-1` part of an involution vanish**: with `θ` fixing the objects
`I A ⊗ X`, the arrows `X ⟶ N` composed with the image of `(1 - θ_N) / 2` are zero. -/
theorem comp_source_half_eq_zero (θ : 𝟭 C ⟶ 𝟭 C) {X N : C} (hI : ∀ A, θ.app (I.obj A ⊗ X) = 𝟙 _)
    (f : Hom I F X N) : comp f (source ((2 : ℂ)⁻¹ • (𝟙 N - (show N ⟶ N from θ.app N)))) = 0 :=
  comp_source_eq_zero_of_fixed θ hI (fun s hs => by
    rw [Linear.comp_smul, Preadditive.comp_sub, Category.comp_id, hs, sub_self, smul_zero]) f

end SymPlGH.CompactOpening
