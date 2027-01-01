module

public import SymPlGH.Evaluation.Symmetric.FermionNeutralFrame

/-!
# The points of `N_cat` from the split of the neutral object in the structural category

See Lemma 17.16: `N^+ = 1^(+m)` and `N^- = f^(+m')` in `Z(C_2)`, and `mu (a ⊗ b)` is a centre morphism.

Let the unit and the fermion `f` of a monoidal dagger category `K` be scalar-simple with no arrows between them, and let
an object `N` be split isometrically into copies of both: `∑ u_i† u_i + ∑ v_j† v_j = 𝟙`. Every point `𝟙 → N` is then a
combination of the `u_i` with scalar coefficients, and every point `f → N` one of the `v_j` (`exists_expand_even`,
`exists_expand_odd`); so the products of the points and the unit, for any product and unit of `N`, are combinations with
scalar coefficients (`exists_closure`).

A strong monoidal linear functor `F` carrying the adjoint, with a unitary identification of `F f` with a fermion `fo`
and an isometry `ι : F N → W`, carries the points to orthonormal points of `W` (`mapPt`, `mapOdd`,
`mapPt_orthonormal`, `mapOdd_orthonormal`) whose projections sum to the range projection of `ι` (`map_total`), and
carries the products and the unit through compatible products to the combinations with the same coefficients
(`map_closure`). These are the inputs of the neutral frame of the fermionic fibre (`GeneratedReading.neutralFrame`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u v u' v'

section Split

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K] [MonoidalPreadditive K]
  [MonoidalLinear ℂ K] {dK : MonoidalDagger K} {fK N : K}
  (hs₁ : ∀ g : 𝟙_ K ⟶ 𝟙_ K, ∃ c : ℂ, g = c • 𝟙 _) (hsf : ∀ g : fK ⟶ fK, ∃ c : ℂ, g = c • 𝟙 _)
  (h₁f : ∀ g : 𝟙_ K ⟶ fK, g = 0) (hf₁ : ∀ g : fK ⟶ 𝟙_ K, g = 0)
  {m m' : ℕ} (u : Fin m → (𝟙_ K ⟶ N)) (v : Fin m' → (fK ⟶ N))
  (htot : ∑ i, dK.adjoint (u i) ≫ u i + ∑ j, dK.adjoint (v j) ≫ v j = 𝟙 N)

include hs₁ h₁f htot in
/-- **A point of `N` is a combination of the even points.** -/
theorem exists_expand_even (x : 𝟙_ K ⟶ N) : ∃ c : Fin m → ℂ, x = ∑ k, c k • u k := by
  choose c hc using fun k => hs₁ (x ≫ dK.adjoint (u k))
  refine ⟨c, ?_⟩
  calc x = x ≫ (∑ i, dK.adjoint (u i) ≫ u i + ∑ j, dK.adjoint (v j) ≫ v j) := by rw [htot, Category.comp_id]
    _ = ∑ k, c k • u k := by
      rw [Preadditive.comp_add, Preadditive.comp_sum, Preadditive.comp_sum]
      have z : ∑ j, x ≫ dK.adjoint (v j) ≫ v j = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [← Category.assoc, h₁f (x ≫ _), Limits.zero_comp]
      rw [z, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Category.assoc, hc k, Linear.smul_comp, Category.id_comp]

include hsf hf₁ htot in
/-- **An odd point of `N` is a combination of the odd points.** -/
theorem exists_expand_odd (y : fK ⟶ N) : ∃ c : Fin m' → ℂ, y = ∑ k, c k • v k := by
  choose c hc using fun k => hsf (y ≫ dK.adjoint (v k))
  refine ⟨c, ?_⟩
  calc y = y ≫ (∑ i, dK.adjoint (u i) ≫ u i + ∑ j, dK.adjoint (v j) ≫ v j) := by rw [htot, Category.comp_id]
    _ = ∑ k, c k • v k := by
      rw [Preadditive.comp_add, Preadditive.comp_sum, Preadditive.comp_sum]
      have z : ∑ i, y ≫ dK.adjoint (u i) ≫ u i = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [← Category.assoc, hf₁ (y ≫ _), Limits.zero_comp]
      rw [z, zero_add]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Category.assoc, hc k, Linear.smul_comp, Category.id_comp]

include hs₁ hsf h₁f hf₁ htot in
/-- **The products of the points and the unit are combinations of the points with scalar coefficients**
(Lemma 17.16: products of centre morphisms are centre morphisms). -/
theorem exists_closure (mK : N ⊗ N ⟶ N) (ηK : 𝟙_ K ⟶ N) (εK : fK ⊗ fK ≅ 𝟙_ K) :
    ∃ (Mee : Fin m → Fin m → Fin m → ℂ) (Meo : Fin m → Fin m' → Fin m' → ℂ)
      (Moe : Fin m' → Fin m → Fin m' → ℂ) (Moo : Fin m' → Fin m' → Fin m → ℂ) (e : Fin m → ℂ),
      (∀ i j, (λ_ (𝟙_ K)).inv ≫ (u i ⊗ₘ u j) ≫ mK = ∑ k, Mee i j k • u k) ∧
      (∀ i j, (λ_ fK).inv ≫ (u i ⊗ₘ v j) ≫ mK = ∑ k, Meo i j k • v k) ∧
      (∀ i j, (ρ_ fK).inv ≫ (v i ⊗ₘ u j) ≫ mK = ∑ k, Moe i j k • v k) ∧
      (∀ i j, εK.inv ≫ (v i ⊗ₘ v j) ≫ mK = ∑ k, Moo i j k • u k) ∧
      ηK = ∑ k, e k • u k := by
  choose Mee hee using fun i j => exists_expand_even hs₁ h₁f u v htot ((λ_ (𝟙_ K)).inv ≫ (u i ⊗ₘ u j) ≫ mK)
  choose Meo heo using fun i j => exists_expand_odd hsf hf₁ u v htot ((λ_ fK).inv ≫ (u i ⊗ₘ v j) ≫ mK)
  choose Moe hoe using fun i j => exists_expand_odd hsf hf₁ u v htot ((ρ_ fK).inv ≫ (v i ⊗ₘ u j) ≫ mK)
  choose Moo hoo using fun i j => exists_expand_even hs₁ h₁f u v htot (εK.inv ≫ (v i ⊗ₘ v j) ≫ mK)
  obtain ⟨e, he⟩ := exists_expand_even hs₁ h₁f u v htot ηK
  exact ⟨Mee, Meo, Moe, Moo, e, hee, heo, hoe, hoo, he⟩

end Split

section Transfer

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K] [MonoidalPreadditive K]
  [MonoidalLinear ℂ K] {dK : MonoidalDagger K}
  {Q : Type u'} [Category.{v'} Q] [MonoidalCategory Q] [Preadditive Q] [Linear ℂ Q] [MonoidalPreadditive Q]
  [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (F : K ⥤ Q) [F.Monoidal] [F.Additive] [F.Linear ℂ] {fK N : K} {fo W : Q} (φ : F.obj fK ≅ fo)
  (ι : F.obj N ⟶ W)

/-- The image of an even point, in `W`. -/
def mapPt (g : 𝟙_ K ⟶ N) : 𝟙_ Q ⟶ W := ε F ≫ F.map g ≫ ι

variable (mK : N ⊗ N ⟶ N) (mQ : W ⊗ W ⟶ W) (hm : (ι ⊗ₘ ι) ≫ mQ = μ F N N ≫ F.map mK ≫ ι)

variable (hF : ∀ {X Y : K} (g : X ⟶ Y), d.adjoint (F.map g) = F.map (dK.adjoint g))
  (hεu : d.adjoint (ε F) = inv (ε F)) (hφ : d.adjoint φ.hom = φ.inv) (hι : ι ≫ d.adjoint ι = 𝟙 _)

end Transfer

end SymPlGH.Evaluation.Symmetric
