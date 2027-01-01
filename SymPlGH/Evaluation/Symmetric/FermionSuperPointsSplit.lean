module

public import SymPlGH.Evaluation.Symmetric.FermionSuperPoints
public import SymPlGH.Evaluation.Symmetric.FermionNeutralSplit
public import SymPlGH.Literature.CompactOpeningOrthonormalSplit

/-!
# Super points from an orthonormal split of a resolved sector

Lemma 17.16. In a linear dagger monoidal category with a scalar-simple
unit, a scalar-simple fermion `f` with a square `ε : f ⊗ f ≅ 𝟙`, no arrows between `𝟙` and `f` and C⋆-positivity
at both, an object `N` resolved by copies of `𝟙` and `f` has orthonormal points
(`FiniteResolution.exists_orthonormal_split`). Their images under an isometry `ι : N → W` whose range absorbs a
product `μ` and a unit `η` of `W` are super points of `W` resolving the range projection `ι† ι`, with the
coefficients of the products and the unit of the points, and every point of `W` in the range is a scalar combination
of them (`exists_superPoints_of_resolution`). C⋆-positivity at the unit gives it at an object with a unitary square
onto the unit (`pos_of_square`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory SymPlGH.CompactOpening

universe u v

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K] [MonoidalPreadditive K]
  [MonoidalLinear ℂ K] {dK : MonoidalDagger K}

/-- **C⋆-positivity at an object with a unitary square onto the unit**, from C⋆-positivity at the unit:
`(ε⁻¹ (g ▷ f)) (ε⁻¹ (g ▷ f))† = c` when `g g† = c`. -/
theorem pos_of_square {f : K} (ε : f ⊗ f ≅ 𝟙_ K) (hε : dK.adjoint ε.hom = ε.inv)
    (posA : ∀ (Y : K) (g : 𝟙_ K ⟶ Y) (c : ℂ), g ≫ dK.adjoint g = c • 𝟙 _ → 0 ≤ c.re)
    (Y : K) (g : f ⟶ Y) (c : ℂ) (hg : g ≫ dK.adjoint g = c • 𝟙 _) : 0 ≤ c.re := by
  apply posA (Y ⊗ f) (ε.inv ≫ (g ▷ f)) c
  have hεi : dK.adjoint ε.inv = ε.hom := by rw [← hε, dK.adjoint_adjoint]
  rw [dK.adjoint_comp, dK.adjoint_whiskerRight, hεi, Category.assoc, ← Category.assoc (g ▷ f),
    ← comp_whiskerRight, hg, MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, Iso.inv_hom_id]

/-- **Super points from an orthonormal split of a resolved sector** (Lemma 17.16). -/
theorem exists_superPoints_of_resolution (hA : ScalarSimple (𝟙_ K)) {f : K} (hB : ScalarSimple f)
    (hAB : ∀ g : 𝟙_ K ⟶ f, g = 0) (hBA : ∀ g : f ⟶ 𝟙_ K, g = 0)
    (posA : ∀ (Y : K) (g : 𝟙_ K ⟶ Y) (c : ℂ), g ≫ dK.adjoint g = c • 𝟙 _ → 0 ≤ c.re)
    (faithfulA : ∀ (Y : K) (g : 𝟙_ K ⟶ Y), g ≫ dK.adjoint g = 0 → g = 0)
    (posB : ∀ (Y : K) (g : f ⟶ Y) (c : ℂ), g ≫ dK.adjoint g = c • 𝟙 _ → 0 ≤ c.re)
    (faithfulB : ∀ (Y : K) (g : f ⟶ Y), g ≫ dK.adjoint g = 0 → g = 0)
    (ε : f ⊗ f ≅ 𝟙_ K) {N W : K} (r : FiniteResolution (fun b : Bool => if b then f else 𝟙_ K) N)
    (ι : N ⟶ W) (hι : ι ≫ dK.adjoint ι = 𝟙 N) (μ : W ⊗ W ⟶ W) (η : 𝟙_ K ⟶ W)
    (hmul : (ι ⊗ₘ ι) ≫ μ ≫ dK.adjoint ι ≫ ι = (ι ⊗ₘ ι) ≫ μ) (hunit : η ≫ dK.adjoint ι ≫ ι = η) :
    ∃ (m m' : ℕ) (U : Fin m → (𝟙_ K ⟶ W)) (V : Fin m' → (f ⟶ W))
      (M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ) (e : Fin m ⊕ Fin m' → ℂ),
      SuperPoints dK ε (dK.adjoint ι ≫ ι) U V μ η M e ∧
      (∀ x : 𝟙_ K ⟶ W, x ≫ dK.adjoint ι ≫ ι = x → ∃ a : Fin m → ℂ, x = ∑ k, a k • U k) ∧
      (∀ y : f ⟶ W, y ≫ dK.adjoint ι ≫ ι = y → ∃ b : Fin m' → ℂ, y = ∑ k, b k • V k) := by
  obtain ⟨m, m', u, v, hu, hv, htot⟩ :=
    r.exists_orthonormal_split (d := dK.toComplexDagger) hA hB hAB hBA posA faithfulA posB faithfulB
  obtain ⟨Mee, Meo, Moe, Moo, e, hee, heo, hoe, hoo, he⟩ :=
    exists_closure hA.scalar hB.scalar hAB hBA u v htot ((ι ⊗ₘ ι) ≫ μ ≫ dK.adjoint ι) (η ≫ dK.adjoint ι) ε
  have hfac : ∀ {X Y : K} (x : X ⟶ N) (y : Y ⟶ N), ((x ≫ ι) ⊗ₘ (y ≫ ι)) ≫ μ =
      ((x ⊗ₘ y) ≫ (ι ⊗ₘ ι) ≫ μ ≫ dK.adjoint ι) ≫ ι := fun x y => by
    rw [Category.assoc, Category.assoc, Category.assoc, hmul, ← Category.assoc, tensorHom_comp_tensorHom]
  have hsum : ∀ {X : K} {n : ℕ} (c : Fin n → ℂ) (w : Fin n → (X ⟶ N)),
      (∑ k, c k • w k) ≫ ι = ∑ k, c k • (w k ≫ ι) := fun c w => by
    simp only [Preadditive.sum_comp, Linear.smul_comp]
  refine ⟨m, m', fun i => u i ≫ ι, fun j => v j ≫ ι, GeneratedReading.frameM Mee Meo Moe Moo, Sum.elim e 0,
    ⟨fun i i' => ?_, fun j j' => ?_, ?_, fun i j => ?_, fun i j => ?_, fun i j => ?_, fun i j => ?_, ?_, ?_, ?_⟩,
      fun x hx => ?_, fun y hy => ?_⟩
  · rw [dK.adjoint_comp, Category.assoc, ← Category.assoc ι, hι, Category.id_comp]
    exact hu i i'
  · rw [dK.adjoint_comp, Category.assoc, ← Category.assoc ι, hι, Category.id_comp]
    exact hv j j'
  · have h : dK.adjoint ι ≫ ι =
        dK.adjoint ι ≫ (∑ i, dK.adjoint (u i) ≫ u i + ∑ j, dK.adjoint (v j) ≫ v j) ≫ ι := by
      rw [htot, Category.id_comp]
    rw [h]
    simp only [dK.adjoint_comp, Preadditive.comp_add, Preadditive.add_comp, Preadditive.comp_sum,
      Preadditive.sum_comp, Category.assoc]
  · change _ = ∑ k, Mee i j k • (u k ≫ ι)
    rw [hfac, ← Category.assoc, hee, hsum]
  · change _ = ∑ k, Meo i j k • (v k ≫ ι)
    rw [hfac, ← Category.assoc, heo, hsum]
  · change _ = ∑ k, Moe i j k • (v k ≫ ι)
    rw [hfac, ← Category.assoc, hoe, hsum]
  · change _ = ∑ k, Moo i j k • (u k ≫ ι)
    rw [hfac, ← Category.assoc, hoo, hsum]
  · change η = ∑ k, e k • (u k ≫ ι)
    rw [← hunit, ← Category.assoc, he, hsum]
  · funext x y z
    rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z <;> rfl
  · funext x
    rcases x with x | x <;> rfl
  · obtain ⟨a, ha⟩ := exists_expand_even hA.scalar hAB u v htot (x ≫ dK.adjoint ι)
    exact ⟨a, by rw [← hx, ← Category.assoc, ha, hsum]⟩
  · obtain ⟨b, hb⟩ := exists_expand_odd hB.scalar hBA u v htot (y ≫ dK.adjoint ι)
    exact ⟨b, by rw [← hy, ← Category.assoc, hb, hsum]⟩

end SymPlGH.Evaluation.Symmetric
