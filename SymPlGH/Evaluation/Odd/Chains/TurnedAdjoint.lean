module

public import SymPlGH.Evaluation.Odd.Detectors.DensityCarriers
public import SymPlGH.Evaluation.Odd.Fine.CutHostCable
public import SymPlGH.Evaluation.Odd.Fine.CutCrossings

/-!
# The `*`-law of a turned action (Lemma 15.17)

Lemma 15.17 (the centre point acts on the pair word
by the host product).

In a monoidal dagger category:

* `legR_adjoint_of_cup`: a right leg `ℓ = (Wᵛ ◁ χ) ε` of a chart `χ : H → W Wᵛ` with the `*`-law
  `Ω (W Wᵛ ◁ χ†) = c (χ ▷ H)` (`Ω` the nested cup, `ε = η₂†`, the snake of `η₁`) has `ℓ† = ρ⁻¹ (Wᵛ ◁ c) α⁻¹ (ℓ ▷ H)`;
* `turned_adjoint_of_leg`: turned to the left by a unitary passage natural for the leg, with the cup `c τ†` passing
  `Wᵛ` (`DetectorPassage.cup_passes_cable`: a unit passing literally, a product passing as the cable of its inputs, a map of
  cables), `(pass ℓ)† = λ⁻¹ ((c τ†) ▷ Wᵛ) α (H ◁ pass ℓ)`;
* `cut_adjoint_of_turned`: cut by a self-adjoint projection fixing both legs of the cup (`crossCup_centre`, for the
  projection onto the centre: natural for the self-passage, a bimodule map over the centre), the same law holds with
  the cut cup.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair.DetectorPassage

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Fine

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **The adjoint of a map passing `T` passes `T` backwards**: from `(f ▷ T) q = p (T ◁ f)` with `q q† = 1` and
`p† p = 1`, `(f† ▷ T) p = q (T ◁ f†)`. -/
theorem flip_adjoint {A B T : C} {p : A ⊗ T ⟶ T ⊗ A} {q : B ⊗ T ⟶ T ⊗ B} {f : A ⟶ B}
    (h : (f ▷ T) ≫ q = p ≫ (T ◁ f)) (hq : q ≫ d.adjoint q = 𝟙 _) (hp : d.adjoint p ≫ p = 𝟙 _) :
    (d.adjoint f ▷ T) ≫ p = q ≫ (T ◁ d.adjoint f) := by
  have h' := congrArg d.adjoint h
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight] at h'
  calc (d.adjoint f ▷ T) ≫ p = q ≫ (d.adjoint q ≫ (d.adjoint f ▷ T)) ≫ p := by
        rw [Category.assoc, reassoc_of% hq]
    _ = q ≫ (T ◁ d.adjoint f) ≫ d.adjoint p ≫ p := by rw [h', Category.assoc]
    _ = q ≫ (T ◁ d.adjoint f) := by rw [hp, Category.comp_id]

/-- **The cup of a product passes `T`**: for a unit passing `T` literally, a product passing `T` as the cable of
its inputs and a map of cables `τ`, the state `u m† τ†` passes `T` as the cable. -/
theorem cup_passes_cable (X : DetectorPassage d) (T : C) (u : 𝟙_ C ⟶ X.obj) (m : X.obj ⊗ X.obj ⟶ X.obj)
    (τ : X.obj ⊗ X.obj ⟶ X.obj ⊗ X.obj) (hu : (λ_ T).inv ≫ (u ▷ T) ≫ X.pass T = (ρ_ T).inv ≫ (T ◁ u))
    (hm : X.MulFlip m T) (hτ : Flips (cable X X) (cable X X) τ T) :
    (λ_ T).inv ≫ (((u ≫ d.adjoint m) ≫ d.adjoint τ) ▷ T) ≫ cablePass X X T =
      (ρ_ T).inv ≫ (T ◁ ((u ≫ d.adjoint m) ≫ d.adjoint τ)) := by
  have h1 : (d.adjoint m ▷ T) ≫ cablePass X X T = X.pass T ≫ (T ◁ d.adjoint m) :=
    flip_adjoint hm (X.unitary' T) ((cable X X).unitary T)
  have h2 : (d.adjoint τ ▷ T) ≫ cablePass X X T = cablePass X X T ≫ (T ◁ d.adjoint τ) :=
    flip_adjoint hτ ((cable X X).unitary' T) ((cable X X).unitary T)
  simp only [comp_whiskerRight, Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [h2, reassoc_of% h1, reassoc_of% hu]

end SymPlGH.Decision.Spaces.Pair.DetectorPassage

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- The contraction of the first two letters of `Wᵛ ⊗ (W ⊗ A)` is natural in `A`. -/
theorem contract_natural {W Wv A B : C} (ε : Wv ⊗ W ⟶ 𝟙_ C) (f : A ⟶ B) :
    (Wv ◁ W ◁ f) ≫ (α_ Wv W B).inv ≫ (ε ▷ B) ≫ (λ_ B).hom = (α_ Wv W A).inv ≫ (ε ▷ A) ≫ (λ_ A).hom ≫ f := by
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]

/-- **The snake through a nested cup**: contracting `Wᵛ` with the outer letter of the nested cup of `η₁`, `η₂`
leaves `η₂` beside `Wᵛ`. -/
theorem nestCup_snake {W Wv : C} (η₁ : 𝟙_ C ⟶ W ⊗ Wv) (η₂ : 𝟙_ C ⟶ Wv ⊗ W) (ε : Wv ⊗ W ⟶ 𝟙_ C)
    (hsn : (ρ_ Wv).inv ≫ (Wv ◁ η₁) ≫ (α_ Wv W Wv).inv ≫ (ε ▷ Wv) ≫ (λ_ Wv).hom = 𝟙 Wv) :
    (ρ_ Wv).inv ≫ (Wv ◁ Detectors.nestCup η₁ η₂) ≫ (α_ Wv (W ⊗ Wv) (W ⊗ Wv)).inv ≫
        (((α_ Wv W Wv).inv ≫ (ε ▷ Wv) ≫ (λ_ Wv).hom) ▷ (W ⊗ Wv)) =
      (λ_ Wv).inv ≫ (η₂ ▷ Wv) ≫ (α_ Wv W Wv).hom := by
  have e1 : (ρ_ Wv).inv ≫ (Wv ◁ Detectors.nestCup η₁ η₂) ≫ (α_ Wv (W ⊗ Wv) (W ⊗ Wv)).inv ≫
        (((α_ Wv W Wv).inv ≫ (ε ▷ Wv) ≫ (λ_ Wv).hom) ▷ (W ⊗ Wv)) =
      (ρ_ Wv).inv ≫ (Wv ◁ η₁) ≫ (Wv ◁ W ◁ ((λ_ Wv).inv ≫ (η₂ ▷ Wv) ≫ (α_ Wv W Wv).hom)) ≫
        (α_ Wv W (Wv ⊗ (W ⊗ Wv))).inv ≫ (ε ▷ (Wv ⊗ (W ⊗ Wv))) ≫ (λ_ (Wv ⊗ (W ⊗ Wv))).hom := by
    unfold Detectors.nestCup
    monoidal
  rw [e1, contract_natural]
  simp only [← Category.assoc] at hsn ⊢
  rw [hsn, Category.id_comp]

variable (d : MonoidalDagger C)

/-- **The `*`-law of a right leg from the `*`-law of its chart**: for `χ : H → W Wᵛ` with
`Ω (W Wᵛ ◁ χ†) = c (χ ▷ H)`, `Ω` the nested cup of `η₁`, `η₂` and the snake of `η₁` with `ε = η₂†`, the leg
`ℓ = (Wᵛ ◁ χ) ε` satisfies `ℓ† = ρ⁻¹ (Wᵛ ◁ c) α⁻¹ (ℓ ▷ H)`. -/
theorem legR_adjoint_of_cup {H W Wv : C} (χ : H ⟶ W ⊗ Wv) (η₁ : 𝟙_ C ⟶ W ⊗ Wv) (η₂ : 𝟙_ C ⟶ Wv ⊗ W)
    (c : 𝟙_ C ⟶ H ⊗ H)
    (hsn : (ρ_ Wv).inv ≫ (Wv ◁ η₁) ≫ (α_ Wv W Wv).inv ≫ (d.adjoint η₂ ▷ Wv) ≫ (λ_ Wv).hom = 𝟙 Wv)
    (hcup : Detectors.nestCup η₁ η₂ ≫ ((W ⊗ Wv) ◁ d.adjoint χ) = c ≫ (χ ▷ H)) :
    d.adjoint ((Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (d.adjoint η₂ ▷ Wv) ≫ (λ_ Wv).hom) =
      (ρ_ Wv).inv ≫ (Wv ◁ c) ≫ (α_ Wv H H).inv ≫
        (((Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (d.adjoint η₂ ▷ Wv) ≫ (λ_ Wv).hom) ▷ H) := by
  have hl : d.adjoint ((Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (d.adjoint η₂ ▷ Wv) ≫ (λ_ Wv).hom) =
      ((λ_ Wv).inv ≫ (η₂ ▷ Wv) ≫ (α_ Wv W Wv).hom) ≫ (Wv ◁ d.adjoint χ) := by
    have ha : d.adjoint (α_ Wv W Wv).inv = (α_ Wv W Wv).hom := by
      rw [← d.adjoint_associator, d.adjoint_adjoint]
    have hlu : d.adjoint (λ_ Wv).hom = (λ_ Wv).inv := d.adjoint_leftUnitor Wv
    simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_adjoint, ha, hlu,
      Category.assoc]
  have hr : (ρ_ Wv).inv ≫ (Wv ◁ c) ≫ (α_ Wv H H).inv ≫
        (((Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (d.adjoint η₂ ▷ Wv) ≫ (λ_ Wv).hom) ▷ H) =
      ((ρ_ Wv).inv ≫ (Wv ◁ Detectors.nestCup η₁ η₂) ≫ (α_ Wv (W ⊗ Wv) (W ⊗ Wv)).inv ≫
        (((α_ Wv W Wv).inv ≫ (d.adjoint η₂ ▷ Wv) ≫ (λ_ Wv).hom) ▷ (W ⊗ Wv))) ≫ (Wv ◁ d.adjoint χ) := by
    have e : (Wv ◁ c) ≫ (α_ Wv H H).inv ≫ ((Wv ◁ χ) ▷ H) =
        (Wv ◁ (Detectors.nestCup η₁ η₂ ≫ ((W ⊗ Wv) ◁ d.adjoint χ))) ≫ (α_ Wv (W ⊗ Wv) H).inv := by
      rw [hcup, MonoidalCategory.whiskerLeft_comp, Category.assoc, associator_inv_naturality_middle]
    simp only [comp_whiskerRight, Category.assoc]
    rw [reassoc_of% e, MonoidalCategory.whiskerLeft_comp, Category.assoc, associator_inv_naturality_right_assoc]
    simp only [← comp_whiskerRight_assoc, whisker_exchange_assoc]
    simp only [comp_whiskerRight, Category.assoc, whisker_exchange]
  rw [hl, hr, nestCup_snake η₁ η₂ (d.adjoint η₂) hsn]

/-- **The `*`-law of a turned action through a unitary passage**: for `ℓ = pass ≫ leg` with the `*`-law of the leg
`leg† = ρ⁻¹ (Wᵛ ◁ c) α⁻¹ (leg ▷ H)`, the passage of `H` through `Wᵛ H` unitary, natural for the leg and given by
the passage through `Wᵛ` and the self-passage `τ` of `H`, and the cup `c τ†` passing `Wᵛ`,
`ℓ† = λ⁻¹ ((c τ†) ▷ Wᵛ) α (H ◁ ℓ)`. -/
theorem turned_adjoint_of_leg {H Wv : C} (pass : H ⊗ Wv ⟶ Wv ⊗ H) (passVH : H ⊗ (Wv ⊗ H) ⟶ (Wv ⊗ H) ⊗ H)
    (τ : H ⊗ H ⟶ H ⊗ H) (leg : Wv ⊗ H ⟶ Wv) (c : 𝟙_ C ⟶ H ⊗ H)
    (htensor : passVH = (α_ H Wv H).inv ≫ (pass ▷ H) ≫ (α_ Wv H H).hom ≫ (Wv ◁ τ) ≫ (α_ Wv H H).inv)
    (hu : d.adjoint passVH ≫ passVH = 𝟙 _) (hu' : pass ≫ d.adjoint pass = 𝟙 _)
    (hnat : (H ◁ leg) ≫ pass = passVH ≫ (leg ▷ H))
    (hleg : d.adjoint leg = (ρ_ Wv).inv ≫ (Wv ◁ c) ≫ (α_ Wv H H).inv ≫ (leg ▷ H))
    (cp : (H ⊗ H) ⊗ Wv ⟶ Wv ⊗ (H ⊗ H))
    (hcp : cp = (α_ H H Wv).hom ≫ (H ◁ pass) ≫ (α_ H Wv H).inv ≫ (pass ▷ H) ≫ (α_ Wv H H).hom)
    (hc : (λ_ Wv).inv ≫ ((c ≫ d.adjoint τ) ▷ Wv) ≫ cp = (ρ_ Wv).inv ≫ (Wv ◁ (c ≫ d.adjoint τ))) :
    d.adjoint (pass ≫ leg) = (λ_ Wv).inv ≫ ((c ≫ d.adjoint τ) ▷ Wv) ≫ (α_ H H Wv).hom ≫ (H ◁ (pass ≫ leg)) := by
  have hA : (leg ▷ H) ≫ d.adjoint pass = d.adjoint passVH ≫ (H ◁ leg) := by
    have h1 : leg ▷ H = d.adjoint passVH ≫ (H ◁ leg) ≫ pass := by
      rw [hnat, ← Category.assoc, hu, Category.id_comp]
    rw [h1, Category.assoc, Category.assoc, hu', Category.comp_id]
  have hB : d.adjoint passVH = (α_ Wv H H).hom ≫ (Wv ◁ d.adjoint τ) ≫ (α_ Wv H H).inv ≫
      (d.adjoint pass ▷ H) ≫ (α_ H Wv H).hom := by
    have ha : d.adjoint (α_ Wv H H).inv = (α_ Wv H H).hom := by
      rw [← d.adjoint_associator, d.adjoint_adjoint]
    have ha' : d.adjoint (α_ H Wv H).inv = (α_ H Wv H).hom := by
      rw [← d.adjoint_associator, d.adjoint_adjoint]
    rw [htensor]
    simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator, ha, ha',
      Category.assoc]
  have hC : (ρ_ Wv).inv ≫ (Wv ◁ (c ≫ d.adjoint τ)) ≫ (α_ Wv H H).inv ≫ (d.adjoint pass ▷ H) ≫
      (α_ H Wv H).hom = (λ_ Wv).inv ≫ ((c ≫ d.adjoint τ) ▷ Wv) ≫ (α_ H H Wv).hom ≫ (H ◁ pass) := by
    rw [hcp] at hc
    have h := congrArg (fun t => t ≫ (α_ Wv H H).inv ≫ (d.adjoint pass ▷ H) ≫ (α_ H Wv H).hom) hc
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, hu', id_whiskerRight,
      Category.id_comp, Iso.inv_hom_id, Category.comp_id] at h
    exact h.symm
  rw [d.adjoint_comp, hleg, Category.assoc, Category.assoc, Category.assoc, hA, hB]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc]
  simp only [← Category.assoc] at hC ⊢
  rw [hC]
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]

/-- **The `*`-law of a turned action cut by a self-adjoint projection**: from `t† = λ⁻¹ (c ▷ V) α (H ◁ t)`,
`e† = e` and `c (e ▷ H) (H ◁ e) = c (e ▷ H)`, the cut action `(e ▷ V) t` has `*`-law with the cup `c (e ▷ H)`. -/
theorem cut_adjoint_of_turned {H V : C} (e : H ⟶ H) (t : H ⊗ V ⟶ V) (c : 𝟙_ C ⟶ H ⊗ H) (he : d.adjoint e = e)
    (ht : d.adjoint t = (λ_ V).inv ≫ (c ▷ V) ≫ (α_ H H V).hom ≫ (H ◁ t))
    (hce : c ≫ (e ▷ H) ≫ (H ◁ e) = c ≫ (e ▷ H)) :
    d.adjoint ((e ▷ V) ≫ t) = (λ_ V).inv ≫ ((c ≫ (e ▷ H)) ▷ V) ≫ (α_ H H V).hom ≫ (H ◁ ((e ▷ V) ≫ t)) := by
  rw [d.adjoint_comp, d.adjoint_whiskerRight, he, ht]
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]
  rw [whisker_exchange, ← associator_naturality_left_assoc, ← associator_naturality_middle_assoc]
  have hce' : (c ▷ V) ≫ ((e ▷ H) ▷ V) ≫ ((H ◁ e) ▷ V) = (c ▷ V) ≫ ((e ▷ H) ▷ V) := by
    have h := congrArg (· ▷ V) hce
    simpa only [comp_whiskerRight, Category.assoc] using h
  rw [reassoc_of% hce']

/-- **The cup of the crossed product cut by a central projection on one leg is cut on both** (Lemma 15.17): for the
self-passage `τ` (an involution, natural for `e`), the product `m` with `(H ◁ e) m e = (e ▷ H) (H ◁ e) m`
(the projection is a bimodule map over the centre) and the unit fixed by `e`,
`c (e ▷ H) (H ◁ e) = c (e ▷ H)` for `c = u m† τ†`. -/
theorem crossCup_centre {H : C} (e : H ⟶ H) (τ : H ⊗ H ⟶ H ⊗ H) (m mul : H ⊗ H ⟶ H) (u : 𝟙_ C ⟶ H) (k k' : ℂ)
    (he : d.adjoint e = e) (hτ : d.adjoint τ = τ) (hττ : τ ≫ τ = 𝟙 _) (hN : (H ◁ e) ≫ τ = τ ≫ (e ▷ H))
    (hk : mul = k • m) (hkk : k' * k = 1)
    (hBm : (H ◁ e) ≫ mul ≫ e = (e ▷ H) ≫ (H ◁ e) ≫ mul) (hu : u ≫ e = u) :
    ((u ≫ d.adjoint m) ≫ d.adjoint τ) ≫ (e ▷ H) ≫ (H ◁ e) = ((u ≫ d.adjoint m) ≫ d.adjoint τ) ≫ (e ▷ H) := by
  have hB : (H ◁ e) ≫ m ≫ e = (e ▷ H) ≫ (H ◁ e) ≫ m := by
    rw [hk] at hBm
    simp only [Linear.smul_comp, Linear.comp_smul] at hBm
    have h3 := congrArg (fun t => k' • t) hBm
    simp only [smul_smul, hkk, one_smul] at h3
    exact h3
  have hN' : (e ▷ H) ≫ τ = τ ≫ (H ◁ e) := by
    have h0 : τ ≫ ((H ◁ e) ≫ τ) ≫ τ = τ ≫ (τ ≫ (e ▷ H)) ≫ τ := by rw [hN]
    simp only [Category.assoc, reassoc_of% hττ, hττ, Category.comp_id] at h0
    exact h0.symm
  have hu' : e ≫ d.adjoint u = d.adjoint u := by
    rw [← he, ← d.adjoint_comp, hu]
  have key : (H ◁ e) ≫ (e ▷ H) ≫ τ ≫ m ≫ d.adjoint u = (e ▷ H) ≫ τ ≫ m ≫ d.adjoint u := by
    have r1 : (e ▷ H) ≫ τ ≫ m ≫ d.adjoint u = τ ≫ (e ▷ H) ≫ (H ◁ e) ≫ m ≫ d.adjoint u :=
      calc (e ▷ H) ≫ τ ≫ m ≫ d.adjoint u = τ ≫ (H ◁ e) ≫ m ≫ d.adjoint u := by rw [reassoc_of% hN']
        _ = τ ≫ (H ◁ e) ≫ m ≫ e ≫ d.adjoint u := by rw [hu']
        _ = τ ≫ (e ▷ H) ≫ (H ◁ e) ≫ m ≫ d.adjoint u := by rw [reassoc_of% hB]
    have r2 : (H ◁ e) ≫ (e ▷ H) ≫ τ ≫ m ≫ d.adjoint u = τ ≫ (e ▷ H) ≫ (H ◁ e) ≫ m ≫ d.adjoint u :=
      calc (H ◁ e) ≫ (e ▷ H) ≫ τ ≫ m ≫ d.adjoint u = (H ◁ e) ≫ τ ≫ (H ◁ e) ≫ m ≫ d.adjoint u := by
            rw [reassoc_of% hN']
        _ = τ ≫ (e ▷ H) ≫ (H ◁ e) ≫ m ≫ d.adjoint u := by rw [reassoc_of% hN]
    rw [r2, r1]
  have h := congrArg d.adjoint key
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, he, hτ, d.adjoint_adjoint,
    Category.assoc] at h
  simpa only [Category.assoc, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, he, hτ] using h

omit [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- A right leg absorbs a projection on its output when the chart is fixed by it on `Wᵛ`. -/
theorem leg_comp_of_fix {H W Wv : C} (χ : H ⟶ W ⊗ Wv) (ε : Wv ⊗ W ⟶ 𝟙_ C) (q : Wv ⟶ Wv)
    (hχ : χ ≫ (W ◁ q) = χ) :
    (Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (ε ▷ Wv) ≫ (λ_ Wv).hom ≫ q =
      (Wv ◁ χ) ≫ (α_ Wv W Wv).inv ≫ (ε ▷ Wv) ≫ (λ_ Wv).hom := by
  rw [← leftUnitor_naturality, ← whisker_exchange_assoc, ← associator_inv_naturality_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, hχ]

/-- The adjoint of a tensor product of maps. -/
theorem dagger_tensorHom_cut {X X' Z Z' : C} (f : X ⟶ X') (g : Z ⟶ Z') :
    d.adjoint (f ⊗ₘ g) = d.adjoint f ⊗ₘ d.adjoint g := by
  rw [MonoidalCategory.tensorHom_def, d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_whiskerLeft,
    MonoidalCategory.tensorHom_def']

/-- **The crossed cup cut on both legs by a projection on which the crossing does not change the product is the cup
of the cut product**: `(u m† τ†)(e ⊗ e) = u ((e ⊗ e) m e)†` for `(e ⊗ e) τ m = (e ⊗ e) m`, `e† = e`, `u e = u`. -/
theorem cutCup_eq {H : C} (e : H ⟶ H) (τ : H ⊗ H ⟶ H ⊗ H) (m : H ⊗ H ⟶ H) (u : 𝟙_ C ⟶ H)
    (he : d.adjoint e = e) (hsp : (e ⊗ₘ e) ≫ τ ≫ m = (e ⊗ₘ e) ≫ m) (hu : u ≫ e = u)
    (hc : ((u ≫ d.adjoint m) ≫ d.adjoint τ) ≫ (e ▷ H) ≫ (H ◁ e) = ((u ≫ d.adjoint m) ≫ d.adjoint τ) ≫ (e ▷ H)) :
    ((u ≫ d.adjoint m) ≫ d.adjoint τ) ≫ (e ▷ H) = u ≫ d.adjoint ((e ⊗ₘ e) ≫ m ≫ e) := by
  have ha := congrArg d.adjoint hsp
  simp only [d.adjoint_comp, dagger_tensorHom_cut d, he, Category.assoc] at ha
  rw [← hc, ← MonoidalCategory.tensorHom_def]
  simp only [d.adjoint_comp, dagger_tensorHom_cut d, he, Category.assoc]
  rw [ha, reassoc_of% hu]

/-- The adjoint of a turned map with a cup on its input. -/
theorem adjoint_turned_form {H V : C} (c : 𝟙_ C ⟶ H ⊗ H) (t : H ⊗ V ⟶ V) :
    d.adjoint ((λ_ V).inv ≫ (c ▷ V) ≫ (α_ H H V).hom ≫ (H ◁ t)) =
      (H ◁ d.adjoint t) ≫ (α_ H H V).inv ≫ (d.adjoint c ▷ V) ≫ (λ_ V).hom := by
  have hl : d.adjoint (λ_ V).inv = (λ_ V).hom := by rw [← d.adjoint_leftUnitor, d.adjoint_adjoint]
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator, hl,
    Category.assoc]

end SymPlGH.Evaluation.Odd.Chains
