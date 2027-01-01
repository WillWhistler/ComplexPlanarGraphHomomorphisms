module

public import SymPlGH.Evaluation.Symmetric.FermionBraidingIso
public import SymPlGH.Evaluation.Symmetric.LabelIsometry
public import SymPlGH.Evaluation.Symmetric.CentralPointsTensor

/-!
# The norm of a square of a fermion is transparent

See Lemma 17.16. In a monoidal dagger category, for a unitary half-braiding `b`
of `f` and a square `e : f ⊗ f ⟶ 𝟙` satisfying the centre condition, the endomorphism `e† ≫ e` of the unit acts in the
same way on both sides of every object (`centreCondition_adjoint_transparent`): the centre condition writes `e ▷ X`
through `X ◁ e` and a unitary made of the half-braiding, and its adjoint writes `e† ▷ X` through `X ◁ e†` and the
inverse unitary. When the transparent endomorphisms of the unit are scalars and the objects resolve through labels,
a scalar multiple of an invertible square with the centre condition is unitary, so a unitary half-braiding with
self-passage `-1` is a fermion half-braiding for it (`exists_unitary_centre_square`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] (d : MonoidalDagger Q)

private theorem adjoint_associator_inv (X Y Z : Q) : d.adjoint (α_ X Y Z).inv = (α_ X Y Z).hom := by
  rw [← d.adjoint_associator, d.adjoint_adjoint]

private theorem adjoint_leftUnitor_inv (X : Q) : d.adjoint (λ_ X).inv = (λ_ X).hom :=
  SymPlGH.Evaluation.Symmetric.OpenedPoints.adjoint_leftUnitor_inv' ..

private theorem adjoint_rightUnitor_inv (X : Q) : d.adjoint (ρ_ X).inv = (ρ_ X).hom := by
  rw [← d.adjoint_rightUnitor, d.adjoint_adjoint]

/-- **A transparent endomorphism of the unit from a square with the centre condition** (Lemma 17.16): for a
unitary half-braiding `b` of `f` and a square `e` satisfying the centre condition, `e† ≫ e` acts in the same way on
both sides of every object. -/
theorem centreCondition_adjoint_transparent {f : Q} (b : HalfBraiding f)
    (hb : ∀ U, d.adjoint (b.β U).hom = (b.β U).inv) {e : f ⊗ f ⟶ 𝟙_ Q} (h : CentreCondition b e) (X : Q) :
    (λ_ X).inv ≫ ((d.adjoint e ≫ e) ▷ X) ≫ (λ_ X).hom = (ρ_ X).inv ≫ (X ◁ (d.adjoint e ≫ e)) ≫ (ρ_ X).hom := by
  let Φ : f ⊗ (f ⊗ X) ⟶ X ⊗ (f ⊗ f) := (f ◁ (b.β X).hom) ≫ (α_ f X f).inv ≫ ((b.β X).hom ▷ f) ≫ (α_ X f f).hom
  let Ψ : X ⊗ (f ⊗ f) ⟶ f ⊗ (f ⊗ X) := (α_ X f f).inv ≫ ((b.β X).inv ▷ f) ≫ (α_ f X f).hom ≫ (f ◁ (b.β X).inv)
  have hΨ : d.adjoint Φ = Ψ := by
    simp only [Φ, Ψ, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
      adjoint_associator_inv, hb, Category.assoc]
  have hΨΦ : Ψ ≫ Φ = 𝟙 _ := by simp [Φ, Ψ]
  have h1 : (e ▷ X) ≫ (λ_ X).hom = (α_ f f X).hom ≫ Φ ≫ (X ◁ e) ≫ (ρ_ X).hom := by
    have := h X
    simp only [Φ, Category.assoc]
    rw [this, Iso.hom_inv_id_assoc]
  have h2 : (λ_ X).inv ≫ (d.adjoint e ▷ X) = (ρ_ X).inv ≫ (X ◁ d.adjoint e) ≫ Ψ ≫ (α_ f f X).inv := by
    have := congrArg d.adjoint h1
    rw [d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_leftUnitor, d.adjoint_comp, d.adjoint_comp,
      d.adjoint_comp, d.adjoint_associator, hΨ, d.adjoint_whiskerLeft, d.adjoint_rightUnitor] at this
    simp only [Category.assoc] at this
    exact this
  calc (λ_ X).inv ≫ ((d.adjoint e ≫ e) ▷ X) ≫ (λ_ X).hom
      = ((λ_ X).inv ≫ (d.adjoint e ▷ X)) ≫ (e ▷ X) ≫ (λ_ X).hom := by
        rw [comp_whiskerRight]; simp only [Category.assoc]
    _ = (ρ_ X).inv ≫ (X ◁ d.adjoint e) ≫ (Ψ ≫ Φ) ≫ (X ◁ e) ≫ (ρ_ X).hom := by
        rw [h1, h2]; simp only [Category.assoc, Iso.inv_hom_id_assoc]
    _ = (ρ_ X).inv ≫ (X ◁ (d.adjoint e ≫ e)) ≫ (ρ_ X).hom := by
        rw [hΨΦ, Category.id_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- **A unitary centre square** (Lemma 17.16): when the transparent endomorphisms of the
unit are scalars and the objects resolve through labels, a nonzero multiple of an invertible square `E` satisfying the
centre condition for a unitary half-braiding `b` with self-passage `-1` is unitary, and `b` is a fermion half-braiding
for it. -/
theorem exists_unitary_centre_square {Lab : Type} (P : PointedLabels d Lab) (h1 : 𝟙 (𝟙_ Q) ≠ 0)
    (hTZ : ∀ v : 𝟙_ Q ⟶ 𝟙_ Q, (∀ X : Q, (λ_ X).inv ≫ (v ▷ X) ≫ (λ_ X).hom = (ρ_ X).inv ≫ (X ◁ v) ≫ (ρ_ X).hom) →
      ∃ c : ℂ, v = c • 𝟙 (𝟙_ Q))
    {f : Q} (b : HalfBraiding f) (hb : ∀ U, d.adjoint (b.β U).hom = (b.β U).inv) (self : (b.β f).hom = -𝟙 (f ⊗ f))
    (E : f ⊗ f ≅ 𝟙_ Q) (hE : CentreCondition b E.hom) :
    ∃ ε : f ⊗ f ≅ 𝟙_ Q, d.adjoint ε.hom = ε.inv ∧ ∃ B : FermionBraiding d f ε, B.toHalfBraiding = b := by
  obtain ⟨c, hcv⟩ := hTZ _ (centreCondition_adjoint_transparent d b hb hE)
  have hxy : d.adjoint E.hom ≫ d.adjoint E.inv = 𝟙 _ := by
    rw [← d.adjoint_comp, E.inv_hom_id, d.adjoint_id]
  have hc0 : c ≠ 0 := by
    rintro rfl
    apply h1
    rw [zero_smul] at hcv
    calc 𝟙 (𝟙_ Q) = d.adjoint E.hom ≫ (E.hom ≫ E.inv) ≫ d.adjoint E.inv := by
          rw [E.hom_inv_id, Category.id_comp, hxy]
      _ = 0 := by rw [← Category.assoc, ← Category.assoc, hcv, Limits.zero_comp, Limits.zero_comp]
  obtain ⟨s, hs0, hs⟩ := P.exists_smul_coisometry h1 E.hom hcv hc0
  have hsi : (s • E.hom) ≫ (s⁻¹ • E.inv) = 𝟙 _ := by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, mul_inv_cancel₀ hs0, one_smul, E.hom_inv_id]
  have hadj : d.adjoint (s • E.hom) = s⁻¹ • E.inv := by
    calc d.adjoint (s • E.hom) = d.adjoint (s • E.hom) ≫ (s • E.hom) ≫ (s⁻¹ • E.inv) := by
          rw [hsi, Category.comp_id]
      _ = s⁻¹ • E.inv := by rw [← Category.assoc, hs, Category.id_comp]
  have hiso : (s • E.hom) ≫ d.adjoint (s • E.hom) = 𝟙 _ := by
    rw [hadj, hsi]
  exact ⟨⟨s • E.hom, d.adjoint (s • E.hom), hiso, hs⟩, rfl,
    FermionBraiding.mk' b hb self (centreCondition_smul b hE s), rfl⟩

end SymPlGH.Evaluation.Symmetric
