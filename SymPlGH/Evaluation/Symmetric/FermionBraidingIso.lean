module

public import SymPlGH.Evaluation.Symmetric.FermionHalfBraiding

/-!
# Fermion half-braidings along isomorphisms

See Lemma 17.16. The condition that the square `ε` of a fermion with a
half-braiding `β` is a morphism of the centre is the statement that `ε` is a morphism of the Drinfeld centre from the
tensor square of `(f, β)` to the unit (`centreCondition_iff_comm`, `centreCondition_of_hom`); it is linear in `ε`
(`centreCondition_smul`).

A half-braiding of `X` carries over an isomorphism `ψ : X ≅ Y` (`halfBraidingOfIso`), and `ψ` is then a morphism of
the centre (`centerIsoOfIso`). If `ψ† = r ψ⁻¹` for a nonzero real `r` (as for an isomorphism between objects with
scalar endomorphisms), the transported half-braiding of a fermion is again unitary with value `-1` at the fermion, and
every square of `Y` that is a scalar multiple of the transported square is a centre morphism
(`FermionBraiding.ofIso`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.ComplexDagger SymPlGH.CompactOpening

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]

/-- **The square of a half-braided object is a centre morphism** (Lemma 17.16): the half-braiding of `f ⊗ f`, made
of two copies of that of `f`, followed by the square, is the square followed by the trivial passage of the unit. -/
def CentreCondition {f : Q} (b : HalfBraiding f) (e : f ⊗ f ⟶ 𝟙_ Q) : Prop :=
  ∀ X, (f ◁ (b.β X).hom) ≫ (α_ f X f).inv ≫ ((b.β X).hom ▷ f) ≫ (α_ X f f).hom ≫ (X ◁ e) ≫ (ρ_ X).hom =
    (α_ f f X).inv ≫ (e ▷ X) ≫ (λ_ X).hom

/-- The centre condition as a commutation. -/
theorem centreCondition_iff_comm {f : Q} (b : HalfBraiding f) (e : f ⊗ f ⟶ 𝟙_ Q) :
    CentreCondition b e ↔ ∀ X, (e ▷ X) ≫ ((𝟙_ (Center Q)).2.β X).hom =
      ((Center.tensorObj ⟨f, b⟩ ⟨f, b⟩).2.β X).hom ≫ (X ◁ e) := by
  constructor
  · intro h X
    have hX := h X
    change (e ▷ X) ≫ (λ_ X).hom ≫ (ρ_ X).inv = ((α_ f f X).hom ≫ (f ◁ (b.β X).hom) ≫ (α_ f X f).inv ≫
      ((b.β X).hom ▷ f) ≫ (α_ X f f).hom) ≫ (X ◁ e)
    rw [← cancel_mono (ρ_ X).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hX, Iso.hom_inv_id_assoc]
  · intro h X
    have hX := h X
    change (e ▷ X) ≫ (λ_ X).hom ≫ (ρ_ X).inv = ((α_ f f X).hom ≫ (f ◁ (b.β X).hom) ≫ (α_ f X f).inv ≫
      ((b.β X).hom ▷ f) ≫ (α_ X f f).hom) ≫ (X ◁ e) at hX
    have h2 := congrArg (fun k => (α_ f f X).inv ≫ k ≫ (ρ_ X).hom) hX
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc] at h2
    exact h2.symm

/-- A morphism of the centre from the tensor square to the unit satisfies the centre condition. -/
theorem centreCondition_of_hom {f : Q} (b : HalfBraiding f)
    (g : Center.tensorObj ⟨f, b⟩ ⟨f, b⟩ ⟶ 𝟙_ (Center Q)) : CentreCondition b g.f :=
  (centreCondition_iff_comm b g.f).mpr fun X => g.comm X

/-- The centre condition, as a morphism of the centre. -/
def centreHom {f : Q} (b : HalfBraiding f) {e : f ⊗ f ⟶ 𝟙_ Q} (h : CentreCondition b e) :
    Center.tensorObj ⟨f, b⟩ ⟨f, b⟩ ⟶ 𝟙_ (Center Q) where
  f := e
  comm X := (centreCondition_iff_comm b e).mp h X

/-- The centre condition is invariant under scaling. -/
theorem centreCondition_smul {f : Q} (b : HalfBraiding f) {e : f ⊗ f ⟶ 𝟙_ Q} (h : CentreCondition b e) (c : ℂ) :
    CentreCondition b (c • e) := by
  intro X
  rw [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight]
  simp only [Linear.smul_comp, Linear.comp_smul, h X]

section Iso

variable {X Y : Q}

/-- An object with a half-braiding, as an object of the centre. -/
abbrev centerOf {X : Q} (b : HalfBraiding X) : Center Q := ⟨X, b⟩

/-- **A half-braiding carried over an isomorphism.** -/
def halfBraidingOfIso (b : HalfBraiding X) (ψ : X ≅ Y) : HalfBraiding Y where
  β U := whiskerRightIso ψ.symm U ≪≫ b.β U ≪≫ whiskerLeftIso U ψ
  monoidal U U' := by
    change (ψ.inv ▷ (U ⊗ U')) ≫ (b.β (U ⊗ U')).hom ≫ ((U ⊗ U') ◁ ψ.hom) =
      (α_ Y U U').inv ≫ (((ψ.inv ▷ U) ≫ (b.β U).hom ≫ (U ◁ ψ.hom)) ▷ U') ≫ (α_ U Y U').hom ≫
        (U ◁ ((ψ.inv ▷ U') ≫ (b.β U').hom ≫ (U' ◁ ψ.hom))) ≫ (α_ U U' Y).inv
    have mid : ((U ◁ ψ.hom) ▷ U') ≫ (α_ U Y U').hom ≫ (U ◁ (ψ.inv ▷ U')) = (α_ U X U').hom := by
      rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp, ← comp_whiskerRight,
        Iso.hom_inv_id, id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.comp_id]
    rw [b.monoidal]
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% mid]
    monoidal
  naturality {U U'} g := by
    change (Y ◁ g) ≫ (ψ.inv ▷ U') ≫ (b.β U').hom ≫ (U' ◁ ψ.hom) =
      ((ψ.inv ▷ U) ≫ (b.β U).hom ≫ (U ◁ ψ.hom)) ≫ (g ▷ Y)
    rw [whisker_exchange_assoc, b.naturality_assoc, Category.assoc, Category.assoc, ← whisker_exchange]

/-- The half-braiding transported along an isomorphism. -/
theorem halfBraidingOfIso_β (b : HalfBraiding X) (ψ : X ≅ Y) (U : Q) :
    ((halfBraidingOfIso b ψ).β U).hom = (ψ.inv ▷ U) ≫ (b.β U).hom ≫ (U ◁ ψ.hom) := rfl

/-- The inverse of the transported half-braiding at an object is the conjugate of the original
    inverse by the isomorphism. -/
theorem halfBraidingOfIso_β_inv (b : HalfBraiding X) (ψ : X ≅ Y) (U : Q) :
    ((halfBraidingOfIso b ψ).β U).inv = (U ◁ ψ.inv) ≫ (b.β U).inv ≫ (ψ.hom ▷ U) := by
  simp [halfBraidingOfIso]

/-- The inverse isomorphism is a morphism of the centre for the carried half-braiding. -/
def centerInvOfIso (b : HalfBraiding X) (ψ : X ≅ Y) : centerOf (halfBraidingOfIso b ψ) ⟶ centerOf b where
  f := ψ.inv
  comm U := by
    change (ψ.inv ▷ U) ≫ (b.β U).hom = ((ψ.inv ▷ U) ≫ (b.β U).hom ≫ (U ◁ ψ.hom)) ≫ (U ◁ ψ.inv)
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]

/-- A unitary half-braiding transported along an isomorphism is unitary. -/
theorem halfBraidingOfIso_unitary (d : MonoidalDagger Q) (b : HalfBraiding X)
    (hb : ∀ U, d.adjoint (b.β U).hom = (b.β U).inv) (ψ : X ≅ Y) {r : ℂ} (hr : r ≠ 0)
    (hrr : (starRingEnd ℂ) r = r) (hψ : d.adjoint ψ.hom = r • ψ.inv) (U : Q) :
    d.adjoint ((halfBraidingOfIso b ψ).β U).hom = ((halfBraidingOfIso b ψ).β U).inv := by
  have hinv : d.adjoint ψ.inv = r⁻¹ • ψ.hom := by
    have e : ψ.inv = r⁻¹ • d.adjoint ψ.hom := by rw [hψ, smul_smul, inv_mul_cancel₀ hr, one_smul]
    conv_lhs => rw [e]
    rw [LinearMap.map_smulₛₗ, d.adjoint_adjoint, map_inv₀, hrr]
  rw [halfBraidingOfIso_β, d.adjoint_comp, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, hψ,
    hinv, hb]
  rw [Category.assoc, halfBraidingOfIso_β_inv]
  rw [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight]
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, inv_mul_cancel₀ hr, one_smul]

end Iso

namespace FermionBraiding

variable {d : MonoidalDagger Q} {f : Q} {ε : f ⊗ f ≅ 𝟙_ Q}

/-- **A fermion half-braiding from a unitary half-braiding with the centre condition.** -/
def mk' (b : HalfBraiding f) (unitary : ∀ X, d.adjoint (b.β X).hom = (b.β X).inv) (self : (b.β f).hom = -𝟙 (f ⊗ f))
    (centre : CentreCondition b ε.hom) : FermionBraiding d f ε where
  toHalfBraiding := b
  unitary := unitary
  self := self
  centre := centre

/-- A half-braiding with self-braiding minus the identity keeps this property after transport along
    an isomorphism. -/
theorem halfBraidingOfIso_self (b : HalfBraiding f) (self : (b.β f).hom = -𝟙 (f ⊗ f)) {f' : Q} (ψ : f ≅ f') :
    ((halfBraidingOfIso b ψ).β f').hom = -𝟙 (f' ⊗ f') := by
  have nat := b.naturality ψ.inv
  have e : (b.β f').hom = (f ◁ ψ.inv) ≫ (b.β f).hom ≫ (ψ.hom ▷ f) := by
    rw [reassoc_of% nat, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, Category.comp_id]
  have key : (ψ.inv ▷ f') ≫ (f ◁ ψ.inv) ≫ (ψ.hom ▷ f) ≫ (f' ◁ ψ.hom) = 𝟙 _ := by
    rw [← whisker_exchange_assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp,
      ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id]
  rw [halfBraidingOfIso_β, e, self]
  simp only [Preadditive.neg_comp, Preadditive.comp_neg, Category.id_comp, Category.assoc]
  rw [key]

/-- The centre condition is preserved by transport of the half-braiding along an isomorphism. -/
theorem halfBraidingOfIso_centre (b : HalfBraiding f) {e : f ⊗ f ⟶ 𝟙_ Q} (h : CentreCondition b e) {f' : Q}
    (ψ : f ≅ f') : CentreCondition (halfBraidingOfIso b ψ) ((ψ.inv ⊗ₘ ψ.inv) ≫ e) := by
  exact centreCondition_of_hom (halfBraidingOfIso b ψ)
    ((centerInvOfIso b ψ ⊗ₘ centerInvOfIso b ψ) ≫ centreHom b h)

/-- **A fermion half-braiding carried over an isomorphism** (Lemma 17.16): for `ψ : f ≅ f'` with `ψ† = r ψ⁻¹`,
`r` real and nonzero, and a square `ε'` of `f'` that is a scalar multiple of the carried square
`(ψ⁻¹ ⊗ ψ⁻¹) ≫ ε`. -/
def ofIso (B : FermionBraiding d f ε) {f' : Q} (ψ : f ≅ f') {r : ℂ} (hr : r ≠ 0) (hrr : (starRingEnd ℂ) r = r)
    (hψ : d.adjoint ψ.hom = r • ψ.inv) (ε' : f' ⊗ f' ≅ 𝟙_ Q) (c : ℂ) (hε : ε'.hom = c • ((ψ.inv ⊗ₘ ψ.inv) ≫ ε.hom)) :
    FermionBraiding d f' ε' :=
  mk' (halfBraidingOfIso B.toHalfBraiding ψ) (halfBraidingOfIso_unitary d B.toHalfBraiding B.unitary ψ hr hrr hψ)
    (halfBraidingOfIso_self B.toHalfBraiding B.self ψ)
    (hε ▸ centreCondition_smul _ (halfBraidingOfIso_centre B.toHalfBraiding B.centre ψ) c)

end FermionBraiding

end SymPlGH.Evaluation.Symmetric
