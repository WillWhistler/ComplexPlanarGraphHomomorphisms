module

public import SymPlGH.Evaluation.Symmetric.LabelStates

/-!
# Labels with a dual on both sides: the fibre at a label is made of states beside the label

Lemma 17.19 (over each right unit a line has one one-dimensional arrow fibre;
the neutral fibre at a label is read by the neutral algebra), Lemma 17.16 (the labels
are the arrows of a finite groupoid; tensoring with an arrow and its inverse gives the identity cuts of its points).

A state `s : 𝟙 ⟶ X` placed beside an object `U` gives `U ⟶ X ⊗ U` (`stateBeside`). A label `c` of a pointed category
has a dual on both sides (`PointedLabels.HasDual`) when there are an object `c̄` and maps `η : 𝟙 ⟶ c ⊗ c̄`,
`ε : c ⊗ c̄ ⟶ 𝟙` with `(η ≫ ε) ▷ c = 𝟙`, and `η' : 𝟙 ⟶ c̄ ⊗ c`, `ε' : c̄ ⊗ c ⟶ 𝟙` with `ε' ≫ η' = 𝟙`. Then the two
transfers `K₁ = λ⁻¹ (η ▷ c) α (c ◁ ε') ρ` and `K₂ = ρ⁻¹ (c ◁ η') α⁻¹ (ε ▷ c) λ` of the label compose to the identity
(`PointedLabels.dualTransfer_comp`); both are scalars, so their scalars multiply to one. Every `u : c ⟶ X ⊗ c` is the
state `η (u ▷ c̄) α (X ◁ ε) ρ` beside `c`: beside `c` that state is `K₁ u (X ◁ K₂) = u`
(`PointedLabels.eq_stateBeside_of_dual`). The state is fixed by an endomorphism of `X` fixing `u`
(`PointedLabels.dualState_comp`), so the fixed fibre of an endomorphism at such a label consists of its fixed states
beside the label (`PointedLabels.fixedFibre_eq_stateBeside`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory

universe u v

variable {Q : Type u} [Category.{v} Q] [MonoidalCategory Q]

/-- **A state beside an object**: the state tensored on the left of the object. -/
def stateBeside {X : Q} (s : 𝟙_ Q ⟶ X) (U : Q) : U ⟶ X ⊗ U := (λ_ U).inv ≫ (s ▷ U)

/-- A state beside an object followed by a map is the composed state beside it. -/
theorem stateBeside_comp {X Y : Q} (s : 𝟙_ Q ⟶ X) (g : X ⟶ Y) (U : Q) :
    stateBeside s U ≫ (g ▷ U) = stateBeside (s ≫ g) U := by
  unfold stateBeside
  rw [Category.assoc, ← comp_whiskerRight]

/-- The state beside an object is homogeneous. -/
theorem stateBeside_smul [Preadditive Q] [Linear ℂ Q] [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {X : Q} (c : ℂ)
    (s : 𝟙_ Q ⟶ X) (U : Q) : stateBeside (c • s) U = c • stateBeside s U := by
  unfold stateBeside
  rw [MonoidalLinear.smul_whiskerRight, Linear.comp_smul]

omit [MonoidalCategory Q] in
/-- An endomorphism of the unit acting as the identity on an object through the left unitor whiskers to the
identity. -/
theorem whiskerRight_eq_id_of_leftUnit [MonoidalCategory Q] {X : Q} {s : 𝟙_ Q ⟶ 𝟙_ Q}
    (h : (λ_ X).inv ≫ (s ▷ X) ≫ (λ_ X).hom = 𝟙 X) : s ▷ X = 𝟙 _ := by
  calc s ▷ X = (λ_ X).hom ≫ ((λ_ X).inv ≫ (s ▷ X) ≫ (λ_ X).hom) ≫ (λ_ X).inv := by
        simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
    _ = 𝟙 _ := by rw [h, Category.id_comp, Iso.hom_inv_id]

namespace PointedLabels

variable [Preadditive Q] [Linear ℂ Q] [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  {Lab : Type} (Pl : PointedLabels d Lab)

omit [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] in
/-- **A label with a dual on both sides**: an object `c̄` with maps `η : 𝟙 ⟶ c ⊗ c̄`, `ε : c ⊗ c̄ ⟶ 𝟙` such that
`(η ≫ ε) ▷ c = 𝟙`, and `η' : 𝟙 ⟶ c̄ ⊗ c`, `ε' : c̄ ⊗ c ⟶ 𝟙` such that `ε' ≫ η' = 𝟙`. -/
def HasDual (c : Lab) : Prop :=
  ∃ (c' : Q) (η : 𝟙_ Q ⟶ Pl.obj c ⊗ c') (ε : Pl.obj c ⊗ c' ⟶ 𝟙_ Q) (η' : 𝟙_ Q ⟶ c' ⊗ Pl.obj c)
    (ε' : c' ⊗ Pl.obj c ⟶ 𝟙_ Q), (η ≫ ε) ▷ Pl.obj c = 𝟙 _ ∧ ε' ≫ η' = 𝟙 _

omit [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] in
/-- **The two transfers through a dual of a label compose to the identity.** -/
theorem dualTransfer_comp {c : Lab} {c' : Q} {η : 𝟙_ Q ⟶ Pl.obj c ⊗ c'} {ε : Pl.obj c ⊗ c' ⟶ 𝟙_ Q}
    {η' : 𝟙_ Q ⟶ c' ⊗ Pl.obj c} {ε' : c' ⊗ Pl.obj c ⟶ 𝟙_ Q} (hA : (η ≫ ε) ▷ Pl.obj c = 𝟙 _)
    (hB : ε' ≫ η' = 𝟙 _) :
    ((λ_ _).inv ≫ (η ▷ Pl.obj c) ≫ (α_ _ _ _).hom ≫ (Pl.obj c ◁ ε') ≫ (ρ_ _).hom) ≫
      ((ρ_ _).inv ≫ (Pl.obj c ◁ η') ≫ (α_ _ _ _).inv ≫ (ε ▷ Pl.obj c) ≫ (λ_ _).hom) = 𝟙 _ := by
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, hB, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, hA, Category.id_comp, Iso.inv_hom_id]

/-- **A morphism from a label with a dual into an object beside the label is a state beside the label**: the state
`η (u ▷ c̄) α (X ◁ ε) ρ`. -/
theorem eq_stateBeside_of_dual {c : Lab} {c' : Q} {η : 𝟙_ Q ⟶ Pl.obj c ⊗ c'} {ε : Pl.obj c ⊗ c' ⟶ 𝟙_ Q}
    {η' : 𝟙_ Q ⟶ c' ⊗ Pl.obj c} {ε' : c' ⊗ Pl.obj c ⟶ 𝟙_ Q} (hA : (η ≫ ε) ▷ Pl.obj c = 𝟙 _)
    (hB : ε' ≫ η' = 𝟙 _) {X : Q} (u : Pl.obj c ⟶ X ⊗ Pl.obj c) :
    u = stateBeside (η ≫ (u ▷ c') ≫ (α_ _ _ _).hom ≫ (X ◁ ε) ≫ (ρ_ X).hom) (Pl.obj c) := by
  set K₁ := (λ_ _).inv ≫ (η ▷ Pl.obj c) ≫ (α_ _ _ _).hom ≫ (Pl.obj c ◁ ε') ≫ (ρ_ _).hom with hK₁
  set K₂ := (ρ_ _).inv ≫ (Pl.obj c ◁ η') ≫ (α_ _ _ _).inv ≫ (ε ▷ Pl.obj c) ≫ (λ_ _).hom with hK₂
  have hK : K₁ ≫ K₂ = 𝟙 _ := Pl.dualTransfer_comp hA hB
  have key : stateBeside (η ≫ (u ▷ c') ≫ (α_ _ _ _).hom ≫ (X ◁ ε) ≫ (ρ_ X).hom) (Pl.obj c) =
      K₁ ≫ u ≫ (X ◁ K₂) := by
    have e1 : stateBeside (η ≫ (u ▷ c') ≫ (α_ _ _ _).hom ≫ (X ◁ ε) ≫ (ρ_ X).hom) (Pl.obj c) =
        (λ_ _).inv ≫ ((η ≫ (u ▷ c')) ▷ Pl.obj c) ≫ (α_ _ _ _).hom ≫ ((X ⊗ Pl.obj c) ◁ (ε' ≫ η')) ≫
          (α_ _ _ _).hom ≫ (X ◁ (α_ _ _ _).inv) ≫ (X ◁ (ε ▷ Pl.obj c)) ≫ (X ◁ (λ_ _).hom) := by
      rw [hB, MonoidalCategory.whiskerLeft_id, Category.id_comp]
      unfold stateBeside
      simp only [comp_whiskerRight, Category.assoc]
      monoidal
    rw [e1, hK₁, hK₂]
    simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    rw [← rightUnitor_naturality_assoc, whisker_exchange_assoc, ← associator_naturality_left_assoc]
    monoidal
  obtain ⟨k₁, hk₁⟩ := Pl.scalar c K₁
  obtain ⟨k₂, hk₂⟩ := Pl.scalar c K₂
  have hk : k₁ * k₂ = 1 := by
    have h := hK
    rw [hk₁, hk₂, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul] at h
    exact Pl.smul_id_injective c (h.trans (one_smul ℂ _).symm)
  rw [key, hk₂, hk₁, MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id, Linear.smul_comp,
    Category.id_comp, Linear.comp_smul, Category.comp_id, smul_smul, hk, one_smul]

omit [Preadditive Q] [Linear ℂ Q] [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] in
/-- **The state through a dual of a label is fixed by an endomorphism fixing the morphism it comes from.** -/
theorem dualState_comp {U c' X : Q} (η : 𝟙_ Q ⟶ U ⊗ c') (ε : U ⊗ c' ⟶ 𝟙_ Q) {g : X ⟶ X}
    {u : U ⟶ X ⊗ U} (hu : u ≫ (g ▷ U) = u) :
    (η ≫ (u ▷ c') ≫ (α_ _ _ _).hom ≫ (X ◁ ε) ≫ (ρ_ X).hom) ≫ g =
      η ≫ (u ▷ c') ≫ (α_ _ _ _).hom ≫ (X ◁ ε) ≫ (ρ_ X).hom := by
  simp only [Category.assoc]
  rw [← rightUnitor_naturality, whisker_exchange_assoc, ← associator_naturality_left_assoc,
    ← comp_whiskerRight_assoc, hu]

/-- **The fixed fibre of an endomorphism at a label with a dual consists of its fixed states beside the label.** -/
theorem fixedFibre_eq_stateBeside {c : Lab} (hc : Pl.HasDual c) {X : Q} {g : X ⟶ X}
    (u : Pl.obj c ⟶ X ⊗ Pl.obj c) (hu : u ≫ (g ▷ Pl.obj c) = u) :
    ∃ s : 𝟙_ Q ⟶ X, s ≫ g = s ∧ u = stateBeside s (Pl.obj c) := by
  obtain ⟨c', η, ε, η', ε', hA, hB⟩ := hc
  exact ⟨_, dualState_comp η ε hu, Pl.eq_stateBeside_of_dual hA hB u⟩

end PointedLabels

end SymPlGH.Evaluation.Symmetric
