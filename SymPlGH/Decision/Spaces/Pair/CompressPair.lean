module

public import SymPlGH.Decision.Spaces.Pair.Compress

/-!
# Compressed conjugate pairs

Theorem 44.4, the alphabet: after compression to the corner duals still pair the
remainders, and the symmetric cups are still exchanged. The cups of a conjugate pair of a range,
restricted at the unit of the corner and projected to the compressed objects, form a conjugate
pair of the compressed range in the corner (`cmpPair`). The middle projection that compression
inserts between the two factors is absorbed by the cap (`cproj_whiskerRight_adjoint_r`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.IdempotentCompletion SymPlGH.Tensor.Symmetry

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {o : 𝟙_ C ⟶ 𝟙_ C} [ho : Fact (UnitProj d o)]

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

/-- A cap absorbs the left action on its first factor into the unit. -/
theorem cproj_whiskerRight_cap {A B : TargetRanges d} (e : A ⊗ B ⟶ 𝟙_ (TargetRanges d)) :
    cproj o A ▷ B ≫ e = A ◁ lact (unitK d o) B ≫ e ≫ unitK d o := by
  calc cproj o A ▷ B ≫ e = lact (unitK d o) (A ⊗ B) ≫ A ◁ lact (unitK d o) B ≫ e := by
        rw [cproj, comp_whiskerRight, ← lact_tensor, ← whiskerLeft_lact, Category.assoc]
    _ = A ◁ lact (unitK d o) B ≫ lact (unitK d o) (A ⊗ B) ≫ e := by
        rw [← Category.assoc, lact_natural, Category.assoc]
    _ = A ◁ lact (unitK d o) B ≫ e ≫ unitK d o := by
        rw [lact_natural, lact_unit]

/-- The compressed cups satisfy the zigzag identity up to the unit projection. -/
theorem core_zag {R Rb : TargetRanges d} (s : 𝟙_ _ ⟶ R ⊗ Rb) (r : 𝟙_ _ ⟶ Rb ⊗ R)
    (zag : s ▷ R ≫ (α_ _ _ _).hom ≫ R ◁ (DaggerKaroubi.monoidalDagger d).adjoint r = (λ_ R).hom ≫ (ρ_ R).inv) :
    (s ≫ (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o R) ▷ Rb ≫ cmpRange o R ◁ (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o Rb)) ▷ cmpRange o R ≫
        (α_ _ _ _).hom ≫
        cmpRange o R ◁ (cmpRange o Rb ◁ cmpι o R ≫ cmpι o Rb ▷ R ≫ (DaggerKaroubi.monoidalDagger d).adjoint r) =
      (λ_ _).hom ≫ (ρ_ _).inv ≫ cmpRange o R ◁ unitK d o := by
  have inner : (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o Rb) ▷ cmpRange o R ≫ cmpRange o Rb ◁ cmpι o R ≫ cmpι o Rb ▷ R ≫ (DaggerKaroubi.monoidalDagger d).adjoint r =
      Rb ◁ cmpι o R ≫ (DaggerKaroubi.monoidalDagger d).adjoint r ≫ unitK d o := by
    rw [← whisker_exchange_assoc, ← comp_whiskerRight_assoc, cmpι_proj, cproj_whiskerRight_cap,
      ← whiskerLeft_comp_assoc, cmpι_lact]
  calc (s ≫ (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o R) ▷ Rb ≫ cmpRange o R ◁ (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o Rb)) ▷ cmpRange o R ≫
        (α_ _ _ _).hom ≫ cmpRange o R ◁ (cmpRange o Rb ◁ cmpι o R ≫ cmpι o Rb ▷ R ≫ (DaggerKaroubi.monoidalDagger d).adjoint r)
      = s ▷ cmpRange o R ≫ (α_ _ _ _).hom ≫ (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o R) ▷ (Rb ⊗ cmpRange o R) ≫
          cmpRange o R ◁ ((DaggerKaroubi.monoidalDagger d).adjoint (cmpι o Rb) ▷ cmpRange o R ≫ cmpRange o Rb ◁ cmpι o R ≫
            cmpι o Rb ▷ R ≫ (DaggerKaroubi.monoidalDagger d).adjoint r) := by
        simp only [comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc,
          associator_naturality_left_assoc, whiskerLeft_comp]
    _ = s ▷ cmpRange o R ≫ (α_ _ _ _).hom ≫ R ◁ (Rb ◁ cmpι o R ≫ (DaggerKaroubi.monoidalDagger d).adjoint r ≫ unitK d o) ≫
          (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o R) ▷ 𝟙_ _ := by
        rw [inner, whisker_exchange]
    _ = 𝟙_ _ ◁ cmpι o R ≫ (s ▷ R ≫ (α_ _ _ _).hom ≫ R ◁ (DaggerKaroubi.monoidalDagger d).adjoint r) ≫ R ◁ unitK d o ≫
          (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o R) ▷ 𝟙_ _ := by
        simp only [whiskerLeft_comp, Category.assoc]
        rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc]
    _ = (λ_ _).hom ≫ (ρ_ _).inv ≫ cmpRange o R ◁ unitK d o := by
        rw [zag, Category.assoc, leftUnitor_naturality_assoc,
          rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, ← comp_whiskerRight,
          cmpι_iso, id_whiskerRight, Category.comp_id]

/-- **A conjugate pair from its two snake equations in the adjoint form of `zag`.** -/
def ConjugatePair.ofZags {K : Type*} [Category K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K]
    {e : MonoidalDagger K} {X Xb : K} (s : 𝟙_ K ⟶ X ⊗ Xb) (r : 𝟙_ K ⟶ Xb ⊗ X)
    (zag : s ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ e.adjoint r = (λ_ X).hom ≫ (ρ_ X).inv)
    (zag' : r ▷ Xb ≫ (α_ _ _ _).hom ≫ Xb ◁ e.adjoint s = (λ_ Xb).hom ≫ (ρ_ Xb).inv) :
    ConjugatePair e X where
  dual := Xb
  s := s
  r := r
  zag := zag
  zig := by
    have h := congrArg e.adjoint zag'
    have hρ : e.adjoint (ρ_ Xb).inv = (ρ_ Xb).hom := by rw [← e.adjoint_rightUnitor, e.adjoint_adjoint]
    simp only [e.adjoint_comp, e.adjoint_whiskerLeft, e.adjoint_whiskerRight, e.adjoint_adjoint,
      e.adjoint_associator, hρ, e.adjoint_leftUnitor, Category.assoc] at h
    exact h

variable (o) in
/-- The cups of a range, restricted at the unit of the corner and compressed. -/
def ccup {R Rb : TargetRanges d} (s : 𝟙_ _ ⟶ R ⊗ Rb) : 𝟙_ (Corner d o) ⟶ cmp o R ⊗ cmp o Rb :=
  ObjectProperty.homMk (unitι o ≫ s ≫ (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o R) ▷ Rb ≫ cmpRange o R ◁ (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o Rb))

/-- The adjoint of a compressed cup is the compressed adjoint cup. -/
theorem ccup_adjoint {R Rb : TargetRanges d} (s : 𝟙_ _ ⟶ R ⊗ Rb) :
    ((Corner.dagger (d := d) (o := o)).adjoint (ccup o s)).hom =
      cmpRange o R ◁ cmpι o Rb ≫ cmpι o R ▷ Rb ≫ (DaggerKaroubi.monoidalDagger d).adjoint s ≫ (DaggerKaroubi.monoidalDagger d).adjoint (unitι o) := by
  change (DaggerKaroubi.monoidalDagger d).adjoint (unitι o ≫ s ≫ (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o R) ▷ Rb ≫ cmpRange o R ◁ (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o Rb)) = _
  simp only [(DaggerKaroubi.monoidalDagger d).adjoint_comp,
    (DaggerKaroubi.monoidalDagger d).adjoint_whiskerLeft,
    (DaggerKaroubi.monoidalDagger d).adjoint_whiskerRight,
    (DaggerKaroubi.monoidalDagger d).adjoint_adjoint, Category.assoc]

/-- The unit projection fixes the adjoint unit inclusion. -/
theorem unitK_adjoint_unitι : unitK d o ≫ (DaggerKaroubi.monoidalDagger d).adjoint (unitι o) = (DaggerKaroubi.monoidalDagger d).adjoint (unitι o) := by
  rw [← unitι_proj, Category.assoc, unitι_iso, Category.comp_id]

/-- **The compressed snake equation.** -/
theorem cmp_zag {R Rb : TargetRanges d} (s : 𝟙_ _ ⟶ R ⊗ Rb) (r : 𝟙_ _ ⟶ Rb ⊗ R)
    (zag : s ▷ R ≫ (α_ _ _ _).hom ≫ R ◁ (DaggerKaroubi.monoidalDagger d).adjoint r = (λ_ R).hom ≫ (ρ_ R).inv) :
    ccup o s ▷ cmp o R ≫ (α_ _ _ _).hom ≫
        cmp o R ◁ (Corner.dagger (d := d) (o := o)).adjoint (ccup o r) =
      (λ_ (cmp o R)).hom ≫ (ρ_ (cmp o R)).inv := by
  apply ObjectProperty.hom_ext
  have hρ : (ρ_ (cmp o R)).inv.hom = (ρ_ (cmpRange o R)).inv ≫ cmpRange o R ◁ (DaggerKaroubi.monoidalDagger d).adjoint (unitι o) := by
    rw [← (Corner.dagger (d := d) (o := o)).adjoint_rightUnitor]
    change (DaggerKaroubi.monoidalDagger d).adjoint (ρ_ (cmp o R)).hom.hom = _
    rw [corner_rightUnitor, (DaggerKaroubi.monoidalDagger d).adjoint_comp,
      (DaggerKaroubi.monoidalDagger d).adjoint_whiskerLeft, (DaggerKaroubi.monoidalDagger d).adjoint_rightUnitor]
    rfl
  have core := core_zag (o := o) s r zag
  change (ccup o s).hom ▷ cmpRange o R ≫ (α_ _ _ _).hom ≫
      cmpRange o R ◁ ((Corner.dagger (d := d) (o := o)).adjoint (ccup o r)).hom =
    (λ_ (cmp o R)).hom.hom ≫ (ρ_ (cmp o R)).inv.hom
  rw [ccup_adjoint, hρ, corner_leftUnitor]
  change (unitι o ≫ s ≫ (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o R) ▷ Rb ≫ cmpRange o R ◁ (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o Rb)) ▷ cmpRange o R ≫
      (α_ _ _ _).hom ≫ cmpRange o R ◁ (cmpRange o Rb ◁ cmpι o R ≫ cmpι o Rb ▷ R ≫ (DaggerKaroubi.monoidalDagger d).adjoint r ≫
        (DaggerKaroubi.monoidalDagger d).adjoint (unitι o)) = _
  calc _ = unitι o ▷ cmpRange o R ≫ ((s ≫ (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o R) ▷ Rb ≫ cmpRange o R ◁ (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o Rb)) ▷
          cmpRange o R ≫ (α_ _ _ _).hom ≫
          cmpRange o R ◁ (cmpRange o Rb ◁ cmpι o R ≫ cmpι o Rb ▷ R ≫ (DaggerKaroubi.monoidalDagger d).adjoint r)) ≫
          cmpRange o R ◁ (DaggerKaroubi.monoidalDagger d).adjoint (unitι o) := by
        simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    _ = _ := by
        rw [core]
        simp only [Category.assoc, ← whiskerLeft_comp, unitK_adjoint_unitι]
        exact (Category.assoc _ _ _).symm

variable (o) in
/-- **The compressed conjugate pair.** -/
def cmpPair {R : TargetRanges d} (P : ConjugatePair (DaggerKaroubi.monoidalDagger d) R) :
    ConjugatePair (Corner.dagger (d := d) (o := o)) (cmp o R) :=
  ConjugatePair.ofZags (ccup o P.s) (ccup o P.r) (cmp_zag P.s P.r P.zag)
    (cmp_zag P.r P.s P.dualPair.zag)

end SymPlGH.Decision.Spaces.Pair
