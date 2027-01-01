module

public import SymPlGH.Literature.CompactOpeningDagger
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Conjugate cups and the trace of the symmetry

See Theorem 13.32. A *conjugate pair* for `X` is a dual object `X̄` with cups
`r : 𝟙 ⟶ X̄ ⊗ X` and `s : 𝟙 ⟶ X ⊗ X̄` satisfying the two snakes
`(1_X r*)(s 1_X) = 1_X` and `(1_X̄ s*)(r 1_X̄) = 1_X̄` (`ConjugatePair`). Equivalently `s`
and `r*` form an exact pairing of `X` with `X̄` (`ConjugatePair.exactPairing`), and the
interchanged cups form a pair for `X̄` (`ConjugatePair.dualPair`).

In a right rigid category with a monoidal dagger every object has a conjugate pair
(`ConjugatePair.ofRightDual`). In a symmetric category with unitary symmetry `c`, the
reversed cups `(c s, c r)` form a pair again (`ConjugatePair.reversed`; the text: "the
reversed pair satisfies the same snakes").

The trace of the symmetry is `t_X(f) = s*(f 1_X̄) c r` (`ConjugatePair.trace`). For
`u : X ⟶ Y` and `v : Y ⟶ X` and any pairs of `X` and `Y`, `t_X(vu) = t_Y(uv)`
(`ConjugatePair.trace_comm`), by the mate identities `(v^∨ 1_X) r_X = (1_Ȳ v) r_Y` and
`s_Y*(1_Y v^∨) = s_X*(v 1_X̄)`. In particular `t_X` does not depend on the pair
(`ConjugatePair.trace_eq`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C)

/-- **Conjugate cups** (Theorem 13.32): a dual `X̄` with cups `r : 𝟙 ⟶ X̄ ⊗ X`,
`s : 𝟙 ⟶ X ⊗ X̄` and the two snakes, written as the exact pairing of `s` with `r*`. -/
structure ConjugatePair (X : C) where
  /-- The conjugate object. -/
  dual : C
  /-- The cup `s : 𝟙 ⟶ X ⊗ X̄`. -/
  s : 𝟙_ C ⟶ X ⊗ dual
  /-- The cup `r : 𝟙 ⟶ X̄ ⊗ X`. -/
  r : 𝟙_ C ⟶ dual ⊗ X
  /-- The snake on `X̄`, adjoint form of `(1_X̄ s*)(r 1_X̄) = 1_X̄`. -/
  zig : dual ◁ s ≫ (α_ _ _ _).inv ≫ d.adjoint r ▷ dual = (ρ_ dual).hom ≫ (λ_ dual).inv
  /-- The snake on `X`: `(1_X r*)(s 1_X) = 1_X`. -/
  zag : s ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ d.adjoint r = (λ_ X).hom ≫ (ρ_ X).inv

namespace ConjugatePair

variable {d} {X Y : C}

/-- The exact pairing of `X` with its conjugate given by `s` and `r*`. -/
@[instance_reducible]
def exactPairing (P : ConjugatePair d X) : ExactPairing X P.dual where
  coevaluation' := P.s
  evaluation' := d.adjoint P.r
  coevaluation_evaluation' := P.zig
  evaluation_coevaluation' := P.zag

/-- The right dual given by a pair. -/
@[instance_reducible]
def hasRightDual (P : ConjugatePair d X) : HasRightDual X :=
  @HasRightDual.mk _ _ _ X P.dual P.exactPairing

/-- Adjoint of a structural composite. -/
theorem adjoint_zig_form {A B : C} (η : 𝟙_ C ⟶ A ⊗ B) (e : B ⊗ A ⟶ 𝟙_ C) :
    d.adjoint (B ◁ η ≫ (α_ _ _ _).inv ≫ e ▷ B) =
      d.adjoint e ▷ B ≫ (α_ _ _ _).hom ≫ B ◁ d.adjoint η := by
  rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight]
  have : d.adjoint (α_ B A B).inv = (α_ B A B).hom := by
    have h := d.adjoint_associator B A B
    rw [← h, d.adjoint_adjoint]
  rw [this, Category.assoc]

theorem adjoint_zag_form {A B : C} (η : 𝟙_ C ⟶ A ⊗ B) (e : B ⊗ A ⟶ 𝟙_ C) :
    d.adjoint (η ▷ A ≫ (α_ _ _ _).hom ≫ A ◁ e) =
      A ◁ d.adjoint e ≫ (α_ _ _ _).inv ≫ d.adjoint η ▷ A := by
  rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight,
    d.adjoint_associator, Category.assoc]

theorem Pairs.adjoint_unitors (Z : C) :
    d.adjoint ((ρ_ Z).hom ≫ (λ_ Z).inv) = (λ_ Z).hom ≫ (ρ_ Z).inv := by
  rw [d.adjoint_comp, d.adjoint_rightUnitor]
  have : d.adjoint (λ_ Z).inv = (λ_ Z).hom := by
    rw [← d.adjoint_leftUnitor, d.adjoint_adjoint]
  rw [this]
open Pairs

theorem Pairs.adjoint_unitors' (Z : C) :
    d.adjoint ((λ_ Z).hom ≫ (ρ_ Z).inv) = (ρ_ Z).hom ≫ (λ_ Z).inv := by
  rw [d.adjoint_comp, d.adjoint_leftUnitor]
  have : d.adjoint (ρ_ Z).inv = (ρ_ Z).hom := by
    rw [← d.adjoint_rightUnitor, d.adjoint_adjoint]
  rw [this]

/-- The interchanged cups form a conjugate pair for `X̄`; interchanging the cups carries the sign to
the dual. -/
def dualPair (P : ConjugatePair d X) : ConjugatePair d P.dual where
  dual := X
  s := P.r
  r := P.s
  zig := by
    have h := congrArg d.adjoint P.zag
    rw [adjoint_zag_form, adjoint_unitors', d.adjoint_adjoint] at h
    exact h
  zag := by
    have h := congrArg d.adjoint P.zig
    rw [adjoint_zig_form, adjoint_unitors, d.adjoint_adjoint] at h
    exact h

/-- The dual of the dual pair is the original object. -/
@[simp] theorem dualPair_dual (P : ConjugatePair d X) : P.dualPair.dual = X := rfl
/-- The `s` morphism of the dual pair is the original `r`. -/
@[simp] theorem dualPair_s (P : ConjugatePair d X) : P.dualPair.s = P.r := rfl
/-- The `r` morphism of the dual pair is the original `s`. -/
@[simp] theorem dualPair_r (P : ConjugatePair d X) : P.dualPair.r = P.s := rfl

/-- A right dual gives a conjugate pair with `s = η` and `r = ε*`. -/
def ofExactPairing (Xb : C) [ExactPairing X Xb] : ConjugatePair d X where
  dual := Xb
  s := η_ X Xb
  r := d.adjoint (ε_ X Xb)
  zig := by rw [d.adjoint_adjoint]; exact ExactPairing.coevaluation_evaluation X Xb
  zag := by rw [d.adjoint_adjoint]; exact ExactPairing.evaluation_coevaluation X Xb

/-- **Conjugate pairs exist** in a right rigid category. -/
def ofRightDual [RightRigidCategory C] (X : C) : ConjugatePair d X := ofExactPairing (Xᘁ)

/-- Rescaling the cups reciprocally keeps the snakes: `s ↦ a s`, `r ↦ ā⁻¹ r`. -/
def scale (P : ConjugatePair d X) (a : ℂ) (ha : a ≠ 0) : ConjugatePair d X where
  dual := P.dual
  s := a • P.s
  r := (star a)⁻¹ • P.r
  zig := by
    have e : d.adjoint ((star a)⁻¹ • P.r) = a⁻¹ • d.adjoint P.r := by
      rw [map_smulₛₗ, starRingEnd_apply, star_inv₀, star_star]
    rw [e, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      Linear.comp_smul, Linear.comp_smul, smul_smul, mul_inv_cancel₀ ha, one_smul]
    exact P.zig
  zag := by
    have e : d.adjoint ((star a)⁻¹ • P.r) = a⁻¹ • d.adjoint P.r := by
      rw [map_smulₛₗ, starRingEnd_apply, star_inv₀, star_star]
    rw [e, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      Linear.comp_smul, Linear.comp_smul, smul_smul, mul_inv_cancel₀ ha, one_smul]
    exact P.zag

/-- Scaling a pair keeps the dual. -/
@[simp] theorem scale_dual (P : ConjugatePair d X) (a : ℂ) (ha : a ≠ 0) :
    (P.scale a ha).dual = P.dual := rfl
/-- Scaling a pair scales the cup. -/
@[simp] theorem scale_s (P : ConjugatePair d X) (a : ℂ) (ha : a ≠ 0) :
    (P.scale a ha).s = a • P.s := rfl
/-- Scaling a pair scales the reversed cup inversely. -/
@[simp] theorem scale_r (P : ConjugatePair d X) (a : ℂ) (ha : a ≠ 0) :
    (P.scale a ha).r = (star a)⁻¹ • P.r := rfl

section Symmetric

variable [SymmetricCategory C]

/-- **The reversed pair** (Theorem 13.32): `(c s, c r)` satisfies the snakes again, as
`s' = c_{X̄,X} r` and `r' = c_{X,X̄} s`. Here the symmetry is unitary. -/
def reversed (unitary : ∀ A B : C, d.adjoint (β_ A B).hom = (β_ A B).inv)
    (P : ConjugatePair d X) : ConjugatePair d X where
  dual := P.dual
  s := P.r ≫ (β_ P.dual X).hom
  r := P.s ≫ (β_ X P.dual).hom
  zig := by
    have h : P.dual ◁ (P.r ≫ (β_ X P.dual).inv) ≫ (α_ _ _ _).inv ≫
        ((β_ P.dual X).hom ≫ d.adjoint P.s) ▷ P.dual = (ρ_ P.dual).hom ≫ (λ_ P.dual).inv :=
      (@BraidedCategory.exactPairing_swap _ _ _ _ P.dual X
        P.dualPair.exactPairing).coevaluation_evaluation'
    have e₁ : d.adjoint (P.s ≫ (β_ X P.dual).hom) = (β_ P.dual X).hom ≫ d.adjoint P.s := by
      rw [d.adjoint_comp, unitary, SymmetricCategory.braiding_swap_eq_inv_braiding]
    rw [e₁]
    rw [← SymmetricCategory.braiding_swap_eq_inv_braiding] at h
    exact h
  zag := by
    have h : (P.r ≫ (β_ X P.dual).inv) ▷ X ≫ (α_ _ _ _).hom ≫
        X ◁ ((β_ P.dual X).hom ≫ d.adjoint P.s) = (λ_ X).hom ≫ (ρ_ X).inv :=
      (@BraidedCategory.exactPairing_swap _ _ _ _ P.dual X
        P.dualPair.exactPairing).evaluation_coevaluation'
    have e₁ : d.adjoint (P.s ≫ (β_ X P.dual).hom) = (β_ P.dual X).hom ≫ d.adjoint P.s := by
      rw [d.adjoint_comp, unitary, SymmetricCategory.braiding_swap_eq_inv_braiding]
    rw [e₁]
    rw [← SymmetricCategory.braiding_swap_eq_inv_braiding] at h
    exact h

/-- The trace of the symmetry `t_X(f) = s*(f 1_X̄) c r` Theorem 13.32. -/
def trace (P : ConjugatePair d X) (f : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C :=
  P.r ≫ (β_ P.dual X).hom ≫ f ▷ P.dual ≫ d.adjoint P.s

/-- The mate `v^∨ : X̄ ⟶ Ȳ` of `v : Y ⟶ X`. -/
def mate (P : ConjugatePair d X) (Q : ConjugatePair d Y) (v : Y ⟶ X) : P.dual ⟶ Q.dual :=
  letI := P.hasRightDual
  letI := Q.hasRightDual
  d.adjoint (rightAdjointMate (d.adjoint v))

/-- `(v^∨ 1_X) r_X = (1_Ȳ v) r_Y`. -/
theorem r_mate (P : ConjugatePair d X) (Q : ConjugatePair d Y) (v : Y ⟶ X) :
    P.r ≫ P.mate Q v ▷ X = Q.r ≫ Q.dual ◁ v := by
  let _ := P.hasRightDual
  let _ := Q.hasRightDual
  have h := congrArg d.adjoint (rightAdjointMate_comp_evaluation (d.adjoint v))
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_adjoint] at h
  change d.adjoint (d.adjoint P.r) ≫ _ = d.adjoint (d.adjoint Q.r) ≫ _ at h
  rw [d.adjoint_adjoint, d.adjoint_adjoint] at h
  exact h

/-- `s_Y*(1_Y v^∨) = s_X*(v 1_X̄)`. -/
theorem mate_s (P : ConjugatePair d X) (Q : ConjugatePair d Y) (v : Y ⟶ X) :
    Y ◁ P.mate Q v ≫ d.adjoint Q.s = v ▷ P.dual ≫ d.adjoint P.s := by
  let _ := P.hasRightDual
  let _ := Q.hasRightDual
  have h := congrArg d.adjoint (coevaluation_comp_rightAdjointMate (d.adjoint v))
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_adjoint] at h
  exact h

/-- **Cyclicity of the trace** (Theorem 13.32): `t_X(vu) = t_Y(uv)` for any pairs. -/
theorem trace_comm (P : ConjugatePair d X) (Q : ConjugatePair d Y) (u : X ⟶ Y) (v : Y ⟶ X) :
    P.trace (u ≫ v) = Q.trace (v ≫ u) := by
  unfold trace
  calc P.r ≫ (β_ P.dual X).hom ≫ (u ≫ v) ▷ P.dual ≫ d.adjoint P.s
      = P.r ≫ (β_ P.dual X).hom ≫ u ▷ P.dual ≫ Y ◁ P.mate Q v ≫ d.adjoint Q.s := by
        rw [comp_whiskerRight, Category.assoc, ← mate_s P Q v]
    _ = P.r ≫ (β_ P.dual X).hom ≫ X ◁ P.mate Q v ≫ u ▷ Q.dual ≫ d.adjoint Q.s := by
        rw [whisker_exchange_assoc]
    _ = (P.r ≫ P.mate Q v ▷ X) ≫ (β_ Q.dual X).hom ≫ u ▷ Q.dual ≫ d.adjoint Q.s := by
        rw [Category.assoc, BraidedCategory.braiding_naturality_left_assoc]
    _ = Q.r ≫ (β_ Q.dual Y).hom ≫ (v ≫ u) ▷ Q.dual ≫ d.adjoint Q.s := by
        rw [r_mate, Category.assoc, BraidedCategory.braiding_naturality_right_assoc,
          comp_whiskerRight, Category.assoc]

/-- The trace does not depend on the pair. -/
theorem trace_eq (P Q : ConjugatePair d X) (f : X ⟶ X) : P.trace f = Q.trace f := by
  simpa using trace_comm P Q (𝟙 X) f

/-- The trace is linear. -/
theorem trace_add (P : ConjugatePair d X) (f g : X ⟶ X) :
    P.trace (f + g) = P.trace f + P.trace g := by
  simp [trace, MonoidalPreadditive.add_whiskerRight]

/-- The trace of a conjugate pair is linear under scalar multiplication. -/
theorem trace_smul (P : ConjugatePair d X) (c : ℂ) (f : X ⟶ X) :
    P.trace (c • f) = c • P.trace f := by
  simp [trace, MonoidalLinear.smul_whiskerRight]

end Symmetric

end ConjugatePair

end SymPlGH.Tensor.Symmetry
