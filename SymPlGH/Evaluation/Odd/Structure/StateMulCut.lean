module

public import SymPlGH.Literature.CompactOpeningDagger
public import SymPlGH.Decision.Spaces.Pair.UnitAction
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The cut of a Frobenius algebra by multiplication with a central idempotent state (Lemma 15.17)

Lemma 15.17 (the block cut at a centre copy is the multiplication by the copy of the centre at that slot; the
bundle of the centre, an even special dagger Frobenius algebra).

For a dagger algebra on `H` with projection `E`, product `M`, unit `U` and self-crossing `X` (the laws of a vacuum at
a support), and a state `c : 𝟙 ⟶ H`, the multiplication by `c` (`mulByState M c`) is:

* supported on `E` (`mulByState_supp`) when the product is;
* central for the product on both sides (`mulByState_mul_left`, `mulByState_mul_right`) when `c` commutes with every
  element (`ρ⁻¹ (1 ⊗ c) M = λ⁻¹ (c ⊗ 1) M`);
* idempotent (`mulByState_idem`) when `c` is (`c · c = c`);
* self-adjoint (`mulByState_adj`) when `c` is fixed by the involution of the Frobenius algebra
  (`η M^* (c^* ⊗ 1) λ = c`), through the Frobenius law and the unit law;
* natural for the self-crossing on both sides (`mulByState_self_left`, `mulByState_self_right`) when the self-crossing
  passes `c` as it passes the unit;
* cut by an endomorphism `s` of the unit when `c` is (`lact_mulByState`);
* the unit multiplied by `c` is `c` (`unit_mulByState`), so that the squared norm of the unit cut by it is `c U^*`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces.Pair (lact lact_natural lact_tensor)

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}
  {H : C} {E : H ⟶ H} {M : H ⊗ H ⟶ H} {U : 𝟙_ C ⟶ H} {X : H ⊗ H ⟶ H ⊗ H}

variable (M) in
/-- **The multiplication by a state** `c : 𝟙 ⟶ H` on the left: `λ⁻¹ (c ⊗ 1) M`. -/
def mulByState (c : 𝟙_ C ⟶ H) : H ⟶ H := (λ_ H).inv ≫ (c ▷ H) ≫ M

variable {c : 𝟙_ C ⟶ H}

/-- The product followed by the projection, when the product is supported. -/
theorem mul_E_of (he : E ≫ E = E) (hm : (E ⊗ₘ E) ≫ M ≫ E = M) : M ≫ E = M := by
  rw [← hm]
  simp only [Category.assoc, he]

/-- **The multiplication by a state is supported** on the projection of a supported product. -/
theorem mulByState_supp (he : E ≫ E = E) (hm : (E ⊗ₘ E) ≫ M ≫ E = M) : mulByState M c ≫ E = mulByState M c := by
  unfold mulByState
  rw [Category.assoc, Category.assoc, mul_E_of he hm]

/-- Right whiskering of a map premultiplied by the state `c` equals premultiplying the whiskered
    map by `c` on the first factor. -/
theorem mulByState_whiskerRight_eq (f : H ⊗ H ⟶ H) :
    ((λ_ H).inv ≫ (c ▷ H) ≫ f) ▷ H = (λ_ (H ⊗ H)).inv ≫ (c ▷ (H ⊗ H)) ≫ (α_ H H H).inv ≫ (f ▷ H) := by
  monoidal

/-- Left whiskering of a map premultiplied by the state `c` equals inserting `c` on the right of
    the first factor and then applying the whiskered map. -/
theorem whiskerLeft_mulByState_eq (f : H ⊗ H ⟶ H) :
    H ◁ ((λ_ H).inv ≫ (c ▷ H) ≫ f) = (((ρ_ H).inv ≫ (H ◁ c)) ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ f) := by
  monoidal

/-- **The multiplication by a state is central for the product on the left**: `(c x) y = c (x y)`. -/
theorem mulByState_mul_left (hassoc : (M ▷ H) ≫ M = (α_ H H H).hom ≫ (H ◁ M) ≫ M) :
    (mulByState M c ▷ H) ≫ M = M ≫ mulByState M c := by
  unfold mulByState
  rw [mulByState_whiskerRight_eq]
  simp only [Category.assoc]
  rw [hassoc, Iso.inv_hom_id_assoc,
    ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]

/-- **The multiplication by a central state is central for the product on the right**: `x (c y) = c (x y)`. -/
theorem mulByState_mul_right (hassoc : (M ▷ H) ≫ M = (α_ H H H).hom ≫ (H ◁ M) ≫ M)
    (hcent : (ρ_ H).inv ≫ (H ◁ c) ≫ M = (λ_ H).inv ≫ (c ▷ H) ≫ M) :
    (H ◁ mulByState M c) ≫ M = M ≫ mulByState M c := by
  have e1 : (H ◁ mulByState M c) ≫ M = (((ρ_ H).inv ≫ (H ◁ c) ≫ M) ▷ H) ≫ M := by
    unfold mulByState
    rw [whiskerLeft_mulByState_eq, Category.assoc, Category.assoc, ← hassoc, comp_whiskerRight, Category.assoc,
      comp_whiskerRight, comp_whiskerRight, Category.assoc]
    simp only [Category.assoc]
  rw [e1, hcent]
  exact mulByState_mul_left hassoc

/-- The multiplication by a state applied to a state is their product. -/
theorem state_mulByState (c' : 𝟙_ C ⟶ H) : c' ≫ mulByState M c = (λ_ (𝟙_ C)).inv ≫ (c ⊗ₘ c') ≫ M := by
  unfold mulByState
  rw [leftUnitor_inv_naturality_assoc, ← Category.assoc ((𝟙_ C) ◁ c'), ← MonoidalCategory.tensorHom_def']

/-- **The multiplication by an idempotent state is idempotent.** -/
theorem mulByState_idem (hassoc : (M ▷ H) ≫ M = (α_ H H H).hom ≫ (H ◁ M) ≫ M)
    (hcc : (λ_ (𝟙_ C)).inv ≫ (c ⊗ₘ c) ≫ M = c) : mulByState M c ≫ mulByState M c = mulByState M c := by
  have e : mulByState M c ≫ mulByState M c = (λ_ H).inv ≫ (c ▷ H) ≫ (mulByState M c ▷ H) ≫ M := by
    rw [mulByState_mul_left hassoc]
    unfold mulByState
    simp only [Category.assoc]
  rw [e, ← Category.assoc (c ▷ H), ← comp_whiskerRight, state_mulByState, hcc]
  rfl

/-- **The unit multiplied by a state on `E` is the state.** -/
theorem unit_mulByState (hmu : (ρ_ H).inv ≫ (H ◁ U) ≫ M = E) (hcE : c ≫ E = c) : U ≫ mulByState M c = c := by
  rw [state_mulByState, MonoidalCategory.tensorHom_def, unitors_inv_equal]
  simp only [Category.assoc]
  rw [← rightUnitor_inv_naturality_assoc, hmu, hcE]

/-- **The squared norm of the unit cut by the multiplication by a state on `E`** is `c U^*`. -/
theorem unit_mulByState_adjoint (hmu : (ρ_ H).inv ≫ (H ◁ U) ≫ M = E) (hcE : c ≫ E = c) :
    U ≫ mulByState M c ≫ D.adjoint U = c ≫ D.adjoint U := by
  rw [← Category.assoc, unit_mulByState hmu hcE]

/-- **The cut by an endomorphism of the unit fixing the state fixes its multiplication.** -/
theorem lact_mulByState (s : 𝟙_ C ⟶ 𝟙_ C) (hcs : c ≫ lact s H = c) : lact s H ≫ mulByState M c = mulByState M c := by
  rw [lact_natural]
  unfold mulByState
  rw [Category.assoc, Category.assoc, ← lact_natural, lact_tensor, ← Category.assoc (c ▷ H), ← comp_whiskerRight,
    hcs]

/-! ### The adjoint -/

/-- The adjoint of multiplication by a state `c` is the adjoint of `M`, then the adjoint of `c` on
    the first factor, then the left unitor. -/
theorem adjoint_mulByState (c : 𝟙_ C ⟶ H) :
    D.adjoint (mulByState M c) = D.adjoint M ≫ (D.adjoint c ▷ H) ≫ (λ_ H).hom := by
  unfold mulByState
  rw [D.adjoint_comp, D.adjoint_comp, D.adjoint_whiskerRight, ← D.adjoint_leftUnitor, D.adjoint_adjoint,
    Category.assoc]

/-- The Frobenius law in its mirrored form, the adjoint of the given one. -/
theorem frobenius_adjoint_mirror (hfrob : (H ◁ D.adjoint M) ≫ (α_ H H H).inv ≫ (M ▷ H) = M ≫ D.adjoint M) :
    (D.adjoint M ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ M) = M ≫ D.adjoint M := by
  have h := congrArg D.adjoint hfrob
  rw [D.adjoint_comp, D.adjoint_comp, D.adjoint_comp, D.adjoint_whiskerRight, D.adjoint_whiskerLeft,
    D.adjoint_adjoint, ← D.adjoint_associator, D.adjoint_adjoint] at h
  simpa only [Category.assoc] using h

/-- A costate on the first factor of a triple product passes through the multiplication. -/
theorem whiskerRight_costate_mul (c' : H ⟶ 𝟙_ C) :
    ((c' ▷ H) ▷ H) ≫ ((λ_ H).hom ▷ H) ≫ M = (α_ H H H).hom ≫ (H ◁ M) ≫ (c' ▷ H) ≫ (λ_ H).hom := by
  have k : ((c' ▷ H) ▷ H) ≫ ((λ_ H).hom ▷ H) = (α_ H H H).hom ≫ (c' ▷ (H ⊗ H)) ≫ (λ_ (H ⊗ H)).hom := by
    monoidal
  rw [← Category.assoc, k, Category.assoc, Category.assoc, ← leftUnitor_naturality, ← whisker_exchange_assoc]

/-- **The multiplication by a state fixed by the involution is self-adjoint** (Lemma 15.17): with `c = η M^* (c^* ⊗ 1)
λ`, the Frobenius law and the unit law give `λ⁻¹ (c ⊗ 1) M = M^* (c^* ⊗ 1) λ`. -/
theorem mulByState_adj (he : E ≫ E = E) (hea : D.adjoint E = E) (hm : (E ⊗ₘ E) ≫ M ≫ E = M)
    (hum : (λ_ H).inv ≫ (U ▷ H) ≫ M = E)
    (hfrob : (H ◁ D.adjoint M) ≫ (α_ H H H).inv ≫ (M ▷ H) = M ≫ D.adjoint M)
    (hstar : U ≫ D.adjoint M ≫ (D.adjoint c ▷ H) ≫ (λ_ H).hom = c) :
    D.adjoint (mulByState M c) = mulByState M c := by
  rw [adjoint_mulByState]
  have hEM : E ≫ D.adjoint M = D.adjoint M := by
    rw [← hea, ← D.adjoint_comp, mul_E_of he hm]
  symm
  calc mulByState M c
      = (λ_ H).inv ≫ ((U ≫ D.adjoint M ≫ (D.adjoint c ▷ H) ≫ (λ_ H).hom) ▷ H) ≫ M := by
        unfold mulByState
        rw [hstar]
    _ = (λ_ H).inv ≫ (U ▷ H) ≫ (D.adjoint M ▷ H) ≫ (((D.adjoint c ▷ H) ▷ H) ≫ ((λ_ H).hom ▷ H) ≫ M) := by
        simp only [comp_whiskerRight, Category.assoc]
    _ = ((λ_ H).inv ≫ (U ▷ H) ≫ M) ≫ D.adjoint M ≫ (D.adjoint c ▷ H) ≫ (λ_ H).hom := by
        rw [whiskerRight_costate_mul, ← Category.assoc (D.adjoint M ▷ H), ← Category.assoc (D.adjoint M ▷ H ≫ _),
          Category.assoc (D.adjoint M ▷ H), frobenius_adjoint_mirror hfrob]
        simp only [Category.assoc]
    _ = D.adjoint M ≫ (D.adjoint c ▷ H) ≫ (λ_ H).hom := by
        rw [hum, ← Category.assoc, hEM]

/-! ### The self-crossing -/

/-- Inserting the state `c` on a tensor square and reassociating is the right whiskering of
    inserting `c` on one factor. -/
theorem mulByState_whiskerRight_id :
    (λ_ (H ⊗ H)).inv ≫ (c ▷ (H ⊗ H)) ≫ (α_ H H H).inv = ((λ_ H).inv ≫ (c ▷ H)) ▷ H := by
  monoidal

/-- A supported self-crossing absorbs the projection on its first output. -/
theorem self_whiskerRight_E (he : E ≫ E = E) (hs : (E ⊗ₘ E) ≫ X ≫ (E ⊗ₘ E) = X) : X ≫ (E ▷ H) = X := by
  have h1 : (E ⊗ₘ E) ≫ (E ▷ H) = E ⊗ₘ E := by
    rw [MonoidalCategory.tensorHom_def', Category.assoc, ← comp_whiskerRight, he]
  rw [← hs]
  simp only [Category.assoc, h1]

/-- **The self-crossing passes the multiplication by a state on its left** when it passes the state as it passes the
unit: `(c x) ⊗ y ↦ y ⊗ (c x)`. -/
theorem mulByState_self_left (he : E ≫ E = E) (hs : (E ⊗ₘ E) ≫ X ≫ (E ⊗ₘ E) = X)
    (hsm : (M ▷ H) ≫ X = (α_ H H H).hom ≫ (H ◁ X) ≫ (α_ H H H).inv ≫ (X ▷ H) ≫ (α_ H H H).hom ≫ (H ◁ M))
    (hcX : (λ_ H).inv ≫ (c ▷ H) ≫ X = E ≫ (ρ_ H).inv ≫ (H ◁ c)) :
    (mulByState M c ▷ H) ≫ X = X ≫ (H ◁ mulByState M c) := by
  unfold mulByState
  rw [mulByState_whiskerRight_eq]
  simp only [Category.assoc]
  rw [hsm, Iso.inv_hom_id_assoc, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc,
    ← Category.assoc (c ▷ (H ⊗ H)), ← Category.assoc (λ_ (H ⊗ H)).inv, mulByState_whiskerRight_id,
    ← Category.assoc (((λ_ H).inv ≫ c ▷ H) ▷ H), ← comp_whiskerRight, Category.assoc, hcX, whiskerLeft_mulByState_eq]
  simp only [comp_whiskerRight, Category.assoc]
  rw [← Category.assoc X, self_whiskerRight_E he hs]

/-- **The self-crossing passes the multiplication by a self-adjoint state on its right.** -/
theorem mulByState_self_right (hXa : D.adjoint X = X) (hQa : D.adjoint (mulByState M c) = mulByState M c)
    (hl : (mulByState M c ▷ H) ≫ X = X ≫ (H ◁ mulByState M c)) :
    (H ◁ mulByState M c) ≫ X = X ≫ (mulByState M c ▷ H) := by
  have h := congrArg D.adjoint hl
  rw [D.adjoint_comp, D.adjoint_comp, D.adjoint_whiskerRight, D.adjoint_whiskerLeft, hXa, hQa] at h
  exact h.symm

end SymPlGH.Evaluation.Odd.Structure
