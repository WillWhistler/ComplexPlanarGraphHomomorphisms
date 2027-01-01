module

public import SymPlGH.Evaluation.Symmetric.GradeWords
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Words of total grade zero pass a state: the categorical form

Section 17, in a preadditive monoidal category. Words of one letter are
objects `w W` with comparisons `e`, the letter carries grade projectors `P a` indexed by a finite
commutative group, and the total grades of words are `totalGrade e P` (`GradeWords`). A word `W`
crosses a word `Z` by `cr W Z : w W ⊗ w Z ⟶ w Z ⊗ w W`; on a tensor word the second factor crosses
first (`CrossTensor`), and the empty word crosses by the unitors (`CrossEmpty`).

For a state `τ : 1 ⟶ X` write `R_τ Y = ρ⁻¹ (Y ◁ τ) : Y ⟶ Y ⊗ X` and `L_τ Y = λ⁻¹ (τ ▷ Y)`. A grade
family `E` on `W` shifts a family of states `τ` of `Z` when `E a ≫ R_(τ k) ≫ cr = E a ≫ L_(τ (a k))`
(`Shifts`). The empty word shifts with `[a = 1]` (`shifts_empty`), shifting families are closed
under the convolution on a tensor word (`Shifts.tensor`, the induction on the word), so if the letter
shifts with its projectors, every word shifts with its total grades (`shifts_totalGrade`), and the
total grade `1` passes `τ 1` literally (`Shifts.passes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.ZeroGrade

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Symmetric

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]

section States

variable {X : C} (τ : 𝟙_ C ⟶ X)

/-- A state on the right: `R_τ Y = ρ⁻¹ (Y ◁ τ)`. -/
def stR (Y : C) : Y ⟶ Y ⊗ X := (ρ_ Y).inv ≫ (Y ◁ τ)

/-- A state on the left: `L_τ Y = λ⁻¹ (τ ▷ Y)`. -/
def stL (Y : C) : Y ⟶ X ⊗ Y := (λ_ Y).inv ≫ (τ ▷ Y)

/-- The right state shift is natural. -/
theorem stR_natural {Y Y' : C} (f : Y ⟶ Y') : f ≫ stR τ Y' = stR τ Y ≫ (f ▷ X) := by
  unfold stR
  simp only [Category.assoc]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange]

/-- The left state shift is natural. -/
theorem stL_natural {Y Y' : C} (f : Y ⟶ Y') : f ≫ stL τ Y' = stL τ Y ≫ (X ◁ f) := by
  unfold stL
  simp only [Category.assoc]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange]

/-- The right state shift of a tensor product, reassociated, is the whiskered shift. -/
theorem stR_tensor (Y Y' : C) : stR τ (Y ⊗ Y') ≫ (α_ Y Y' X).hom = Y ◁ stR τ Y' := by
  unfold stR
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, associator_naturality_right]
  monoidal

/-- The whiskered left state shift, reassociated, is the whiskered right shift. -/
theorem stL_whiskerLeft (Y Y' : C) : (Y ◁ stL τ Y') ≫ (α_ Y X Y').inv = stR τ Y ▷ Y' := by
  unfold stL stR
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, associator_inv_naturality_middle,
    comp_whiskerRight]
  monoidal

/-- The whiskered left state shift, reassociated, is the left shift of the tensor product. -/
theorem stL_tensor (Y Y' : C) : (stL τ Y ▷ Y') ≫ (α_ X Y Y').hom = stL τ (Y ⊗ Y') := by
  unfold stL
  rw [comp_whiskerRight, Category.assoc, associator_naturality_left]
  monoidal

/-- The left state shift at the unit is the state. -/
theorem stL_unit : stL τ (𝟙_ C) ≫ (ρ_ X).hom = τ := by
  unfold stL
  rw [Category.assoc, rightUnitor_naturality, ← Category.assoc, ← unitors_equal,
    Iso.inv_hom_id, Category.id_comp]

attribute [reassoc] stR_natural stL_natural stR_tensor stL_whiskerLeft stL_tensor

end States

/-- The empty word passes a state. -/
theorem empty_cross_state {E0 : C} (f : E0 ⟶ 𝟙_ C) (g : 𝟙_ C ⟶ E0) (hfg : f ≫ g = 𝟙 _)
    {X : C} (τ : 𝟙_ C ⟶ X) :
    stR τ E0 ≫ (f ▷ X) ≫ (λ_ X).hom ≫ (ρ_ X).inv ≫ (X ◁ g) = stL τ E0 := by
  unfold stR stL
  simp only [Category.assoc]
  rw [whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc, leftUnitor_naturality_assoc,
    unitors_equal, Iso.inv_hom_id_assoc, rightUnitor_inv_naturality_assoc, ← whisker_exchange,
    ← unitors_inv_equal, leftUnitor_inv_naturality_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    hfg, MonoidalCategory.whiskerLeft_id, Category.id_comp]

variable {Γ : Type} [CommGroup Γ] [Fintype Γ] [DecidableEq Γ]
variable {w : Word Unit → C} (e : ∀ A B : Word Unit, w (.tensor A B) ≅ w A ⊗ w B)
  (e₀ : w .empty ≅ 𝟙_ C) (P : Γ → (w (.letter ()) ⟶ w (.letter ())))
  (cr : ∀ W Y : Word Unit, w W ⊗ w Y ⟶ w Y ⊗ w W)

/-- **The crossing of a tensor word**: the second factor crosses first, then the first. -/
def CrossTensor : Prop :=
  ∀ A B Y : Word Unit, cr (.tensor A B) Y =
    ((e A B).hom ▷ w Y) ≫ (α_ (w A) (w B) (w Y)).hom ≫ (w A ◁ cr B Y) ≫
      (α_ (w A) (w Y) (w B)).inv ≫ (cr A Y ▷ w B) ≫ (α_ (w Y) (w A) (w B)).hom ≫
        (w Y ◁ (e A B).inv)

/-- **The crossing of the empty word** is the composite of the unitors. -/
def CrossEmpty : Prop :=
  ∀ Y : Word Unit, cr .empty Y =
    (e₀.hom ▷ w Y) ≫ (λ_ (w Y)).hom ≫ (ρ_ (w Y)).inv ≫ (w Y ◁ e₀.inv)

/-- **A grade family `E` on `W` shifts the states `τ` of `Z`**:
`E a ≫ R_(τ k) ≫ cr = E a ≫ L_(τ (a k))`. -/
def Shifts (Z : Word Unit) (τ : Γ → (𝟙_ C ⟶ w Z)) (W : Word Unit) (E : Γ → (w W ⟶ w W)) : Prop :=
  ∀ a k : Γ, E a ≫ stR (τ k) (w W) ≫ cr W Z = E a ≫ stL (τ (a * k)) (w W)

variable {e e₀ P cr}

/-- The empty word shifts with `[a = 1]`. -/
theorem shifts_empty (hE : CrossEmpty e₀ cr) (Z : Word Unit) (τ : Γ → (𝟙_ C ⟶ w Z)) :
    Shifts cr Z τ .empty (totalGrade e P .empty) := by
  intro a k
  rw [totalGrade_empty]
  by_cases ha : a = 1
  · subst ha
    simp only [ite_true, Category.id_comp, one_mul]
    rw [hE Z]
    exact empty_cross_state e₀.hom e₀.inv e₀.hom_inv_id (τ k)
  · simp only [ha, ite_false, Limits.zero_comp]

/-- **One term of the convolution** (the induction on the word): if `E₁ b` shifts on `A` and
`E₂ c` on `B`, the crossing of `A B` shifts `E₁ b ⊗ E₂ c` by `b c`. -/
theorem term_shift {A B Z : Word Unit} {τ : Γ → (𝟙_ C ⟶ w Z)}
    {E₁ : Γ → (w A ⟶ w A)} {E₂ : Γ → (w B ⟶ w B)}
    (hA : Shifts cr Z τ A E₁) (hB : Shifts cr Z τ B E₂) (b c k : Γ) :
    (E₁ b ⊗ₘ E₂ c) ≫ stR (τ k) (w A ⊗ w B) ≫ (α_ (w A) (w B) (w Z)).hom ≫ (w A ◁ cr B Z) ≫
        (α_ (w A) (w Z) (w B)).inv ≫ (cr A Z ▷ w B) ≫ (α_ (w Z) (w A) (w B)).hom =
      (E₁ b ⊗ₘ E₂ c) ≫ stL (τ (b * (c * k))) (w A ⊗ w B) := by
  calc (E₁ b ⊗ₘ E₂ c) ≫ stR (τ k) (w A ⊗ w B) ≫ (α_ (w A) (w B) (w Z)).hom ≫ (w A ◁ cr B Z) ≫
        (α_ (w A) (w Z) (w B)).inv ≫ (cr A Z ▷ w B) ≫ (α_ (w Z) (w A) (w B)).hom
      = (E₁ b ⊗ₘ (E₂ c ≫ stR (τ k) (w B) ≫ cr B Z)) ≫
          (α_ (w A) (w Z) (w B)).inv ≫ (cr A Z ▷ w B) ≫ (α_ (w Z) (w A) (w B)).hom := by
        rw [← Category.assoc (stR _ _), stR_tensor, ← MonoidalCategory.whiskerLeft_comp_assoc,
          ← Category.assoc (E₁ b ⊗ₘ E₂ c), ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
    _ = (E₁ b ⊗ₘ E₂ c) ≫ ((stR (τ (c * k)) (w A) ≫ cr A Z) ▷ w B) ≫
          (α_ (w Z) (w A) (w B)).hom := by
        rw [hB c k, ← Category.comp_id (E₁ b), ← tensorHom_comp_tensorHom, id_tensorHom,
          Category.comp_id, Category.assoc, ← Category.assoc (w A ◁ _), stL_whiskerLeft,
          ← comp_whiskerRight_assoc]
    _ = ((E₁ b ≫ stR (τ (c * k)) (w A) ≫ cr A Z) ⊗ₘ E₂ c) ≫ (α_ (w Z) (w A) (w B)).hom := by
        rw [← Category.assoc (E₁ b ⊗ₘ E₂ c), ← tensorHom_id, tensorHom_comp_tensorHom,
          Category.comp_id]
    _ = (E₁ b ⊗ₘ E₂ c) ≫ stL (τ (b * (c * k))) (w A ⊗ w B) := by
        rw [hA b (c * k), ← Category.comp_id (E₂ c), ← tensorHom_comp_tensorHom, tensorHom_id,
          Category.comp_id, Category.assoc, stL_tensor]

/-- **The induction on the word**: shifting families on `A` and `B` give a shifting family on
`A B`, their convolution read through the comparison. -/
theorem Shifts.tensor (hT : CrossTensor e cr) {A B Z : Word Unit} {τ : Γ → (𝟙_ C ⟶ w Z)}
    {E₁ : Γ → (w A ⟶ w A)} {E₂ : Γ → (w B ⟶ w B)}
    (hA : Shifts cr Z τ A E₁) (hB : Shifts cr Z τ B E₂) :
    Shifts cr Z τ (.tensor A B)
      (fun a => (e A B).hom ≫ (∑ b, E₁ b ⊗ₘ E₂ (b⁻¹ * a)) ≫ (e A B).inv) := by
  intro a k
  have hcr : ((e A B).inv ▷ w Z) ≫ cr (.tensor A B) Z =
      (α_ (w A) (w B) (w Z)).hom ≫ (w A ◁ cr B Z) ≫ (α_ (w A) (w Z) (w B)).inv ≫
        (cr A Z ▷ w B) ≫ (α_ (w Z) (w A) (w B)).hom ≫ (w Z ◁ (e A B).inv) := by
    rw [hT A B Z, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
  have sum : (∑ b, E₁ b ⊗ₘ E₂ (b⁻¹ * a)) ≫ stR (τ k) (w A ⊗ w B) ≫ (α_ (w A) (w B) (w Z)).hom ≫
      (w A ◁ cr B Z) ≫ (α_ (w A) (w Z) (w B)).inv ≫ (cr A Z ▷ w B) ≫ (α_ (w Z) (w A) (w B)).hom =
      (∑ b, E₁ b ⊗ₘ E₂ (b⁻¹ * a)) ≫ stL (τ (a * k)) (w A ⊗ w B) := by
    rw [Preadditive.sum_comp, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [term_shift hA hB, show b * (b⁻¹ * a * k) = a * k by group]
  have sum' := congrArg (· ≫ (w Z ◁ (e A B).inv)) sum
  simp only [Category.assoc] at sum' ⊢
  rw [← Category.assoc ((e A B).inv) (stR _ _), stR_natural, Category.assoc, hcr,
    stL_natural, sum']

/-- **Every word shifts with its total grades** when the letter shifts with its projectors. -/
theorem shifts_totalGrade (hT : CrossTensor e cr) (hE : CrossEmpty e₀ cr) {Z : Word Unit}
    {τ : Γ → (𝟙_ C ⟶ w Z)} (hL : Shifts cr Z τ (.letter ()) P) :
    ∀ W : Word Unit, Shifts cr Z τ W (totalGrade e P W)
  | .empty => shifts_empty hE Z τ
  | .letter () => hL
  | .tensor A B => Shifts.tensor hT (shifts_totalGrade hT hE hL A) (shifts_totalGrade hT hE hL B)

/-- **A grade-one member passes the state literally**: `E 1 ≫ R_(τ 1) ≫ cr = E 1 ≫ L_(τ 1)`. -/
theorem Shifts.passes {Z W : Word Unit} {τ : Γ → (𝟙_ C ⟶ w Z)} {E : Γ → (w W ⟶ w W)}
    (h : Shifts cr Z τ W E) : E 1 ≫ stR (τ 1) (w W) ≫ cr W Z = E 1 ≫ stL (τ 1) (w W) := by
  have := h 1 1
  rwa [mul_one] at this

variable (e cr) in
/-- **The crossing past a tensor word**: the first word crosses the first factor, then the
second. -/
def CrossRight : Prop :=
  ∀ W Z X : Word Unit, cr W (.tensor Z X) =
    (w W ◁ (e Z X).hom) ≫ (α_ (w W) (w Z) (w X)).inv ≫ (cr W Z ▷ w X) ≫
      (α_ (w Z) (w W) (w X)).hom ≫ (w Z ◁ cr W X) ≫ (α_ (w Z) (w X) (w W)).inv ≫
        ((e Z X).inv ▷ w W)

variable (cr) in
/-- **A map passed centrally by a grade-zero part `E` of `W`**:
`(E ⊗ g) ≫ c_(W, Y) = (E ▷ X) ≫ c_(W, X) ≫ (g ▷ W)`. -/
def CentralPass (W : Word Unit) (E : w W ⟶ w W) {X Y : Word Unit} (g : w X ⟶ w Y) : Prop :=
  (E ⊗ₘ g) ≫ cr W Y = (E ▷ w X) ≫ cr W X ≫ (g ▷ w W)

/-- **Unbending**: a map `g = κ (σ ⊗ 1)` from a state `σ` of `Z` and a map `κ : Z X → Y` for which
the crossing of `W` is natural is passed centrally by `E` when `E` passes `σ`. -/
theorem centralPass_unbend (hR : CrossRight e cr) {W X Y Z : Word Unit} {E : w W ⟶ w W}
    {σ : 𝟙_ C ⟶ w Z} (hσ : E ≫ stR σ (w W) ≫ cr W Z = E ≫ stL σ (w W))
    {κ : w (.tensor Z X) ⟶ w Y} (hκ : (w W ◁ κ) ≫ cr W Y = cr W (.tensor Z X) ≫ (κ ▷ w W))
    {g : w X ⟶ w Y} (hg : g = stL σ (w X) ≫ (e Z X).inv ≫ κ) :
    CentralPass cr W E g := by
  unfold CentralPass
  have h1 : (E ⊗ₘ g) ≫ cr W Y =
      (E ⊗ₘ (stL σ (w X) ≫ (e Z X).inv)) ≫ cr W (.tensor Z X) ≫ (κ ▷ w W) := by
    rw [hg, ← Category.assoc (stL σ _), ← Category.comp_id E, ← tensorHom_comp_tensorHom,
      Category.assoc, id_tensorHom, hκ, Category.comp_id]
  have h2 : (E ⊗ₘ (stL σ (w X) ≫ (e Z X).inv)) ≫ cr W (.tensor Z X) =
      (E ▷ w X) ≫ cr W X ≫ (stL σ (w X) ▷ w W) ≫ ((e Z X).inv ▷ w W) := by
    rw [hR W Z X, tensorHom_def, MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc (w W) (e Z X).inv (e Z X).hom, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, ← Category.assoc (w W ◁ stL σ (w X)),
      stL_whiskerLeft, ← comp_whiskerRight_assoc,
      ← comp_whiskerRight_assoc, Category.assoc, hσ, comp_whiskerRight_assoc, stL_tensor_assoc,
      ← stL_natural_assoc, ← stL_tensor, Category.assoc, Iso.hom_inv_id_assoc]
  rw [h1, ← Category.assoc, h2]
  simp only [Category.assoc, ← comp_whiskerRight]
  rw [hg]

section Letter

variable {V Y : C} (Pr : Γ → (V ⟶ V)) (c : V ⊗ Y ⟶ Y ⊗ V) (m : V ⊗ V ⟶ V)

/-- **The letter shift**, `c (x ⊗ τ_g) = τ_(b g) ⊗ x` for `x ∈ V_b`. Inputs: the
passage of the state decomposes along the grades (`bridge`: `c (1 ⊗ t) = Σ_a τ_a ⊗ P_a`), the
crossing is natural for the product `m` (`copyNat`), the product carries `V_a V_b` into `V_(a b)`
(`fusion`), and the product with `V_g` cancels (`cancel`). -/
theorem letter_shift (hmul : ∀ a b, Pr a ≫ Pr b = if a = b then Pr a else 0)
    (copyNat : (m ▷ Y) ≫ c = (α_ V V Y).hom ≫ (V ◁ c) ≫ (α_ V Y V).inv ≫ (c ▷ V) ≫
      (α_ Y V V).hom ≫ (Y ◁ m))
    (fusion : ∀ a b d, (Pr a ⊗ₘ Pr b) ≫ m ≫ Pr d = if d = a * b then (Pr a ⊗ₘ Pr b) ≫ m else 0)
    (cancel : ∀ (g : Γ) (Δ Δ' : V ⟶ Y ⊗ V),
      (Δ ⊗ₘ Pr g) ≫ (α_ Y V V).hom ≫ (Y ◁ m) = (Δ' ⊗ₘ Pr g) ≫ (α_ Y V V).hom ≫ (Y ◁ m) → Δ = Δ')
    {t : 𝟙_ C ⟶ Y} (τ : Γ → (𝟙_ C ⟶ Y))
    (bridge : stR t V ≫ c = ∑ a, Pr a ≫ stL (τ a) V) (b g : Γ) :
    Pr b ≫ stR (τ g) V ≫ c = Pr b ≫ stL (τ (b * g)) V := by
  apply cancel g
  -- the right side through the product
  have K2 : ((Pr b ≫ stL (τ (b * g)) V) ⊗ₘ Pr g) ≫ (α_ Y V V).hom ≫ (Y ◁ m) =
      (Pr b ⊗ₘ Pr g) ≫ m ≫ stL (τ (b * g)) V := by
    rw [← Category.comp_id (Pr g), ← tensorHom_comp_tensorHom, tensorHom_id, Category.comp_id,
      Category.assoc, ← Category.assoc (stL _ V ▷ V), stL_tensor, ← stL_natural]
  -- the passage of the product of a grade-`b` and a grade-`g` vector
  have hsum : (Pr b ⊗ₘ Pr g) ≫ m ≫ (∑ a, Pr a ≫ stL (τ a) V) =
      (Pr b ⊗ₘ Pr g) ≫ m ≫ stL (τ (b * g)) V := by
    rw [Preadditive.comp_sum, Preadditive.comp_sum, Finset.sum_eq_single (b * g)]
    · rw [← Category.assoc m, ← Category.assoc, ← Category.assoc, Category.assoc (Pr b ⊗ₘ Pr g),
        fusion, ite_eq_left rfl]
      simp only [Category.assoc]
    · intro a _ ha
      rw [← Category.assoc m, ← Category.assoc, ← Category.assoc, Category.assoc (Pr b ⊗ₘ Pr g),
        fusion, ite_eq_right ha, Limits.zero_comp]
    · simp
  have K1 : ((Pr b ≫ stR (τ g) V ≫ c) ⊗ₘ Pr g) ≫ (α_ Y V V).hom ≫ (Y ◁ m) =
      (Pr b ⊗ₘ Pr g) ≫ m ≫ stL (τ (b * g)) V := by
    rw [← hsum, ← bridge, ← Category.assoc m, stR_natural, Category.assoc, copyNat,
      ← Category.assoc (stR t (V ⊗ V)), stR_tensor, ← MonoidalCategory.whiskerLeft_comp_assoc,
      bridge, whiskerLeft_sum, Preadditive.sum_comp, Preadditive.comp_sum,
      Finset.sum_eq_single g]
    · rw [MonoidalCategory.whiskerLeft_comp, ← Category.assoc (Pr b ⊗ₘ Pr g),
        show V ◁ Pr g = 𝟙 V ⊗ₘ Pr g from (id_tensorHom _ _).symm, tensorHom_comp_tensorHom_assoc,
        Category.comp_id, hmul, ite_eq_left rfl, Category.assoc, ← Category.assoc (V ◁ stL _ V),
        stL_whiskerLeft, ← comp_whiskerRight_assoc, ← Category.assoc (Pr b ⊗ₘ Pr g),
        ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
    · intro a _ ha
      rw [MonoidalCategory.whiskerLeft_comp, ← Category.assoc (Pr b ⊗ₘ Pr g),
        show V ◁ Pr a = 𝟙 V ⊗ₘ Pr a from (id_tensorHom _ _).symm, tensorHom_comp_tensorHom_assoc,
        Category.comp_id, hmul, ite_eq_right (Ne.symm ha), MonoidalPreadditive.tensor_zero,
        Limits.zero_comp, Limits.zero_comp]
    · simp
  rw [K1, K2]

/-- **Cancellation of a grade by the product** (the step of the grade shift with the state `e_g`):
if `e : 1 → V ⊗ V` has its first factor in `V_g` and `m e = η` for the unit `η` of `m`, then the
product with `V_g` on the right is injective. -/
theorem cancel_of_unit {T : C} (g : Γ) (η : 𝟙_ C ⟶ V)
    (unitR : (ρ_ V).inv ≫ (V ◁ η) ≫ m = 𝟙 V)
    (assoc : (α_ V V V).inv ≫ (m ▷ V) ≫ m = (V ◁ m) ≫ m)
    (eg : 𝟙_ C ⟶ V ⊗ V) (heg₁ : eg ≫ (Pr g ▷ V) = eg) (heg₂ : eg ≫ m = η)
    (Δ Δ' : T ⟶ Y ⊗ V)
    (h : (Δ ⊗ₘ Pr g) ≫ (α_ Y V V).hom ≫ (Y ◁ m) = (Δ' ⊗ₘ Pr g) ≫ (α_ Y V V).hom ≫ (Y ◁ m)) :
    Δ = Δ' := by
  have inner : (ρ_ V).inv ≫ (V ◁ eg) ≫ (α_ V V V).inv ≫ ((V ◁ Pr g) ▷ V) ≫ (m ▷ V) ≫ m = 𝟙 V := by
    rw [← associator_inv_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, heg₁,
      assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, heg₂, unitR]
  have br : (ρ_ (Y ⊗ V)).inv ≫ ((Y ⊗ V) ◁ eg) ≫ (α_ (Y ⊗ V) V V).inv ≫ (((Y ⊗ V) ◁ Pr g) ▷ V) ≫
      ((α_ Y V V).hom ▷ V) ≫ ((Y ◁ m) ▷ V) ≫ (α_ Y V V).hom ≫ (Y ◁ m) =
      Y ◁ ((ρ_ V).inv ≫ (V ◁ eg) ≫ (α_ V V V).inv ≫ ((V ◁ Pr g) ▷ V) ≫ (m ▷ V) ≫ m) := by
    monoidal
  have key : ∀ D : T ⟶ Y ⊗ V, (ρ_ T).inv ≫ (T ◁ eg) ≫ (α_ T V V).inv ≫
      (((D ⊗ₘ Pr g) ≫ (α_ Y V V).hom ≫ (Y ◁ m)) ▷ V) ≫ (α_ Y V V).hom ≫ (Y ◁ m) = D := by
    intro D
    rw [comp_whiskerRight, comp_whiskerRight, tensorHom_def, comp_whiskerRight]
    simp only [Category.assoc]
    rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
      ← rightUnitor_inv_naturality_assoc]
    rw [br, inner, MonoidalCategory.whiskerLeft_id, Category.comp_id]
  rw [← key Δ, ← key Δ', h]

/-- **The grade-one state is the state** (`t_0 = t`): the unit flip of the strand and
`P_a η = [a = 1] η` read the decomposition of the passage at the unit. -/
theorem tau_one (η : 𝟙_ C ⟶ V) (ε : V ⟶ 𝟙_ C) (hηε : η ≫ ε = 𝟙 _)
    (hηP : ∀ a, η ≫ Pr a = if a = 1 then η else 0) {t : 𝟙_ C ⟶ Y} (τ : Γ → (𝟙_ C ⟶ Y))
    (flip : η ≫ stR t V ≫ c = η ≫ stL t V)
    (bridge : stR t V ≫ c = ∑ a, Pr a ≫ stL (τ a) V) : τ 1 = t := by
  have h1 : η ≫ stL (τ 1) V = η ≫ stL t V := by
    rw [← flip, bridge, Preadditive.comp_sum, Finset.sum_eq_single 1]
    · rw [← Category.assoc, hηP, ite_eq_left rfl]
    · intro a _ ha
      rw [← Category.assoc, hηP, ite_eq_right ha, Limits.zero_comp]
    · simp
  have read : ∀ s : 𝟙_ C ⟶ Y, η ≫ stL s V ≫ (Y ◁ ε) ≫ (ρ_ Y).hom = s := by
    intro s
    rw [← stL_natural_assoc, ← Category.assoc η ε, hηε, Category.id_comp, stL_unit]
  rw [← read (τ 1), ← read t, ← Category.assoc η (stL _ V), h1, Category.assoc]

end Letter

end SymPlGH.Evaluation.Ordinary.ZeroGrade
