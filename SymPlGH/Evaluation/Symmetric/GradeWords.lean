module

public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import SymPlGH.Decision.Spaces.Diagram
public import SymPlGH.Literature.CompactOpeningDaggerKaroubi

/-!
# Total-grade projectors of words

See Section 17.

In a preadditive monoidal category, let `w W` be objects indexed by words of one letter, with
comparison isomorphisms `w (A B) ≅ w A ⊗ w B` and `w ∅ ≅ 𝟙`. For orthogonal idempotents `P_a`
on the letter object resolving its identity, indexed by a finite commutative group, the total-grade
projectors of a word are defined recursively. They are orthogonal idempotents resolving the
identity, natural for the associators and unitors read through the comparisons and for tensor
products of maps natural for them, and self-adjoint for a monoidal dagger making the comparisons
unitary.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]
variable {Γ : Type} [CommGroup Γ] [Fintype Γ] [DecidableEq Γ]
variable {w : Word Unit → C} (e : ∀ A B : Word Unit, w (.tensor A B) ≅ w A ⊗ w B)
  (e₀ : w .empty ≅ 𝟙_ C) (P : Γ → (w (.letter ()) ⟶ w (.letter ())))

/-- **The total-grade projectors of a word.** -/
def totalGrade : (W : Word Unit) → Γ → (w W ⟶ w W)
  | .empty, a => if a = 1 then 𝟙 _ else 0
  | .letter (), a => P a
  | .tensor A B, a => (e A B).hom ≫
      (∑ b, totalGrade A b ⊗ₘ totalGrade B (b⁻¹ * a)) ≫ (e A B).inv

omit [MonoidalPreadditive C] in
/-- The total-grade projector of a tensor word is the sum of the products of the projectors of the
    two words. -/
theorem totalGrade_tensor (A B : Word Unit) (a : Γ) :
    totalGrade e P (.tensor A B) a =
      (e A B).hom ≫ (∑ b, totalGrade e P A b ⊗ₘ totalGrade e P B (b⁻¹ * a)) ≫ (e A B).inv := rfl

omit [MonoidalPreadditive C] in
/-- The total-grade projector of the empty word is the identity in grade `1` and zero otherwise. -/
theorem totalGrade_empty (a : Γ) :
    totalGrade e P .empty a = if a = 1 then 𝟙 _ else 0 := rfl

variable (hidem : ∀ a, P a ≫ P a = P a) (horth : ∀ a b, a ≠ b → P a ≫ P b = 0)
  (htotal : ∑ a, P a = 𝟙 _)

include hidem horth in
/-- The total-grade projectors are orthogonal idempotents. -/
theorem totalGrade_comp : ∀ (W : Word Unit) (a b : Γ),
    totalGrade e P W a ≫ totalGrade e P W b = if a = b then totalGrade e P W a else 0
  | .empty, a, b => by
    rw [totalGrade_empty, totalGrade_empty]
    by_cases ha : a = 1 <;> by_cases hb : b = 1
    · subst ha; subst hb; simp
    · subst ha; simp [Ne.symm hb, hb]
    · subst hb; simp [ha]
    · simp [ha, hb]
  | .letter (), a, b => by
    change P a ≫ P b = if a = b then P a else 0
    by_cases h : a = b
    · subst h; rw [hidem, ite_eq_left rfl]
    · rw [horth a b h, ite_eq_right h]
  | .tensor A B, a, b => by
    have hA := totalGrade_comp A
    have hB := totalGrade_comp B
    rw [totalGrade_tensor, totalGrade_tensor]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc (∑ c, _), Preadditive.sum_comp]
    simp only [Preadditive.comp_sum, tensorHom_comp_tensorHom, hA, hB]
    have inner (c : Γ) : (∑ x, (if c = x then totalGrade e P A c else 0) ⊗ₘ
        (if c⁻¹ * a = x⁻¹ * b then totalGrade e P B (c⁻¹ * a) else 0)) =
        if a = b then totalGrade e P A c ⊗ₘ totalGrade e P B (c⁻¹ * a) else 0 := by
      rw [Finset.sum_eq_single c]
      · by_cases h : a = b
        · subst h; simp
        · have h' : ¬ c⁻¹ * a = c⁻¹ * b := fun q => h (mul_left_cancel q)
          simp [h, h']
      · intro x _ hx
        rw [ite_eq_right (Ne.symm hx), MonoidalPreadditive.zero_tensor]
      · simp
    simp only [inner]
    by_cases h : a = b
    · simp only [h, ite_true]
    · simp [h]

include htotal in
/-- The total-grade projectors resolve the identity. -/
theorem totalGrade_sum : ∀ W : Word Unit, ∑ a, totalGrade e P W a = 𝟙 _
  | .empty => by
    simp [totalGrade_empty]
  | .letter () => htotal
  | .tensor A B => by
    have hA := totalGrade_sum A
    have hB := totalGrade_sum B
    simp only [totalGrade_tensor]
    rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, Finset.sum_comm]
    have inner (b : Γ) : ∑ a, totalGrade e P A b ⊗ₘ totalGrade e P B (b⁻¹ * a) =
        totalGrade e P A b ⊗ₘ 𝟙 _ := by
      rw [← tensor_sum, ← hB]
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
      exact Fintype.sum_equiv (Equiv.mulLeft b⁻¹) _ _ (fun _ => rfl)
    simp only [inner, ← sum_tensor, hA, id_tensorHom_id, Category.id_comp, Iso.hom_inv_id]

/-- A map between words commutes with the total-grade projectors. -/
def GradeNatural {A B : Word Unit} (f : w A ⟶ w B) : Prop :=
  ∀ a, f ≫ totalGrade e P B a = totalGrade e P A a ≫ f

omit [MonoidalPreadditive C] in
/-- Identities are natural for the grades. -/
theorem gradeNatural_id (A : Word Unit) : GradeNatural e P (𝟙 (w A)) := fun a => by simp

omit [MonoidalPreadditive C] in
/-- Maps natural for the grades compose. -/
theorem gradeNatural_comp {A B D : Word Unit} {f : w A ⟶ w B} {g : w B ⟶ w D}
    (hf : GradeNatural e P f) (hg : GradeNatural e P g) : GradeNatural e P (f ≫ g) := fun a => by
  rw [Category.assoc, hg a, ← Category.assoc, hf a, Category.assoc]

omit [MonoidalPreadditive C] in
/-- Maps natural for the grades are closed under sums. -/
theorem gradeNatural_add {A B : Word Unit} {f g : w A ⟶ w B}
    (hf : GradeNatural e P f) (hg : GradeNatural e P g) : GradeNatural e P (f + g) := fun a => by
  rw [Preadditive.add_comp, Preadditive.comp_add, hf a, hg a]

omit [MonoidalPreadditive C] in
/-- The zero map is natural for the grades. -/
theorem gradeNatural_zero (A B : Word Unit) : GradeNatural e P (0 : w A ⟶ w B) :=
  fun a => by rw [Limits.zero_comp, Limits.comp_zero]

omit [MonoidalPreadditive C] in
/-- The tensor product of grade-natural maps, read through the comparisons, is grade-natural. -/
theorem gradeNatural_tensor {A B A' B' : Word Unit} {f : w A ⟶ w B} {g : w A' ⟶ w B'}
    (hf : GradeNatural e P f) (hg : GradeNatural e P g) :
    GradeNatural e P ((e A A').hom ≫ (f ⊗ₘ g) ≫ (e B B').inv) := fun a => by
  have key : (f ⊗ₘ g) ≫ (∑ b, totalGrade e P B b ⊗ₘ totalGrade e P B' (b⁻¹ * a)) =
      (∑ b, totalGrade e P A b ⊗ₘ totalGrade e P A' (b⁻¹ * a)) ≫ (f ⊗ₘ g) := by
    rw [Preadditive.comp_sum, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hf, hg]
  rw [totalGrade_tensor, totalGrade_tensor]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% key]

/-- The total grades are natural for the associator read through the comparisons. -/
theorem gradeNatural_assoc (A B D : Word Unit) :
    GradeNatural e P ((e (.tensor A B) D).hom ≫ ((e A B).hom ▷ w D) ≫
      (α_ (w A) (w B) (w D)).hom ≫ (w A ◁ (e B D).inv) ≫ (e A (.tensor B D)).inv) := fun a => by
  have core : (α_ (w A) (w B) (w D)).hom ≫
      (∑ b, totalGrade e P A b ⊗ₘ
        (∑ c, totalGrade e P B c ⊗ₘ totalGrade e P D (c⁻¹ * (b⁻¹ * a)))) =
      (∑ d, (∑ c, totalGrade e P A c ⊗ₘ totalGrade e P B (c⁻¹ * d)) ⊗ₘ
        totalGrade e P D (d⁻¹ * a)) ≫ (α_ (w A) (w B) (w D)).hom := by
    simp only [tensor_sum, sum_tensor, Preadditive.comp_sum, Preadditive.sum_comp,
      associator_naturality]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    exact Fintype.sum_equiv (Equiv.mulLeft c) _ _ (fun b => by
      simp only [Equiv.coe_mulLeft, mul_inv_rev, inv_mul_cancel_left, mul_assoc])
  have left (X : w A ⟶ w A) (T : w B ⊗ w D ⟶ w B ⊗ w D) :
      (w A ◁ (e B D).inv) ≫ (X ⊗ₘ ((e B D).hom ≫ T ≫ (e B D).inv)) =
        (X ⊗ₘ T) ≫ (w A ◁ (e B D).inv) := by
    simp only [← id_tensorHom, tensorHom_comp_tensorHom, Iso.inv_hom_id_assoc, Category.id_comp,
      Category.comp_id]
  have right (U : w A ⊗ w B ⟶ w A ⊗ w B) (Z : w D ⟶ w D) :
      (((e A B).hom ≫ U ≫ (e A B).inv) ⊗ₘ Z) ≫ ((e A B).hom ▷ w D) =
        ((e A B).hom ▷ w D) ≫ (U ⊗ₘ Z) := by
    simp only [← tensorHom_id, tensorHom_comp_tensorHom, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, Category.id_comp]
  have hL : (w A ◁ (e B D).inv) ≫ (∑ b, totalGrade e P A b ⊗ₘ ((e B D).hom ≫
      (∑ c, totalGrade e P B c ⊗ₘ totalGrade e P D (c⁻¹ * (b⁻¹ * a))) ≫ (e B D).inv)) =
      (∑ b, totalGrade e P A b ⊗ₘ
        (∑ c, totalGrade e P B c ⊗ₘ totalGrade e P D (c⁻¹ * (b⁻¹ * a)))) ≫ (w A ◁ (e B D).inv) := by
    rw [Preadditive.comp_sum, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun b _ => left _ _
  have hR : (∑ d, ((e A B).hom ≫ (∑ c, totalGrade e P A c ⊗ₘ totalGrade e P B (c⁻¹ * d)) ≫
      (e A B).inv) ⊗ₘ totalGrade e P D (d⁻¹ * a)) ≫ ((e A B).hom ▷ w D) =
      ((e A B).hom ▷ w D) ≫ (∑ d, (∑ c, totalGrade e P A c ⊗ₘ totalGrade e P B (c⁻¹ * d)) ⊗ₘ
        totalGrade e P D (d⁻¹ * a)) := by
    rw [Preadditive.comp_sum, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun d _ => right _ _
  simp only [totalGrade_tensor, Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% hL, reassoc_of% core, reassoc_of% hR]

/-- Summing the tensor of grade projectors with the empty word on the left gives the projector of
    the word. -/
theorem sum_empty_left (A : Word Unit) (a : Γ) :
    (∑ b, totalGrade e P .empty b ⊗ₘ totalGrade e P A (b⁻¹ * a)) = 𝟙 _ ⊗ₘ totalGrade e P A a := by
  rw [Finset.sum_eq_single 1]
  · rw [totalGrade_empty, ite_eq_left rfl, inv_one, one_mul]
  · intro b _ hb
    rw [totalGrade_empty, ite_eq_right hb, MonoidalPreadditive.zero_tensor]
  · simp

/-- Summing the tensor of grade projectors with the empty word on the right gives the projector of
    the word. -/
theorem sum_empty_right (A : Word Unit) (a : Γ) :
    (∑ b, totalGrade e P A b ⊗ₘ totalGrade e P .empty (b⁻¹ * a)) = totalGrade e P A a ⊗ₘ 𝟙 _ := by
  rw [Finset.sum_eq_single a]
  · rw [totalGrade_empty, inv_mul_cancel, ite_eq_left rfl]
  · intro b _ hb
    have : ¬ b⁻¹ * a = 1 := fun h => hb (inv_mul_eq_one.mp h)
    rw [totalGrade_empty, ite_eq_right this, MonoidalPreadditive.tensor_zero]
  · simp

/-- The total grades are natural for the left unitor read through the comparisons. -/
theorem gradeNatural_leftUnitor (A : Word Unit) :
    GradeNatural e P ((e .empty A).hom ≫ (e₀.hom ▷ w A) ≫ (λ_ (w A)).hom) := fun a => by
  rw [totalGrade_tensor, sum_empty_left]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [id_tensorHom, whisker_exchange_assoc, leftUnitor_naturality]

/-- The total grades are natural for the right unitor read through the comparisons. -/
theorem gradeNatural_rightUnitor (A : Word Unit) :
    GradeNatural e P ((e A .empty).hom ≫ (w A ◁ e₀.hom) ≫ (ρ_ (w A)).hom) := fun a => by
  rw [totalGrade_tensor, sum_empty_right]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [tensorHom_id, ← whisker_exchange_assoc, rightUnitor_naturality]

section Dagger

open SymPlGH.ComplexDagger

variable [Linear ℂ C] [MonoidalLinear ℂ C]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- Maps natural for the grades are closed under scalar multiples. -/
theorem gradeNatural_smul {A B : Word Unit} (c : ℂ) {f : w A ⟶ w B}
    (hf : GradeNatural e P f) : GradeNatural e P (c • f) := fun a => by
  rw [Linear.smul_comp, Linear.comp_smul, hf a]

variable (D : MonoidalDagger C) (hP : ∀ a, D.adjoint (P a) = P a)
  (he : ∀ A B, D.adjoint (e A B).hom = (e A B).inv)

include hP he in
omit [MonoidalLinear ℂ C] [MonoidalPreadditive C] in
/-- The total-grade projectors are self-adjoint. -/
theorem totalGrade_adjoint : ∀ (W : Word Unit) (a : Γ),
    D.adjoint (totalGrade e P W a) = totalGrade e P W a
  | .empty, a => by
    rw [totalGrade_empty]
    split_ifs
    · exact D.adjoint_id _
    · exact map_zero D.adjoint
  | .letter (), a => hP a
  | .tensor A B, a => by
    have he' : D.adjoint (e A B).inv = (e A B).hom := by
      rw [← he, D.adjoint_adjoint]
    rw [totalGrade_tensor, D.adjoint_comp, D.adjoint_comp, he, he', map_sum, Category.assoc]
    congr 2
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [DaggerKaroubi.adjoint_tensor, totalGrade_adjoint A, totalGrade_adjoint B]

include hP he in
omit [MonoidalLinear ℂ C] [MonoidalPreadditive C] in
/-- The adjoint of a grade-natural map is grade-natural. -/
theorem gradeNatural_adjoint {A B : Word Unit} {f : w A ⟶ w B}
    (hf : GradeNatural e P f) : GradeNatural e P (D.adjoint f) := fun a => by
  have h := congrArg D.adjoint (hf a)
  rw [D.adjoint_comp, D.adjoint_comp, totalGrade_adjoint e P D hP he,
    totalGrade_adjoint e P D hP he] at h
  exact h.symm

end Dagger

end SymPlGH.Evaluation.Symmetric
