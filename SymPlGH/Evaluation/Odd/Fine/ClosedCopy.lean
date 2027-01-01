module

public import SymPlGH.Evaluation.Structural.FusionTableCore
public import SymPlGH.Core.ProjectiveFrame
public import SymPlGH.Evaluation.Structural.CodedPoints

/-!
# Pointwise powers of closed reads through a copy of the points (Lemmas 13.19 and 15.16)

Lemma 15.16 (the pointwise powers of `U`, formed with the code COPY and the code exchanges, are images of actual
tensors at one fixed boundary, so they lie on finitely many rays) and Lemma 13.19 (actual morphisms formed from
the natural coupons, merges and adjoints have finite type at each fixed boundary), in any `ℂ`-linear monoidal
category with a dagger and a positive read of the closed arrows; no braiding is used.

A family of closed arrows `P_w ≫ T` (points `P_w : 1 → X` followed by one arrow `T : X → 1` of a class)
whose values are scalars, together with an arrow `cp : X → X ⊗ X` copying every point
(`P_w cp = P_w ⊗ P_w`) and a class of closed arrows at `X` with finitely many rays, closed under
`f, g ↦ cp (f ⊗ g)`, has pointwise powers of its reads on finitely many rays
(`finitePowers_of_closedCopy`). The copies of tensors of points are assembled from copies of the
factors and an exchange of the middle factors that exchanges points (`middleExchange`,
`tensorCopy_point`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Symmetric

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

omit [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- Two closed arrows compose as their tensor. -/
alias closed_comp_eq_tensor := SymPlGH.Evaluation.Symmetric.comp_eq_tensor

/-- **A class of closed arrows at an object with a copy of its points** (for Lemma 17.15). -/
structure ClosedCopy (X : C) (κ : Type*) where
  P : κ → (𝟙_ C ⟶ X)
  mem : (X ⟶ 𝟙_ C) → Prop
  cp : X ⟶ X ⊗ X
  cp_point : ∀ w, P w ≫ cp = (λ_ (𝟙_ C)).inv ≫ (P w ⊗ₘ P w)
  power_mem : ∀ {f g : X ⟶ 𝟙_ C}, mem f → mem g → mem (cp ≫ (f ⊗ₘ g) ≫ (λ_ (𝟙_ C)).hom)
  finite : (projectiveRay ℂ '' {f : X ⟶ 𝟙_ C | mem f}).Finite

section Points

omit [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- The tensor of two points. -/
def ptensor {A B : C} (p : 𝟙_ C ⟶ A) (q : 𝟙_ C ⟶ B) : 𝟙_ C ⟶ A ⊗ B := (λ_ (𝟙_ C)).inv ≫ (p ⊗ₘ q)

/-- The tensor of two states followed by `f ⊗ g` is the tensor of the composite states. -/
theorem ptensor_comp {A B A' B' : C} (p : 𝟙_ C ⟶ A) (q : 𝟙_ C ⟶ B) (f : A ⟶ A') (g : B ⟶ B') :
    ptensor p q ≫ (f ⊗ₘ g) = ptensor (p ≫ f) (q ≫ g) := by
  simp [ptensor, tensorHom_comp_tensorHom]

/-- The tensor of two states followed by a left whiskering is the tensor of the composite states. -/
theorem ptensor_whiskerLeft {A B B' : C} (p : 𝟙_ C ⟶ A) (q : 𝟙_ C ⟶ B) (g : B ⟶ B') :
    ptensor p q ≫ (A ◁ g) = ptensor p (q ≫ g) := by
  rw [← id_tensorHom, ptensor_comp, Category.comp_id]

/-- The tensor of two states followed by a right whiskering is the tensor of the composite states. -/
theorem ptensor_whiskerRight {A A' B : C} (p : 𝟙_ C ⟶ A) (q : 𝟙_ C ⟶ B) (f : A ⟶ A') :
    ptensor p q ≫ (f ▷ B) = ptensor (p ≫ f) q := by
  rw [← tensorHom_id, ptensor_comp, Category.comp_id]

/-- The associator on a tensor of points. -/
theorem ptensor_assoc {A B E : C} (p : 𝟙_ C ⟶ A) (q : 𝟙_ C ⟶ B) (r : 𝟙_ C ⟶ E) :
    ptensor (ptensor p q) r ≫ (α_ A B E).hom = ptensor p (ptensor q r) := by
  have e1 : ((λ_ (𝟙_ C)).inv ≫ (p ⊗ₘ q)) ⊗ₘ r = ((λ_ (𝟙_ C)).inv ▷ 𝟙_ C) ≫ ((p ⊗ₘ q) ⊗ₘ r) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  have e2 : p ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (q ⊗ₘ r)) = (𝟙_ C ◁ (λ_ (𝟙_ C)).inv) ≫ (p ⊗ₘ (q ⊗ₘ r)) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  have e3 : (λ_ (𝟙_ C)).inv ≫ ((λ_ (𝟙_ C)).inv ▷ 𝟙_ C) ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom =
      (λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ (λ_ (𝟙_ C)).inv) := by
    monoidal
  unfold ptensor
  rw [e1, e2]
  simp only [Category.assoc]
  rw [associator_naturality, ← Category.assoc ((λ_ (𝟙_ C)).inv ▷ 𝟙_ C), ← Category.assoc, e3,
    Category.assoc]

/-- Tensors of states are associative. -/
theorem ptensor_assoc_inv {A B E : C} (p : 𝟙_ C ⟶ A) (q : 𝟙_ C ⟶ B) (r : 𝟙_ C ⟶ E) :
    ptensor p (ptensor q r) ≫ (α_ A B E).inv = ptensor (ptensor p q) r := by
  rw [← ptensor_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The exchange of the middle factors through `s : B ⊗ A' → A' ⊗ B`. -/
def midExchange {A B A' B' : C} (s : B ⊗ A' ⟶ A' ⊗ B) : (A ⊗ B) ⊗ (A' ⊗ B') ⟶ (A ⊗ A') ⊗ (B ⊗ B') :=
  (α_ A B (A' ⊗ B')).hom ≫ (A ◁ ((α_ B A' B').inv ≫ (s ▷ B') ≫ (α_ A' B B').hom)) ≫
    (α_ A A' (B ⊗ B')).inv

/-- The middle exchange of four states is the regrouped tensor when the middle pair commutes. -/
theorem midExchange_point {A B A' B' : C} (s : B ⊗ A' ⟶ A' ⊗ B) (p : 𝟙_ C ⟶ A) (q : 𝟙_ C ⟶ B)
    (p' : 𝟙_ C ⟶ A') (q' : 𝟙_ C ⟶ B') (hs : ptensor q p' ≫ s = ptensor p' q) :
    ptensor (ptensor p q) (ptensor p' q') ≫ midExchange s = ptensor (ptensor p p') (ptensor q q') := by
  unfold midExchange
  rw [← Category.assoc, ptensor_assoc, ← Category.assoc, ptensor_whiskerLeft,
    ← Category.assoc (ptensor q (ptensor p' q')), ptensor_assoc_inv, ← Category.assoc (ptensor _ q'),
    ptensor_whiskerRight, hs, ptensor_assoc, ptensor_assoc_inv]

end Points

section Insert

omit [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- A point inserted on the left of a vector. -/
theorem insert_point {K X : C} (p : 𝟙_ C ⟶ K) (x : 𝟙_ C ⟶ X) :
    x ≫ (λ_ X).inv ≫ (p ▷ X) = ptensor p x := by
  unfold ptensor
  rw [MonoidalCategory.tensorHom_def', ← Category.assoc ((λ_ (𝟙_ C)).inv),
    ← leftUnitor_inv_naturality, Category.assoc]

end Insert

namespace ClosedCopy

variable {X : C} {κ : Type*} (Q : ClosedCopy X κ)

/-- The powers of a closed arrow through the copy. -/
def power (T : X ⟶ 𝟙_ C) : ℕ → (X ⟶ 𝟙_ C)
  | 0 => T
  | n + 1 => Q.cp ≫ (power T n ⊗ₘ T) ≫ (λ_ (𝟙_ C)).hom

/-- Pointwise powers of a coded read are coded. -/
theorem power_mem' (T : X ⟶ 𝟙_ C) (hT : Q.mem T) : ∀ n, Q.mem (Q.power T n)
  | 0 => hT
  | n + 1 => Q.power_mem (power_mem' T hT n) hT

/-- If a closed read is a scalar, the read of its pointwise power is the power of the scalar. -/
theorem read_power (R : PositiveRead D) (T : X ⟶ 𝟙_ C) (w : κ)
    (scalar : Q.P w ≫ T = R.read (Q.P w ≫ T) • 𝟙 (𝟙_ C)) :
    ∀ n, R.read (Q.P w ≫ Q.power T n) = (R.read (Q.P w ≫ T)) ^ (n + 1)
  | 0 => by rw [pow_one]; rfl
  | n + 1 => by
    have e : Q.P w ≫ Q.power T (n + 1) = (Q.P w ≫ Q.power T n) ≫ (Q.P w ≫ T) := by
      change Q.P w ≫ Q.cp ≫ _ = _
      rw [← Category.assoc, Q.cp_point, closed_comp_eq_tensor, Category.assoc,
        ← Category.assoc (_ ⊗ₘ _), tensorHom_comp_tensorHom]
    have ih := read_power R T w scalar n
    rw [e]
    generalize R.read (Q.P w ≫ T) = c at scalar ih ⊢
    rw [scalar, Linear.comp_smul, Category.comp_id, map_smul, smul_eq_mul, ih]
    ring

/-- **The pointwise powers of the reads of a closed coded family have finitely many rays.** -/
theorem finitePowers (R : PositiveRead D) (T : X ⟶ 𝟙_ C) (hT : Q.mem T) {ι : Type*} (σ : ι → κ)
    (scalar : ∀ i, Q.P (σ i) ≫ T = R.read (Q.P (σ i) ≫ T) • 𝟙 (𝟙_ C)) :
    (projectiveRay ℂ '' Set.range (fun n : ℕ =>
      (fun i => R.read (Q.P (σ i) ≫ T)) ^ (n + 1))).Finite := by
  let Λ : (X ⟶ 𝟙_ C) →ₗ[ℂ] (ι → ℂ) :=
    { toFun := fun f i => R.read (Q.P (σ i) ≫ f)
      map_add' := fun f g => by funext i; simp [Preadditive.comp_add, map_add]
      map_smul' := fun c f => by funext i; simp [Linear.comp_smul, map_smul] }
  apply (finite_projectiveRay_image ℂ Λ _ Q.finite).subset
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  refine ⟨Λ (Q.power T n), ⟨Q.power T n, Q.power_mem' T hT n, rfl⟩, ?_⟩
  congr 1
  funext i
  change R.read (Q.P (σ i) ≫ Q.power T n) = (R.read (Q.P (σ i) ≫ T)) ^ (n + 1)
  rw [Q.read_power R T (σ i) (scalar i) n]

end ClosedCopy

end SymPlGH.Evaluation.Odd.Fine
