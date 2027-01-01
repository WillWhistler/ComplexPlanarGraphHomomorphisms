module

public import SymPlGH.Evaluation.Structural.FusionTableCore

/-!
# Point-conditioned closed diagrams have finite type

Section 17, in any braided linear monoidal category with a read of the
closed arrows. A *point library* is an object `A` (the code) with points `q_a : 1 → A`, a class of
arrows closed under composition, whiskering, the structural isomorphisms, the braiding and
scalars, a copy `A → A ⊗ A` in the class that copies every point, and finitely many rays of
closed arrows of the class at every boundary.

A family of arrows indexed by the labels of a shape of points is *coded* when it is the tensor of
the points at the labels, placed on the left, followed by one fixed arrow of the class (`Coded`).
Coded families are closed under composition, both whiskerings (the left one through the braiding,
which passes points literally) and scalars. The tensor of the points at a tuple of labels is
copied by one fixed arrow of the class (`tagCopy_point`), so the pointwise powers of the read of a
closed coded family are the reads of one sequence of arrows of the class at a fixed boundary, and
they have finitely many rays (`finitePowers_of_coded`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory

/-- The shapes of tuples of points. -/
inductive TagShape
  | leaf
  | point
  | node (s t : TagShape)

/-- The labels of a shape. -/
@[reducible] def TagShape.Lab (P : Type) : TagShape → Type
  | leaf => Unit
  | point => P
  | node s t => TagShape.Lab P s × TagShape.Lab P t

variable (C : Type*) [Category C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]
  [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- **A point library with finite type** (for Lemma 17.15). -/
structure PointLibrary where
  A : C
  Point : Type
  q : Point → (𝟙_ C ⟶ A)
  mem : ∀ {X Y : C}, (X ⟶ Y) → Prop
  comp : ∀ {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}, mem f → mem g → mem (f ≫ g)
  whiskerLeft : ∀ (W : C) {X Y : C} {f : X ⟶ Y}, mem f → mem (W ◁ f)
  whiskerRight : ∀ {X Y : C} {f : X ⟶ Y}, mem f → ∀ W : C, mem (f ▷ W)
  smul : ∀ {X Y : C} (c : ℂ) {f : X ⟶ Y}, mem f → mem (c • f)
  associator_hom : ∀ X Y Z : C, mem (α_ X Y Z).hom
  associator_inv : ∀ X Y Z : C, mem (α_ X Y Z).inv
  leftUnitor_hom : ∀ X : C, mem (λ_ X).hom
  leftUnitor_inv : ∀ X : C, mem (λ_ X).inv
  rightUnitor_inv : ∀ X : C, mem (ρ_ X).inv
  braiding : ∀ X Y : C, mem (β_ X Y).hom
  copy : A ⟶ A ⊗ A
  copy_mem : mem copy
  copy_point : ∀ a, q a ≫ copy = (λ_ (𝟙_ C)).inv ≫ (q a ⊗ₘ q a)
  finite : ∀ X : C, (projectiveRay ℂ '' {f : X ⟶ 𝟙_ C | mem f}).Finite

variable {C} (L : PointLibrary C)

namespace PointLibrary

/-- Library maps are closed under tensor products. -/
theorem tensorHom {X Y X' Y' : C} {f : X ⟶ Y} {g : X' ⟶ Y'} (hf : L.mem f) (hg : L.mem g) :
    L.mem (f ⊗ₘ g) := by
  rw [MonoidalCategory.tensorHom_def]
  exact L.comp (L.whiskerRight hf _) (L.whiskerLeft _ hg)

/-- The tensor interchange maps are library maps. -/
theorem tensorμ_mem (X₁ X₂ Y₁ Y₂ : C) : L.mem (tensorμ X₁ X₂ Y₁ Y₂) := by
  unfold CategoryTheory.MonoidalCategory.tensorμ
  exact L.comp (L.associator_hom _ _ _) (L.comp (L.whiskerLeft _ (L.associator_inv _ _ _))
    (L.comp (L.whiskerLeft _ (L.whiskerRight (L.braiding _ _) _))
      (L.comp (L.whiskerLeft _ (L.associator_hom _ _ _)) (L.associator_inv _ _ _))))

/-- The object of a shape. -/
@[reducible] def obj : TagShape → C
  | .leaf => 𝟙_ C
  | .point => L.A
  | .node s t => obj s ⊗ obj t

/-- The points at a tuple of labels. -/
def tagPoint : (s : TagShape) → s.Lab L.Point → (𝟙_ C ⟶ L.obj s)
  | .leaf, _ => 𝟙 _
  | .point, a => L.q a
  | .node s t, w => (λ_ (𝟙_ C)).inv ≫ (tagPoint s w.1 ⊗ₘ tagPoint t w.2)

/-- **A coded family**: the points at the labels on the left, then one arrow of the class. -/
def Coded (s : TagShape) {X Y : C} (F : s.Lab L.Point → (X ⟶ Y)) : Prop :=
  ∃ T : L.obj s ⊗ X ⟶ Y, L.mem T ∧ ∀ w, F w = (λ_ X).inv ≫ (L.tagPoint s w ▷ X) ≫ T

/-- A constant library map is coded by the leaf shape. -/
theorem coded_const {X Y : C} (f : X ⟶ Y) (hf : L.mem f) : L.Coded .leaf (fun _ => f) := by
  refine ⟨(λ_ X).hom ≫ f, L.comp (L.leftUnitor_hom X) hf, fun w => ?_⟩
  change f = (λ_ X).inv ≫ (𝟙 _ ▷ X) ≫ _
  rw [id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc]

/-- A library map applied to the points is coded by the point shape. -/
theorem coded_point {X Y : C} (R : L.A ⊗ X ⟶ Y) (hR : L.mem R) :
    L.Coded .point (fun a => (λ_ X).inv ≫ (L.q a ▷ X) ≫ R) :=
  ⟨R, hR, fun _ => rfl⟩

/-- Coded families are closed under scalar multiples. -/
theorem coded_smul (s : TagShape) {X Y : C} {F : s.Lab L.Point → (X ⟶ Y)} (c : ℂ)
    (h : L.Coded s F) : L.Coded s (fun w => c • F w) := by
  obtain ⟨T, hT, hF⟩ := h
  refine ⟨c • T, L.smul c hT, fun w => ?_⟩
  dsimp only
  rw [hF w, Linear.comp_smul, Linear.comp_smul]

/-- Coded families are closed under right whiskering. -/
theorem coded_whiskerRight (s : TagShape) {X Y : C} {F : s.Lab L.Point → (X ⟶ Y)} (Z : C)
    (h : L.Coded s F) : L.Coded s (fun w => F w ▷ Z) := by
  obtain ⟨T, hT, hF⟩ := h
  refine ⟨(α_ _ _ _).inv ≫ T ▷ Z, L.comp (L.associator_inv _ _ _) (L.whiskerRight hT Z), fun w => ?_⟩
  dsimp only
  rw [hF w, comp_whiskerRight, comp_whiskerRight]
  simp only [← Category.assoc]
  congr 1
  monoidal

/-- A point on the left passes an object by the braiding. -/
theorem whiskerLeft_point {B : C} (p : 𝟙_ C ⟶ B) (Z X : C) :
    Z ◁ ((λ_ X).inv ≫ p ▷ X) =
      (λ_ (Z ⊗ X)).inv ≫ p ▷ (Z ⊗ X) ≫ (α_ B Z X).inv ≫ (β_ B Z).hom ▷ X ≫ (α_ Z B X).hom := by
  have hb : p ▷ Z ≫ (β_ B Z).hom = (λ_ Z).hom ≫ (ρ_ Z).inv ≫ Z ◁ p := by
    rw [BraidedCategory.braiding_naturality_left, braiding_tensorUnit_left, Category.assoc]
  have e : p ▷ (Z ⊗ X) ≫ (α_ B Z X).inv ≫ (β_ B Z).hom ▷ X =
      (α_ _ Z X).inv ≫ ((λ_ Z).hom ≫ (ρ_ Z).inv ≫ Z ◁ p) ▷ X := by
    rw [← hb, comp_whiskerRight, associator_inv_naturality_left_assoc]
  rw [reassoc_of% e]
  monoidal

/-- Coded families are closed under left whiskering. -/
theorem coded_whiskerLeft (s : TagShape) {X Y : C} {F : s.Lab L.Point → (X ⟶ Y)} (Z : C)
    (h : L.Coded s F) : L.Coded s (fun w => Z ◁ F w) := by
  obtain ⟨T, hT, hF⟩ := h
  refine ⟨(α_ _ _ _).inv ≫ (β_ _ _).hom ▷ X ≫ (α_ _ _ _).hom ≫ Z ◁ T,
    L.comp (L.associator_inv _ _ _) (L.comp (L.whiskerRight (L.braiding _ _) _)
      (L.comp (L.associator_hom _ _ _) (L.whiskerLeft _ hT))), fun w => ?_⟩
  dsimp only
  rw [hF w, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
    ← Category.assoc (Z ◁ (λ_ X).inv), ← MonoidalCategory.whiskerLeft_comp, whiskerLeft_point]
  simp only [Category.assoc]

/-- Coded families compose, with the combined shape. -/
theorem coded_comp (s₁ s₂ : TagShape) {X Y W : C}
    {F : s₁.Lab L.Point → (X ⟶ Y)} {G : s₂.Lab L.Point → (Y ⟶ W)}
    (hF : L.Coded s₁ F) (hG : L.Coded s₂ G) :
    L.Coded (.node s₂ s₁) (fun w => F w.2 ≫ G w.1) := by
  obtain ⟨T₁, h₁, e₁⟩ := hF
  obtain ⟨T₂, h₂, e₂⟩ := hG
  refine ⟨(α_ _ _ _).hom ≫ (L.obj s₂ ◁ T₁) ≫ T₂,
    L.comp (L.associator_hom _ _ _) (L.comp (L.whiskerLeft _ h₁) h₂), fun w => ?_⟩
  dsimp only
  rw [e₁ w.2, e₂ w.1]
  change _ = (λ_ X).inv ≫ (((λ_ (𝟙_ C)).inv ≫
    (L.tagPoint s₂ w.1 ⊗ₘ L.tagPoint s₁ w.2)) ▷ X) ≫ _
  have ex : T₁ ≫ (λ_ Y).inv ≫ L.tagPoint s₂ w.1 ▷ Y =
      (λ_ _).inv ≫ L.tagPoint s₂ w.1 ▷ _ ≫ _ ◁ T₁ := by
    rw [← Category.assoc, leftUnitor_inv_naturality, Category.assoc, whisker_exchange]
  simp only [Category.assoc]
  rw [reassoc_of% ex]
  simp only [← Category.assoc]
  congr 1
  rw [MonoidalCategory.tensorHom_def']
  monoidal

/-- The copy of a shape: the copies of its points, interleaved by the braiding. -/
def tagCopy : (s : TagShape) → (L.obj s ⟶ L.obj s ⊗ L.obj s)
  | .leaf => (λ_ (𝟙_ C)).inv
  | .point => L.copy
  | .node s t => (tagCopy s ⊗ₘ tagCopy t) ≫ tensorμ (L.obj s) (L.obj s) (L.obj t) (L.obj t)

/-- The tag copies of every shape are library maps. -/
theorem tagCopy_mem : ∀ s : TagShape, L.mem (L.tagCopy s)
  | .leaf => L.leftUnitor_inv _
  | .point => L.copy_mem
  | .node s t => L.comp (L.tensorHom (tagCopy_mem s) (tagCopy_mem t)) (L.tensorμ_mem _ _ _ _)

omit [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The tensor interchange of units is the identity. -/
theorem tensorμ_unit :
    tensorμ (𝟙_ C) (𝟙_ C) (𝟙_ C) (𝟙_ C) = 𝟙 _ := by
  unfold CategoryTheory.MonoidalCategory.tensorμ
  rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]
  monoidal

/-- **The copy of a shape copies the points.** -/
theorem tagCopy_point : ∀ (s : TagShape) (w : s.Lab L.Point),
    L.tagPoint s w ≫ L.tagCopy s = (λ_ (𝟙_ C)).inv ≫ (L.tagPoint s w ⊗ₘ L.tagPoint s w)
  | .leaf, _ => by
    change 𝟙 _ ≫ (λ_ (𝟙_ C)).inv = (λ_ (𝟙_ C)).inv ≫ (𝟙 _ ⊗ₘ 𝟙 _)
    rw [id_tensorHom_id, Category.id_comp, Category.comp_id]
  | .point, a => L.copy_point a
  | .node s t, w => by
    change ((λ_ (𝟙_ C)).inv ≫ (L.tagPoint s w.1 ⊗ₘ L.tagPoint t w.2)) ≫
        ((L.tagCopy s ⊗ₘ L.tagCopy t) ≫ tensorμ _ _ _ _) =
      (λ_ (𝟙_ C)).inv ≫ (((λ_ (𝟙_ C)).inv ≫ (L.tagPoint s w.1 ⊗ₘ L.tagPoint t w.2)) ⊗ₘ
        ((λ_ (𝟙_ C)).inv ≫ (L.tagPoint s w.1 ⊗ₘ L.tagPoint t w.2)))
    rw [Category.assoc, ← Category.assoc (_ ⊗ₘ _), tensorHom_comp_tensorHom,
      tagCopy_point s w.1, tagCopy_point t w.2, ← tensorHom_comp_tensorHom, Category.assoc,
      tensorμ_natural, ← tensorHom_comp_tensorHom]
    rw [tensorμ_unit, Category.id_comp]

end PointLibrary

section Powers

variable {D : MonoidalDagger C} (R : ClosedRead D)

/-- The powers of a closed arrow of the class read through the copy of a shape. -/
def PointLibrary.powerArrow (s : TagShape) (T : L.obj s ⟶ 𝟙_ C) : ℕ → (L.obj s ⟶ 𝟙_ C)
  | 0 => T
  | n + 1 => L.tagCopy s ≫ (powerArrow s T n ⊗ₘ T) ≫ (λ_ (𝟙_ C)).hom

/-- The powers of a coded arrow are library maps. -/
theorem PointLibrary.powerArrow_mem (s : TagShape) (T : L.obj s ⟶ 𝟙_ C) (hT : L.mem T) :
    ∀ n, L.mem (L.powerArrow s T n)
  | 0 => hT
  | n + 1 => L.comp (L.tagCopy_mem s) (L.comp (L.tensorHom (powerArrow_mem s T hT n) hT)
      (L.leftUnitor_hom _))

omit [BraidedCategory C] in
/-- A closed reading is multiplicative on scalars. -/
theorem ClosedRead.read_comp (f g : 𝟙_ C ⟶ 𝟙_ C) : R.read (f ≫ g) = R.read f * R.read g := by
  conv_lhs => rw [R.eq_smul f, R.eq_smul g]
  rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, map_smul, R.read_id,
    smul_eq_mul, mul_one]

omit [BraidedCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] in
/-- Two closed arrows compose as their tensor. -/
theorem comp_eq_tensor (f g : 𝟙_ C ⟶ 𝟙_ C) :
    f ≫ g = (λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g) ≫ (λ_ (𝟙_ C)).hom := by
  calc f ≫ g = ((λ_ (𝟙_ C)).inv ≫ f ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom) ≫ g := by
        rw [unitors_inv_equal, unitors_equal, rightUnitor_naturality, Iso.inv_hom_id_assoc]
    _ = _ := by
        rw [MonoidalCategory.tensorHom_def]
        simp only [Category.assoc, leftUnitor_naturality]

/-- The closed reading of the `n`th power arrow is the `n`th power of the reading. -/
theorem PointLibrary.read_powerArrow (s : TagShape) (T : L.obj s ⟶ 𝟙_ C) (w : s.Lab L.Point) :
    ∀ n, R.read (L.tagPoint s w ≫ L.powerArrow s T n) = (R.read (L.tagPoint s w ≫ T)) ^ (n + 1)
  | 0 => by rw [pow_one]; rfl
  | n + 1 => by
    have e : L.tagPoint s w ≫ L.powerArrow s T (n + 1) =
        (L.tagPoint s w ≫ L.powerArrow s T n) ≫ (L.tagPoint s w ≫ T) := by
      change L.tagPoint s w ≫ L.tagCopy s ≫ _ = _
      rw [← Category.assoc, L.tagCopy_point, comp_eq_tensor, Category.assoc,
        ← Category.assoc (_ ⊗ₘ _), tensorHom_comp_tensorHom]
    rw [e, R.read_comp, read_powerArrow s T w n]
    ring

/-- **The pointwise powers of the read of a closed coded family have finitely many rays.** -/
theorem PointLibrary.finitePowers_of_coded {ι : Type*} (s : TagShape)
    {F : s.Lab L.Point → (𝟙_ C ⟶ 𝟙_ C)} (h : L.Coded s F) (σ : ι → s.Lab L.Point) :
    (projectiveRay ℂ '' Set.range (fun n : ℕ => (fun i => R.read (F (σ i))) ^ (n + 1))).Finite := by
  obtain ⟨T, hT, hF⟩ := h
  let T' : L.obj s ⟶ 𝟙_ C := (ρ_ (L.obj s)).inv ≫ T
  have hT' : L.mem T' := L.comp (L.rightUnitor_inv _) hT
  have hF' (w : s.Lab L.Point) : F w = L.tagPoint s w ≫ T' := by
    rw [hF w]
    simp only [T']
    rw [← Category.assoc, ← Category.assoc, unitors_inv_equal, ← rightUnitor_inv_naturality,
      Category.assoc]
  let Λ : (L.obj s ⟶ 𝟙_ C) →ₗ[ℂ] (ι → ℂ) :=
    { toFun := fun f i => R.read (L.tagPoint s (σ i) ≫ f)
      map_add' := fun f g => by funext i; simp [Preadditive.comp_add, map_add]
      map_smul' := fun c f => by funext i; simp [Linear.comp_smul, map_smul] }
  apply (finite_projectiveRay_image ℂ Λ _ (L.finite (L.obj s))).subset
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  refine ⟨Λ (L.powerArrow s T' n), ⟨L.powerArrow s T' n, L.powerArrow_mem s T' hT' n, rfl⟩, ?_⟩
  congr 1
  funext i
  change R.read (L.tagPoint s (σ i) ≫ L.powerArrow s T' n) = (R.read (F (σ i))) ^ (n + 1)
  rw [hF', L.read_powerArrow R s T' (σ i) n]

end Powers

end SymPlGH.Evaluation.Symmetric
