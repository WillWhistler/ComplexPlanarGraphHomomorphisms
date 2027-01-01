module

public import SymPlGH.Evaluation.Odd.Fine.ClosedCopy
public import SymPlGH.Evaluation.Structural.CodedPoints

/-!
# Coded families of the opened code without a braiding (Lemma 15.16)

Lemma 15.16 (under the merges the product, unit and passages of `K_i` are the
coordinate COPY, its unit and the exchange of copies, and every passage of `K_i` through a word `Y`
is the identity of the copies). In a `ℂ`-linear monoidal category with a class
of arrows and an object `K` with points `q_a`, a point *passes* an object `Z` through an arrow
`c : K ⊗ Z → Z ⊗ K` of the class when `λ⁻¹ (q_a ⊗ 1) c = ρ⁻¹ (1 ⊗ q_a)` (`PointPass`). The points of a
shape (tensors of `K`) pass every object their factors pass (`passShape`, `passShape_point`).
A family indexed by the labels of a shape is *coded* when it is the points on the left followed by one
arrow of the class; coded families are closed under composition, both whiskerings (the left one
through a passage) and scalars (`coded_comp`, `coded_whiskerRight`, `coded_whiskerLeft`). The copy of
a shape is the tensor of the copies of its factors with the middle factors exchanged by a passage
(`shapeCopy`, `shapeCopy_point`).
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
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- **A class of arrows with an object of points** (Lemma 13.19): closed under composition,
whiskering, scalars and the structural isomorphisms; `K` with points `q`. -/
structure PointClass (K : C) (P : Type) (q : P → (𝟙_ C ⟶ K)) where
  mem : ∀ {X Y : C}, (X ⟶ Y) → Prop
  comp : ∀ {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}, mem f → mem g → mem (f ≫ g)
  whiskerLeft : ∀ (W : C) {X Y : C} {f : X ⟶ Y}, mem f → mem (W ◁ f)
  whiskerRight : ∀ {X Y : C} {f : X ⟶ Y}, mem f → ∀ W : C, mem (f ▷ W)
  smul : ∀ {X Y : C} (c : ℂ) {f : X ⟶ Y}, mem f → mem (c • f)
  associator_hom : ∀ X Y Z : C, mem (α_ X Y Z).hom
  associator_inv : ∀ X Y Z : C, mem (α_ X Y Z).inv
  leftUnitor_hom : ∀ X : C, mem (λ_ X).hom
  leftUnitor_inv : ∀ X : C, mem (λ_ X).inv
  rightUnitor_hom : ∀ X : C, mem (ρ_ X).hom
  rightUnitor_inv : ∀ X : C, mem (ρ_ X).inv

variable {K : C} {P : Type} {q : P → (𝟙_ C ⟶ K)} (L : PointClass K P q)

namespace PointClass

/-- The coded class is closed under tensor products. -/
theorem tensorHom {X Y X' Y' : C} {f : X ⟶ Y} {g : X' ⟶ Y'} (hf : L.mem f) (hg : L.mem g) :
    L.mem (f ⊗ₘ g) := by
  rw [MonoidalCategory.tensorHom_def]
  exact L.comp (L.whiskerRight hf _) (L.whiskerLeft _ hg)

/-- **The points pass an object** through an arrow of the class (Lemma 15.16: the passages of the code
are the identity of the copies). -/
structure PointPass (Z : C) where
  c : K ⊗ Z ⟶ Z ⊗ K
  mem : L.mem c
  point : ∀ a, (λ_ Z).inv ≫ (q a ▷ Z) ≫ c = (ρ_ Z).inv ≫ (Z ◁ q a)

end PointClass


section Shapes

variable (K) in
/-- The object of a shape. -/
@[reducible] def shapeObj : TagShape → C
  | .leaf => 𝟙_ C
  | .point => K
  | .node s t => shapeObj s ⊗ shapeObj t

variable (q) in
/-- The points at a tuple of labels. -/
def shapePoint : (s : TagShape) → s.Lab P → (𝟙_ C ⟶ shapeObj K s)
  | .leaf, _ => 𝟙 _
  | .point, a => q a
  | .node s t, w => ptensor (shapePoint s w.1) (shapePoint t w.2)

omit [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- **A point on the left passes an object** through an arrow carrying it. -/
theorem whiskerLeft_point_pass {B Z X : C} (p : 𝟙_ C ⟶ B) (c : B ⊗ Z ⟶ Z ⊗ B)
    (hc : (λ_ Z).inv ≫ (p ▷ Z) ≫ c = (ρ_ Z).inv ≫ (Z ◁ p)) :
    Z ◁ ((λ_ X).inv ≫ p ▷ X) =
      (λ_ (Z ⊗ X)).inv ≫ p ▷ (Z ⊗ X) ≫ (α_ B Z X).inv ≫ c ▷ X ≫ (α_ Z B X).hom := by
  have hb : p ▷ Z ≫ c = (λ_ Z).hom ≫ (ρ_ Z).inv ≫ Z ◁ p := by
    rw [← hc, Iso.hom_inv_id_assoc]
  have e : p ▷ (Z ⊗ X) ≫ (α_ B Z X).inv ≫ c ▷ X =
      (α_ _ Z X).inv ≫ ((λ_ Z).hom ≫ (ρ_ Z).inv ≫ Z ◁ p) ▷ X := by
    rw [← hb, comp_whiskerRight, associator_inv_naturality_left_assoc]
  rw [reassoc_of% e]
  monoidal

/-- **The tensor of two points passes** what both pass. -/
theorem ptensor_pass {S T Z : C} (p : 𝟙_ C ⟶ S) (p' : 𝟙_ C ⟶ T) (cS : S ⊗ Z ⟶ Z ⊗ S)
    (cT : T ⊗ Z ⟶ Z ⊗ T) (hS : (λ_ Z).inv ≫ (p ▷ Z) ≫ cS = (ρ_ Z).inv ≫ (Z ◁ p))
    (hT : (λ_ Z).inv ≫ (p' ▷ Z) ≫ cT = (ρ_ Z).inv ≫ (Z ◁ p')) :
    (λ_ Z).inv ≫ (ptensor p p' ▷ Z) ≫ ((α_ S T Z).hom ≫ (S ◁ cT) ≫ (α_ S Z T).inv ≫
      (cS ▷ T) ≫ (α_ Z S T).hom) = (ρ_ Z).inv ≫ (Z ◁ ptensor p p') := by
  have split : (λ_ Z).inv ≫ (ptensor p p' ▷ Z) ≫ (α_ S T Z).hom =
      (λ_ Z).inv ≫ (p' ▷ Z) ≫ (λ_ (T ⊗ Z)).inv ≫ (p ▷ (T ⊗ Z)) := by
    unfold ptensor
    rw [MonoidalCategory.tensorHom_def']
    monoidal
  have ex : (λ_ (T ⊗ Z)).inv ≫ (p ▷ (T ⊗ Z)) ≫ (S ◁ cT) = cT ≫ (λ_ (Z ⊗ T)).inv ≫ (p ▷ (Z ⊗ T)) := by
    rw [← whisker_exchange, ← Category.assoc, ← leftUnitor_inv_naturality, Category.assoc]
  have second : (λ_ (Z ⊗ T)).inv ≫ (p ▷ (Z ⊗ T)) ≫ (α_ S Z T).inv ≫ (cS ▷ T) ≫ (α_ Z S T).hom =
      (Z ◁ (λ_ T).inv) ≫ (Z ◁ (p ▷ T)) := by
    have e1 : (λ_ (Z ⊗ T)).inv ≫ (p ▷ (Z ⊗ T)) ≫ (α_ S Z T).inv =
        ((λ_ Z).inv ≫ (p ▷ Z)) ▷ T := by
      rw [associator_inv_naturality_left]
      simp only [MonoidalCategory.comp_whiskerRight, ← Category.assoc]
      congr 1
      monoidal
    rw [reassoc_of% e1, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight, Category.assoc, hS]
    simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
    rw [associator_naturality_middle]
    monoidal
  calc (λ_ Z).inv ≫ (ptensor p p' ▷ Z) ≫ ((α_ S T Z).hom ≫ (S ◁ cT) ≫ (α_ S Z T).inv ≫
        (cS ▷ T) ≫ (α_ Z S T).hom)
      = ((λ_ Z).inv ≫ (ptensor p p' ▷ Z) ≫ (α_ S T Z).hom) ≫ (S ◁ cT) ≫ (α_ S Z T).inv ≫
        (cS ▷ T) ≫ (α_ Z S T).hom := by simp only [Category.assoc]
    _ = (λ_ Z).inv ≫ (p' ▷ Z) ≫ cT ≫ ((λ_ (Z ⊗ T)).inv ≫ (p ▷ (Z ⊗ T)) ≫ (α_ S Z T).inv ≫
        (cS ▷ T) ≫ (α_ Z S T).hom) := by
        rw [split]; simp only [Category.assoc]; rw [reassoc_of% ex]
    _ = (ρ_ Z).inv ≫ (Z ◁ p') ≫ (Z ◁ (λ_ T).inv) ≫ (Z ◁ (p ▷ T)) := by
        rw [second, reassoc_of% hT]
    _ = (ρ_ Z).inv ≫ (Z ◁ ptensor p p') := by
        rw [← insert_point]
        simp only [MonoidalCategory.whiskerLeft_comp]

end Shapes

namespace PointClass

/-- The passage of the points of a shape through an object passed by the points. -/
def passShape {Z : C} (h : L.PointPass Z) : (s : TagShape) → (shapeObj K s ⊗ Z ⟶ Z ⊗ shapeObj K s)
  | .leaf => (λ_ Z).hom ≫ (ρ_ Z).inv
  | .point => h.c
  | .node s t => (α_ _ _ _).hom ≫ (shapeObj K s ◁ passShape h t) ≫ (α_ _ _ _).inv ≫
      (passShape h s ▷ shapeObj K t) ≫ (α_ _ _ _).hom

/-- The shape passages of a passing object are coded. -/
theorem passShape_mem {Z : C} (h : L.PointPass Z) : ∀ s : TagShape, L.mem (L.passShape h s)
  | .leaf => L.comp (L.leftUnitor_hom _) (L.rightUnitor_inv _)
  | .point => h.mem
  | .node s t => L.comp (L.associator_hom _ _ _) (L.comp (L.whiskerLeft _ (passShape_mem h t))
      (L.comp (L.associator_inv _ _ _) (L.comp (L.whiskerRight (passShape_mem h s) _)
        (L.associator_hom _ _ _))))

/-- **The points of a shape pass** every object their factors pass. -/
theorem passShape_point {Z : C} (h : L.PointPass Z) : ∀ (s : TagShape) (w : s.Lab P),
    (λ_ Z).inv ≫ (shapePoint q s w ▷ Z) ≫ L.passShape h s = (ρ_ Z).inv ≫ (Z ◁ shapePoint q s w)
  | .leaf, _ => by
    change (λ_ Z).inv ≫ (𝟙 _ ▷ Z) ≫ (λ_ Z).hom ≫ (ρ_ Z).inv = (ρ_ Z).inv ≫ (Z ◁ 𝟙 _)
    simp
  | .point, a => h.point a
  | .node s t, w => ptensor_pass _ _ _ _ (passShape_point h s w.1) (passShape_point h t w.2)

/-- **A coded family**: the points at the labels `σ w` of a shape on the left, then one arrow of the
class. -/
def CodedAt (s : TagShape) {κ : Type*} (σ : κ → s.Lab P) {X Y : C} (F : κ → (X ⟶ Y)) : Prop :=
  ∃ T : shapeObj K s ⊗ X ⟶ Y, L.mem T ∧ ∀ w, F w = (λ_ X).inv ≫ (shapePoint q s (σ w) ▷ X) ≫ T

/-- A constant family of coded arrows is coded at the leaf shape. -/
theorem coded_const {κ : Type*} {X Y : C} (f : X ⟶ Y) (hf : L.mem f) :
    L.CodedAt .leaf (fun _ : κ => ()) (fun _ : κ => f) := by
  refine ⟨(λ_ X).hom ≫ f, L.comp (L.leftUnitor_hom X) hf, fun w => ?_⟩
  change f = (λ_ X).inv ≫ (𝟙 _ ▷ X) ≫ _
  rw [id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc]

/-- The family of a read applied to the points `σ w` is coded at the point shape. -/
theorem coded_point {κ : Type*} {X Y : C} (σ : κ → P) (Rd : K ⊗ X ⟶ Y) (hR : L.mem Rd) :
    L.CodedAt .point σ (fun w : κ => (λ_ X).inv ≫ (q (σ w) ▷ X) ≫ Rd) :=
  ⟨Rd, hR, fun _ => rfl⟩

/-- Coded families are closed under scalar multiplication. -/
theorem coded_smul (s : TagShape) {κ : Type*} {σ : κ → s.Lab P} {X Y : C} {F : κ → (X ⟶ Y)}
    (c : ℂ) (h : L.CodedAt s σ F) : L.CodedAt s σ (fun w => c • F w) := by
  obtain ⟨T, hT, hF⟩ := h
  refine ⟨c • T, L.smul c hT, fun w => ?_⟩
  dsimp only
  rw [hF w, Linear.comp_smul, Linear.comp_smul]

/-- Coded families are closed under right whiskering. -/
theorem coded_whiskerRight (s : TagShape) {κ : Type*} {σ : κ → s.Lab P} {X Y : C}
    {F : κ → (X ⟶ Y)} (Z : C) (h : L.CodedAt s σ F) : L.CodedAt s σ (fun w => F w ▷ Z) := by
  obtain ⟨T, hT, hF⟩ := h
  refine ⟨(α_ _ _ _).inv ≫ T ▷ Z, L.comp (L.associator_inv _ _ _) (L.whiskerRight hT Z),
    fun w => ?_⟩
  dsimp only
  rw [hF w, comp_whiskerRight, comp_whiskerRight]
  simp only [← Category.assoc]
  congr 1
  monoidal

/-- Coded families are closed under left whiskering by objects the point passes. -/
theorem coded_whiskerLeft (s : TagShape) {κ : Type*} {σ : κ → s.Lab P} {X Y : C}
    {F : κ → (X ⟶ Y)} {Z : C} (hZ : L.PointPass Z) (h : L.CodedAt s σ F) :
    L.CodedAt s σ (fun w => Z ◁ F w) := by
  obtain ⟨T, hT, hF⟩ := h
  refine ⟨(α_ _ _ _).inv ≫ L.passShape hZ s ▷ X ≫ (α_ _ _ _).hom ≫ Z ◁ T,
    L.comp (L.associator_inv _ _ _) (L.comp (L.whiskerRight (L.passShape_mem hZ s) _)
      (L.comp (L.associator_hom _ _ _) (L.whiskerLeft _ hT))), fun w => ?_⟩
  dsimp only
  rw [hF w, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
    ← Category.assoc (Z ◁ (λ_ X).inv), ← MonoidalCategory.whiskerLeft_comp,
    whiskerLeft_point_pass _ _ (L.passShape_point hZ s (σ w))]
  simp only [Category.assoc]

/-- Composites of coded families are coded at the joined shape. -/
theorem coded_comp (s₁ s₂ : TagShape) {κ : Type*} {σ₁ : κ → s₁.Lab P} {σ₂ : κ → s₂.Lab P}
    {X Y W : C} {F : κ → (X ⟶ Y)} {G : κ → (Y ⟶ W)} (hF : L.CodedAt s₁ σ₁ F)
    (hG : L.CodedAt s₂ σ₂ G) :
    L.CodedAt (.node s₂ s₁) (fun w => (σ₂ w, σ₁ w)) (fun w => F w ≫ G w) := by
  obtain ⟨T₁, h₁, e₁⟩ := hF
  obtain ⟨T₂, h₂, e₂⟩ := hG
  refine ⟨(α_ _ _ _).hom ≫ (shapeObj K s₂ ◁ T₁) ≫ T₂,
    L.comp (L.associator_hom _ _ _) (L.comp (L.whiskerLeft _ h₁) h₂), fun w => ?_⟩
  dsimp only
  rw [e₁ w, e₂ w]
  change _ = (λ_ X).inv ≫ (((λ_ (𝟙_ C)).inv ≫
    (shapePoint q s₂ (σ₂ w) ⊗ₘ shapePoint q s₁ (σ₁ w))) ▷ X) ≫ _
  have ex : T₁ ≫ (λ_ Y).inv ≫ shapePoint q s₂ (σ₂ w) ▷ Y =
      (λ_ _).inv ≫ shapePoint q s₂ (σ₂ w) ▷ _ ≫ _ ◁ T₁ := by
    rw [← Category.assoc, leftUnitor_inv_naturality, Category.assoc, whisker_exchange]
  simp only [Category.assoc]
  rw [reassoc_of% ex]
  simp only [← Category.assoc]
  congr 1
  rw [MonoidalCategory.tensorHom_def']
  monoidal

/-- Reindexing a coded family keeps it coded. -/
theorem coded_reindex (s : TagShape) {κ κ' : Type*} {σ : κ → s.Lab P} {X Y : C}
    {F : κ → (X ⟶ Y)} (f : κ' → κ) (h : L.CodedAt s σ F) :
    L.CodedAt s (fun w => σ (f w)) (fun w => F (f w)) := by
  obtain ⟨T, hT, hF⟩ := h
  exact ⟨T, hT, fun w => hF (f w)⟩

end PointClass

section PassTensor

omit [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- A point passes a tensor of objects it passes. -/
theorem pass_tensor {B Z₁ Z₂ : C} (p : 𝟙_ C ⟶ B) (c₁ : B ⊗ Z₁ ⟶ Z₁ ⊗ B) (c₂ : B ⊗ Z₂ ⟶ Z₂ ⊗ B)
    (h₁ : (λ_ Z₁).inv ≫ (p ▷ Z₁) ≫ c₁ = (ρ_ Z₁).inv ≫ (Z₁ ◁ p))
    (h₂ : (λ_ Z₂).inv ≫ (p ▷ Z₂) ≫ c₂ = (ρ_ Z₂).inv ≫ (Z₂ ◁ p)) :
    (λ_ (Z₁ ⊗ Z₂)).inv ≫ (p ▷ (Z₁ ⊗ Z₂)) ≫ ((α_ B Z₁ Z₂).inv ≫ (c₁ ▷ Z₂) ≫ (α_ Z₁ B Z₂).hom ≫
      (Z₁ ◁ c₂) ≫ (α_ Z₁ Z₂ B).inv) = (ρ_ (Z₁ ⊗ Z₂)).inv ≫ ((Z₁ ⊗ Z₂) ◁ p) := by
  have e1 : (λ_ (Z₁ ⊗ Z₂)).inv ≫ (p ▷ (Z₁ ⊗ Z₂)) ≫ (α_ B Z₁ Z₂).inv = ((λ_ Z₁).inv ≫ (p ▷ Z₁)) ▷ Z₂ := by
    rw [associator_inv_naturality_left]
    simp only [MonoidalCategory.comp_whiskerRight, ← Category.assoc]
    congr 1
    monoidal
  have e2 : (((ρ_ Z₁).inv ≫ (Z₁ ◁ p)) ▷ Z₂) ≫ (α_ Z₁ B Z₂).hom =
      (Z₁ ◁ (λ_ Z₂).inv) ≫ (Z₁ ◁ (p ▷ Z₂)) := by
    simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
    rw [associator_naturality_middle]
    monoidal
  calc (λ_ (Z₁ ⊗ Z₂)).inv ≫ (p ▷ (Z₁ ⊗ Z₂)) ≫ ((α_ B Z₁ Z₂).inv ≫ (c₁ ▷ Z₂) ≫ (α_ Z₁ B Z₂).hom ≫
        (Z₁ ◁ c₂) ≫ (α_ Z₁ Z₂ B).inv)
      = ((((λ_ Z₁).inv ≫ (p ▷ Z₁) ≫ c₁) ▷ Z₂) ≫ (α_ Z₁ B Z₂).hom) ≫ (Z₁ ◁ c₂) ≫
          (α_ Z₁ Z₂ B).inv := by
        simp only [Category.assoc]
        rw [reassoc_of% e1]
        simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
    _ = (Z₁ ◁ ((λ_ Z₂).inv ≫ (p ▷ Z₂) ≫ c₂)) ≫ (α_ Z₁ Z₂ B).inv := by
        rw [h₁, e2]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = _ := by
        rw [h₂]
        monoidal

/-- A tensor of points is the first point followed by the second on the right. -/
theorem ptensor_eq_right {Y X : C} (y : 𝟙_ C ⟶ Y) (x : 𝟙_ C ⟶ X) :
    ptensor y x = y ≫ (ρ_ Y).inv ≫ (Y ◁ x) := by
  unfold ptensor
  rw [MonoidalCategory.tensorHom_def, unitors_inv_equal, ← Category.assoc ((ρ_ (𝟙_ C)).inv),
    ← rightUnitor_inv_naturality, Category.assoc]

end PassTensor

namespace PointClass

/-- The points of `K` pass the unit. -/
def passUnit : L.PointPass (𝟙_ C) where
  c := (ρ_ K).hom ≫ (λ_ K).inv
  mem := L.comp (L.rightUnitor_hom _) (L.leftUnitor_inv _)
  point a := by
    rw [← Category.assoc (q a ▷ 𝟙_ C), rightUnitor_naturality, ← Category.assoc, ← Category.assoc,
      ← unitors_equal, Iso.inv_hom_id, Category.id_comp, leftUnitor_inv_naturality, unitors_inv_equal]

/-- The points pass a tensor of objects they pass. -/
def passTensor {Z₁ Z₂ : C} (h₁ : L.PointPass Z₁) (h₂ : L.PointPass Z₂) : L.PointPass (Z₁ ⊗ Z₂) where
  c := (α_ K Z₁ Z₂).inv ≫ (h₁.c ▷ Z₂) ≫ (α_ Z₁ K Z₂).hom ≫ (Z₁ ◁ h₂.c) ≫ (α_ Z₁ Z₂ K).inv
  mem := L.comp (L.associator_inv _ _ _) (L.comp (L.whiskerRight h₁.mem _)
    (L.comp (L.associator_hom _ _ _) (L.comp (L.whiskerLeft _ h₂.mem) (L.associator_inv _ _ _))))
  point a := pass_tensor _ _ _ (h₁.point a) (h₂.point a)

/-- The points pass every shape once they pass `K`. -/
def shapePass (hK : L.PointPass K) : (t : TagShape) → L.PointPass (shapeObj K t)
  | .leaf => L.passUnit
  | .point => hK
  | .node s t => L.passTensor (shapePass hK s) (shapePass hK t)

/-- **The copy of a shape**: the copies of the factors, the middle factors exchanged. -/
def shapeCopy (copy : K ⟶ K ⊗ K) (hK : L.PointPass K) : (s : TagShape) →
    (shapeObj K s ⟶ shapeObj K s ⊗ shapeObj K s)
  | .leaf => (λ_ (𝟙_ C)).inv
  | .point => copy
  | .node s t => (shapeCopy copy hK s ⊗ₘ shapeCopy copy hK t) ≫
      midExchange (L.passShape (L.shapePass hK t) s)

/-- The shape copies of a coded copy map belong to the coded class. -/
theorem shapeCopy_mem (copy : K ⟶ K ⊗ K) (hcopy : L.mem copy) (hK : L.PointPass K) :
    ∀ s : TagShape, L.mem (L.shapeCopy copy hK s)
  | .leaf => L.leftUnitor_inv _
  | .point => hcopy
  | .node s t => L.comp (L.tensorHom (shapeCopy_mem copy hcopy hK s) (shapeCopy_mem copy hcopy hK t))
      (L.comp (L.associator_hom _ _ _) (L.comp (L.whiskerLeft _ (L.comp (L.associator_inv _ _ _)
        (L.comp (L.whiskerRight (L.passShape_mem _ s) _) (L.associator_hom _ _ _))))
          (L.associator_inv _ _ _)))

/-- **The copy of a shape copies its points.** -/
theorem shapeCopy_point (copy : K ⟶ K ⊗ K) (hcopy : ∀ a, q a ≫ copy = ptensor (q a) (q a))
    (hK : L.PointPass K) : ∀ (s : TagShape) (w : s.Lab P),
    shapePoint q s w ≫ L.shapeCopy copy hK s = ptensor (shapePoint q s w) (shapePoint q s w)
  | .leaf, _ => by
    change 𝟙 _ ≫ (λ_ (𝟙_ C)).inv = (λ_ (𝟙_ C)).inv ≫ (𝟙 _ ⊗ₘ 𝟙 _)
    rw [id_tensorHom_id, Category.id_comp, Category.comp_id]
  | .point, a => hcopy a
  | .node s t, w => by
    change ptensor (shapePoint q s w.1) (shapePoint q t w.2) ≫
        ((L.shapeCopy copy hK s ⊗ₘ L.shapeCopy copy hK t) ≫
          midExchange (L.passShape (L.shapePass hK t) s)) = _
    rw [← Category.assoc, ptensor_comp, shapeCopy_point copy hcopy hK s w.1,
      shapeCopy_point copy hcopy hK t w.2]
    refine midExchange_point _ _ _ _ _ ?_
    rw [← insert_point, Category.assoc, Category.assoc, L.passShape_point (L.shapePass hK t) s w.1,
      ptensor_eq_right]

end PointClass

/-- A position of a point in a shape. -/
inductive ShapePos : TagShape → Type
  | here : ShapePos .point
  | left {s t : TagShape} : ShapePos s → ShapePos (.node s t)
  | right {s t : TagShape} : ShapePos t → ShapePos (.node s t)

/-- The label at a position. -/
def ShapePos.get {P : Type} : {s : TagShape} → ShapePos s → s.Lab P → P
  | _, .here, a => a
  | _, .left p, w => p.get w.1
  | _, .right p, w => p.get w.2

/-- A shape whose points are positions of another shape: a relabelling by projections. -/
def ShapeSel (s₀ : TagShape) : TagShape → Type
  | .leaf => Unit
  | .point => ShapePos s₀
  | .node s t => ShapeSel s₀ s × ShapeSel s₀ t

/-- The labels selected from a tuple of labels. -/
def ShapeSel.eval {P : Type} {s₀ : TagShape} : (s : TagShape) → ShapeSel s₀ s → s₀.Lab P → s.Lab P
  | .leaf, _, _ => ()
  | .point, p, w => p.get w
  | .node s t, e, w => (ShapeSel.eval s e.1 w, ShapeSel.eval t e.2 w)

namespace PointClass

variable (counit : K ⟶ 𝟙_ C)

/-- The deletion of the points of a shape by the counit. -/
def deleteShape : (s : TagShape) → (shapeObj K s ⟶ 𝟙_ C)
  | .leaf => 𝟙 _
  | .point => counit
  | .node s t => (deleteShape s ⊗ₘ deleteShape t) ≫ (λ_ (𝟙_ C)).hom

/-- The projection of a shape to the point at a position. -/
def projShape : {s : TagShape} → ShapePos s → (shapeObj K s ⟶ K)
  | _, .here => 𝟙 K
  | .node _ t, .left p => (projShape p ⊗ₘ deleteShape counit t) ≫ (ρ_ K).hom
  | .node s _, .right p => (deleteShape counit s ⊗ₘ projShape p) ≫ (λ_ K).hom

/-- The relabelling arrow of a selection: copies of the source followed by the projections. -/
def selMap (s₀ : TagShape) (copy : K ⟶ K ⊗ K) (hK : L.PointPass K) :
    (s : TagShape) → ShapeSel s₀ s → (shapeObj K s₀ ⟶ shapeObj K s)
  | .leaf, _ => deleteShape counit s₀
  | .point, p => projShape counit p
  | .node s t, e => L.shapeCopy copy hK s₀ ≫ (selMap s₀ copy hK s e.1 ⊗ₘ selMap s₀ copy hK t e.2)

variable {counit}

/-- The shape deletions are coded when the counit is. -/
theorem deleteShape_mem (hc : L.mem counit) : ∀ s : TagShape, L.mem (deleteShape counit s)
  | .leaf => by
    have := L.comp (L.leftUnitor_inv (𝟙_ C)) (L.leftUnitor_hom (𝟙_ C))
    rwa [Iso.inv_hom_id] at this
  | .point => hc
  | .node s t => L.comp (L.tensorHom (deleteShape_mem hc s) (deleteShape_mem hc t))
      (L.leftUnitor_hom _)

/-- The shape projections are coded when the counit is. -/
theorem projShape_mem (hc : L.mem counit) : ∀ {s : TagShape} (p : ShapePos s),
    L.mem (projShape counit p)
  | _, .here => by
    have := L.comp (L.leftUnitor_inv K) (L.leftUnitor_hom K)
    rwa [Iso.inv_hom_id] at this
  | .node _ t, .left p => L.comp (L.tensorHom (projShape_mem hc p) (L.deleteShape_mem hc t))
      (L.rightUnitor_hom _)
  | .node s _, .right p => L.comp (L.tensorHom (L.deleteShape_mem hc s) (projShape_mem hc p))
      (L.leftUnitor_hom _)

/-- The selection maps are coded when the counit and copy are. -/
theorem selMap_mem (hc : L.mem counit) (s₀ : TagShape) (copy : K ⟶ K ⊗ K) (hcopy : L.mem copy)
    (hK : L.PointPass K) : ∀ (s : TagShape) (e : ShapeSel s₀ s), L.mem (L.selMap counit s₀ copy hK s e)
  | .leaf, _ => L.deleteShape_mem hc s₀
  | .point, p => L.projShape_mem hc p
  | .node s t, e => L.comp (L.shapeCopy_mem copy hcopy hK s₀)
      (L.tensorHom (selMap_mem hc s₀ copy hcopy hK s e.1) (selMap_mem hc s₀ copy hcopy hK t e.2))

omit L in
/-- Deleting a shape of points gives one. -/
theorem deleteShape_point (hc : ∀ a, q a ≫ counit = 𝟙 (𝟙_ C)) :
    ∀ (s : TagShape) (w : s.Lab P), shapePoint q s w ≫ deleteShape counit s = 𝟙 (𝟙_ C)
  | .leaf, _ => Category.comp_id _
  | .point, a => hc a
  | .node s t, w => by
    change ptensor (shapePoint q s w.1) (shapePoint q t w.2) ≫
      ((deleteShape counit s ⊗ₘ deleteShape counit t) ≫ (λ_ (𝟙_ C)).hom) = _
    rw [← Category.assoc, ptensor_comp, deleteShape_point hc s w.1, deleteShape_point hc t w.2]
    simp [ptensor]

omit L in
/-- Projecting a shape of points gives the point at the position. -/
theorem projShape_point (hc : ∀ a, q a ≫ counit = 𝟙 (𝟙_ C)) :
    ∀ {s : TagShape} (p : ShapePos s) (w : s.Lab P), shapePoint q s w ≫ projShape counit p = q (p.get w)
  | _, .here, a => Category.comp_id _
  | .node _ t, .left p, w => by
    change ptensor (shapePoint q _ w.1) (shapePoint q t w.2) ≫
      ((projShape counit p ⊗ₘ deleteShape counit t) ≫ (ρ_ K).hom) = q (p.get w.1)
    rw [← Category.assoc, ptensor_comp, projShape_point hc p w.1, deleteShape_point hc t w.2]
    unfold ptensor
    rw [tensorHom_id, Category.assoc, rightUnitor_naturality, unitors_inv_equal, Iso.inv_hom_id_assoc]
  | .node s _, .right p, w => by
    change ptensor (shapePoint q s w.1) (shapePoint q _ w.2) ≫
      ((deleteShape counit s ⊗ₘ projShape counit p) ≫ (λ_ K).hom) = q (p.get w.2)
    rw [← Category.assoc, ptensor_comp, projShape_point hc p w.2, deleteShape_point hc s w.1]
    unfold ptensor
    rw [id_tensorHom, Category.assoc, leftUnitor_naturality, Iso.inv_hom_id_assoc]

/-- The selection map on a shape of points gives the selected shape of points. -/
theorem selMap_point (hc : ∀ a, q a ≫ counit = 𝟙 (𝟙_ C)) (s₀ : TagShape) (copy : K ⟶ K ⊗ K)
    (hcopy : ∀ a, q a ≫ copy = ptensor (q a) (q a)) (hK : L.PointPass K) :
    ∀ (s : TagShape) (e : ShapeSel s₀ s) (w : s₀.Lab P),
      shapePoint q s₀ w ≫ L.selMap counit s₀ copy hK s e = shapePoint q s (ShapeSel.eval s e w)
  | .leaf, _, w => deleteShape_point hc s₀ w
  | .point, p, w => projShape_point hc p w
  | .node s t, e, w => by
    change shapePoint q s₀ w ≫ (L.shapeCopy copy hK s₀ ≫ (L.selMap counit s₀ copy hK s e.1 ⊗ₘ
      L.selMap counit s₀ copy hK t e.2)) = ptensor _ _
    rw [← Category.assoc, L.shapeCopy_point copy hcopy hK s₀ w, ptensor_comp,
      selMap_point hc s₀ copy hcopy hK s e.1 w, selMap_point hc s₀ copy hcopy hK t e.2 w]
    rfl

/-- **A coded family is coded on any shape selecting its labels.** -/
theorem coded_select (hc : L.mem counit) (hc' : ∀ a, q a ≫ counit = 𝟙 (𝟙_ C))
    (copy : K ⟶ K ⊗ K) (hcopy : L.mem copy) (hcopy' : ∀ a, q a ≫ copy = ptensor (q a) (q a))
    (hK : L.PointPass K) {s s₀ : TagShape} {κ : Type*} {σ : κ → s.Lab P} {X Y : C}
    {F : κ → (X ⟶ Y)} (h : L.CodedAt s σ F) (e : ShapeSel s₀ s) (τ : κ → s₀.Lab P)
    (he : ∀ w, ShapeSel.eval s e (τ w) = σ w) : L.CodedAt s₀ τ F := by
  obtain ⟨T, hT, hF⟩ := h
  refine ⟨(L.selMap counit s₀ copy hK s e ▷ X) ≫ T,
    L.comp (L.whiskerRight (L.selMap_mem hc s₀ copy hcopy hK s e) X) hT, fun w => ?_⟩
  rw [hF w, ← he w, ← L.selMap_point hc' s₀ copy hcopy' hK s e (τ w), comp_whiskerRight]
  simp only [Category.assoc]

end PointClass

section Sum

variable {K : C} {P : Type} [Fintype P] {q : P → (𝟙_ C ⟶ K)} (L : PointClass K P q)

/-- **A sum over the last label of a coded family** is coded, through the sum of the points. -/
theorem PointClass.coded_sum (hu : L.mem (∑ a, q a)) {s : TagShape} {κ : Type*}
    {σ : κ → s.Lab P} {X Y : C} {F : κ × P → (X ⟶ Y)}
    (h : L.CodedAt (.node s .point) (fun w => (σ w.1, w.2)) F) :
    L.CodedAt s σ (fun w => ∑ b, F (w, b)) := by
  obtain ⟨T, hT, hF⟩ := h
  refine ⟨(((ρ_ _).inv ≫ (shapeObj K s ◁ ∑ a, q a)) ▷ X) ≫ T,
    L.comp (L.whiskerRight (L.comp (L.rightUnitor_inv _) (L.whiskerLeft _ hu)) X) hT, fun w => ?_⟩
  simp only [hF]
  change ∑ b, (λ_ X).inv ≫ (ptensor (shapePoint q s (σ w)) (q b) ▷ X) ≫ T = _
  simp only [ptensor_eq_right, CategoryTheory.whiskerLeft_sum, Preadditive.comp_sum,
    CategoryTheory.sum_whiskerRight, Preadditive.sum_comp, comp_whiskerRight, Category.assoc]

end Sum

end SymPlGH.Evaluation.Odd.Fine
