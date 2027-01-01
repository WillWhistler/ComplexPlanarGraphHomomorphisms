module

public import SymPlGH.Literature.CompactOpeningCoend
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
public import Mathlib.LinearAlgebra.BilinearMap

/-!
# Composition in the algebraic compact opening

Compose two pure coend arrows using the tensor of their sector objects.
Dinaturality descends this rule to both quotient hom spaces. Associativity
uses the sector associator as a balancing relation.
-/

@[expose] public section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal (ε μ μ_natural_left μ_natural_right)
open Functor.OplaxMonoidal (η δ δ_natural_left δ_natural_right)
open scoped TensorProduct

universe uS vS uC vC

variable {S : Type uS} [Category.{vS} S] [MonoidalCategory S]
variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {I : S ⥤ C} [I.OplaxMonoidal] {F : S ⥤ ModuleCat.{0} ℂ} [F.LaxMonoidal]
variable {W X Y Z : C}

/-- Compose the ambient coefficients in the sector `B ⊗ A`. -/
def compositionCoefficient {A B : S} (s : I.obj A ⊗ X ⟶ Y) (t : I.obj B ⊗ Y ⟶ Z) :
    I.obj (B ⊗ A) ⊗ X ⟶ Z :=
  δ I B A ▷ X ≫ (α_ (I.obj B) (I.obj A) X).hom ≫ I.obj B ◁ s ≫ t

/-- The pure composition formula uses the two monoidal structure maps. -/
noncomputable def compPure {A B : S}
    (s : I.obj A ⊗ X ⟶ Y) (x : F.obj A) (t : I.obj B ⊗ Y ⟶ Z) (y : F.obj B) :
    Hom I F X Z :=
  of (B ⊗ A) (compositionCoefficient s t) (μ F B A (y ⊗ₜ[ℂ] x))

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- Pure composition is balanced on the left. -/
theorem compPure_balance_left {A A' B : S} (a : A ⟶ A')
    (s : I.obj A' ⊗ X ⟶ Y) (x : F.obj A) (t : I.obj B ⊗ Y ⟶ Z) (y : F.obj B) :
    compPure ((I.map a ▷ X) ≫ s) x t y = compPure s (F.map a x) t y := by
  have hs : compositionCoefficient ((I.map a ▷ X) ≫ s) t =
      (I.map (B ◁ a) ▷ X) ≫ compositionCoefficient s t := by
    simp only [compositionCoefficient, whiskerLeft_comp, Category.assoc]
    rw [← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc,
      δ_natural_right, comp_whiskerRight, Category.assoc]
  have hx := congrArg (fun f : F.obj B ⊗ F.obj A ⟶ F.obj (B ⊗ A') => f (y ⊗ₜ[ℂ] x))
    (μ_natural_right F B a)
  simp only [ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.whiskerLeft_apply] at hx
  rw [compPure, hs, of_balance]
  exact congrArg (of (B ⊗ A') (compositionCoefficient s t)) hx.symm

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- Pure composition is balanced on the right. -/
theorem compPure_balance_right {A B B' : S} (b : B ⟶ B')
    (s : I.obj A ⊗ X ⟶ Y) (x : F.obj A) (t : I.obj B' ⊗ Y ⟶ Z) (y : F.obj B) :
    compPure s x ((I.map b ▷ Y) ≫ t) y = compPure s x t (F.map b y) := by
  have ht : compositionCoefficient s ((I.map b ▷ Y) ≫ t) =
      (I.map (b ▷ A) ▷ X) ≫ compositionCoefficient s t := by
    simp only [compositionCoefficient]
    rw [whisker_exchange_assoc, ← associator_naturality_left_assoc, ← comp_whiskerRight_assoc,
      δ_natural_left, comp_whiskerRight, Category.assoc]
  have hy := congrArg (fun f : F.obj B ⊗ F.obj A ⟶ F.obj (B' ⊗ A) => f (y ⊗ₜ[ℂ] x))
    (μ_natural_left F b A)
  simp only [ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.whiskerRight_apply] at hy
  rw [compPure, ht, of_balance]
  exact congrArg (of (B' ⊗ A) (compositionCoefficient s t)) hy.symm

noncomputable def compWithPure {A : S}
    (s : I.obj A ⊗ X ⟶ Y) (x : F.obj A) : Hom I F Y Z →ₗ[ℂ] Hom I F X Z :=
  lift (fun B => LinearMap.mk₂ ℂ (fun t y => compPure s x t y)
    (by intros; simp [compPure, compositionCoefficient, of_add_left])
    (by intros; simp [compPure, compositionCoefficient, of_smul_left])
    (by intros; simp [compPure, TensorProduct.add_tmul, of_add_right])
    (by intros; simp [compPure, ← TensorProduct.smul_tmul', of_smul_right]))
    (by intros; exact compPure_balance_right _ s x _ _)

@[simp]
theorem compWithPure_of {A B : S}
    (s : I.obj A ⊗ X ⟶ Y) (x : F.obj A) (t : I.obj B ⊗ Y ⟶ Z) (y : F.obj B) :
    compWithPure s x (of B t y) = compPure s x t y :=
  lift_of _ (by intros; exact compPure_balance_right _ s x _ _) _ _ _

noncomputable def compositionFamily (A : S) :
    (I.obj A ⊗ X ⟶ Y) →ₗ[ℂ] (F.obj A) →ₗ[ℂ] Hom I F Y Z →ₗ[ℂ] Hom I F X Z :=
  LinearMap.mk₂ ℂ (fun s x => compWithPure (A := A) s x)
    (by intros; apply lift_unique; intros; simp [compPure, compositionCoefficient, of_add_left])
    (by intros; apply lift_unique; intros; simp [compPure, compositionCoefficient, of_smul_left])
    (by intros; apply lift_unique; intros; simp [compPure, TensorProduct.tmul_add, of_add_right])
    (by intros; apply lift_unique; intros; simp [compPure, TensorProduct.tmul_smul, of_smul_right])

theorem compositionFamily_balance {A B : S} (a : A ⟶ B) (s : I.obj B ⊗ X ⟶ Y) (x : F.obj A) :
    compositionFamily (Z := Z) A ((I.map a ▷ X) ≫ s) x = compositionFamily B s (F.map a x) := by
  apply lift_unique
  intro D t y
  simp only [compositionFamily, LinearMap.mk₂_apply, compWithPure_of]
  exact compPure_balance_left a s x t y

/-- Bilinear composition on the compact-opening coend. -/
noncomputable def comp : Hom I F X Y →ₗ[ℂ] Hom I F Y Z →ₗ[ℂ] Hom I F X Z :=
  lift compositionFamily compositionFamily_balance

/-- The composite of two pure coend arrows is the pure composite. -/
@[simp]
theorem comp_of {A B : S}
    (s : I.obj A ⊗ X ⟶ Y) (x : F.obj A) (t : I.obj B ⊗ Y ⟶ Z) (y : F.obj B) :
    comp (of A s x) (of B t y) = compPure s x t y := by
  have h := lift_of (compositionFamily (Z := Z)) compositionFamily_balance A s x
  change comp (of A s x) = compWithPure (Z := Z) s x at h
  rw [h, compWithPure_of]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
private theorem compositionCoefficient_assoc {A B D : S}
    (s : I.obj A ⊗ W ⟶ X) (t : I.obj B ⊗ X ⟶ Y) (v : I.obj D ⊗ Y ⟶ Z) :
    compositionCoefficient (compositionCoefficient s t) v =
      (I.map (α_ D B A).inv ▷ W) ≫ compositionCoefficient s (compositionCoefficient t v) := by
  simp only [compositionCoefficient, whiskerLeft_comp, Category.assoc]
  rw [← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    whisker_exchange_assoc (δ I D B) s, ← associator_naturality_left_assoc,
    associator_naturality_right_assoc, ← comp_whiskerRight_assoc,
    ← comp_whiskerRight_assoc]
  have h := Functor.OplaxMonoidal.associativity_inv I D B A
  have h' := congrArg (fun f => f ≫ (α_ (I.obj D) (I.obj B) (I.obj A)).hom) h
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h'
  simp only [h', comp_whiskerRight, Category.assoc, pentagon_assoc]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- Pure composition is associative. -/
theorem compPure_assoc {A B D : S}
    (s : I.obj A ⊗ W ⟶ X) (x : F.obj A)
    (t : I.obj B ⊗ X ⟶ Y) (y : F.obj B)
    (v : I.obj D ⊗ Y ⟶ Z) (z : F.obj D) :
    compPure (compositionCoefficient s t) (μ F B A (y ⊗ₜ[ℂ] x)) v z =
      compPure s x (compositionCoefficient t v) (μ F D B (z ⊗ₜ[ℂ] y)) := by
  have h := congrArg (fun f : F.obj D ⊗ (F.obj B ⊗ F.obj A) ⟶ F.obj ((D ⊗ B) ⊗ A) =>
    f (z ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] x))) (Functor.LaxMonoidal.associativity_inv F D B A)
  simp only [ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.whiskerLeft_apply,
    ModuleCat.MonoidalCategory.associator_inv_apply] at h
  rw [compPure, compositionCoefficient_assoc, of_balance, h]
  rfl

/-- Composition in the compact opening is associative. -/
theorem comp_assoc (f : Hom I F W X) (g : Hom I F X Y) (h : Hom I F Y Z) :
    comp (comp f g) h = comp f (comp g h) := by
  induction f using hom_induction with
  | zero => simp
  | add f f' hf hf' => simp [hf, hf']
  | pure A s x =>
    induction g using hom_induction with
    | zero => simp
    | add g g' hg hg' => simp [hg, hg']
    | pure B t y =>
      induction h using hom_induction with
      | zero => simp
      | add h h' hh hh' => simp only [map_add, hh, hh']
      | pure D v z =>
        simpa only [comp_of, compPure] using compPure_assoc s x t y v z

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- A morphism `X ⟶ Y` as a coefficient on the unit sector, through the unit of `I`. -/
def sourceCoefficient (f : X ⟶ Y) : I.obj (𝟙_ S) ⊗ X ⟶ Y :=
  η I ▷ X ≫ (λ_ X).hom ≫ f

/-- Place a source morphism in the trivial sector of the opening. -/
noncomputable def source (f : X ⟶ Y) : Hom I F X Y :=
  of (𝟙_ S) (sourceCoefficient f) (ε F (1 : ℂ))

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
private theorem compositionCoefficient_source_left {B : S} (s : W ⟶ X) (t : I.obj B ⊗ X ⟶ Y) :
    compositionCoefficient (sourceCoefficient s) t =
      (I.map (ρ_ B).hom ▷ W) ≫ I.obj B ◁ s ≫ t := by
  simp only [sourceCoefficient, compositionCoefficient, whiskerLeft_comp, Category.assoc]
  rw [← associator_naturality_middle_assoc, triangle_assoc, ← comp_whiskerRight_assoc,
    ← comp_whiskerRight_assoc, Category.assoc, Functor.OplaxMonoidal.right_unitality_hom]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
private theorem compositionCoefficient_source_right {A : S} (s : I.obj A ⊗ W ⟶ X) (t : X ⟶ Y) :
    compositionCoefficient s (sourceCoefficient t) =
      (I.map (λ_ A).hom ▷ W) ≫ s ≫ t := by
  simp only [sourceCoefficient, compositionCoefficient]
  rw [whisker_exchange_assoc (η I) s, ← associator_naturality_left_assoc,
    leftUnitor_naturality_assoc, leftUnitor_tensor_hom, ← comp_whiskerRight_assoc]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
    Functor.OplaxMonoidal.left_unitality_hom]

/-- Precomposing a pure arrow with a source arrow whiskers the source map. -/
theorem comp_source_of {B : S} (s : W ⟶ X) (t : I.obj B ⊗ X ⟶ Y) (y : F.obj B) :
    comp (source s) (of B t y) = of B (I.obj B ◁ s ≫ t) y := by
  have h := congrArg (fun f : F.obj B ⊗ 𝟙_ (ModuleCat ℂ) ⟶ F.obj B => f (y ⊗ₜ[ℂ] (1 : ℂ)))
    (Functor.LaxMonoidal.right_unitality F B)
  simp only [ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.whiskerLeft_apply,
    ModuleCat.MonoidalCategory.rightUnitor_hom_apply, one_smul] at h
  rw [source, comp_of, compPure, compositionCoefficient_source_left, of_balance, ← h]

/-- Postcomposing a pure arrow with a source arrow composes the source maps. -/
theorem comp_of_source {A : S} (s : I.obj A ⊗ W ⟶ X) (x : F.obj A) (t : X ⟶ Y) :
    comp (of A s x) (source t) = of A (s ≫ t) x := by
  have h := congrArg (fun f : 𝟙_ (ModuleCat ℂ) ⊗ F.obj A ⟶ F.obj A => f ((1 : ℂ) ⊗ₜ[ℂ] x))
    (Functor.LaxMonoidal.left_unitality F A)
  simp only [ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.whiskerRight_apply,
    ModuleCat.MonoidalCategory.leftUnitor_hom_apply, one_smul] at h
  rw [source, comp_of, compPure, compositionCoefficient_source_right, of_balance, ← h]

/-- The inclusion of source arrows preserves composition. -/
theorem source_comp (f : W ⟶ X) (g : X ⟶ Y) :
    comp (source (I := I) (F := F) f) (source g) = source (f ≫ g) := by
  conv_lhs => rw [show source (I := I) (F := F) f = of (𝟙_ S) (sourceCoefficient f) (ε F (1 : ℂ)) from rfl]
  rw [comp_of_source]
  simp only [source, sourceCoefficient, Category.assoc]

/-- The source identity is a left identity for composition. -/
theorem id_comp (f : Hom I F X Y) : comp (source (𝟙 X)) f = f := by
  induction f using hom_induction with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | pure A s x => simp [comp_source_of]

/-- The source identity is a right identity for composition. -/
theorem comp_id (f : Hom I F X Y) : comp f (source (𝟙 Y)) = f := by
  induction f using hom_induction with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | pure A s x => simp [comp_of_source]

/-- The category of the algebraic opening has the same objects as the source. -/
def Opened (_ : S ⥤ C) (_ : S ⥤ ModuleCat.{0} ℂ) := C

noncomputable instance : Category (Opened I F) where
  Hom X Y := Hom I F (show C from X) (show C from Y)
  id X := source (𝟙 (show C from X))
  comp f g := comp f g
  id_comp f := id_comp f
  comp_id f := comp_id f
  assoc f g h := comp_assoc f g h

variable (I F) in
/-- The source functor sends arrows to their trivial-sector representatives. -/
noncomputable def inclusion : C ⥤ Opened I F where
  obj X := X
  map f := source f
  map_id _ := rfl
  map_comp f g := (source_comp (I := I) (F := F) f g).symm

noncomputable instance : Preadditive (Opened I F) where
  homGroup X Y := inferInstanceAs (AddCommGroup (Hom I F (show C from X) (show C from Y)))
  add_comp X Y Z f g h :=
    congrArg (fun m : Hom I F (show C from Y) (show C from Z) →ₗ[ℂ]
        Hom I F (show C from X) (show C from Z) => m h)
      (map_add comp (show Hom I F (show C from X) (show C from Y) from f) g)
  comp_add X Y Z f g h :=
    map_add (comp (X := show C from X) (Y := show C from Y) (Z := show C from Z) f)
      (show Hom I F (show C from Y) (show C from Z) from g) h

noncomputable instance : Linear ℂ (Opened I F) where
  homModule X Y := inferInstanceAs (Module ℂ (Hom I F (show C from X) (show C from Y)))
  smul_comp X Y Z c f g :=
    congrArg (fun m : Hom I F (show C from Y) (show C from Z) →ₗ[ℂ]
        Hom I F (show C from X) (show C from Z) => m g)
      (map_smul comp c (show Hom I F (show C from X) (show C from Y) from f))
  comp_smul X Y Z f c g :=
    map_smul (comp (X := show C from X) (Y := show C from Y) (Z := show C from Z) f) c
      (show Hom I F (show C from Y) (show C from Z) from g)

/-- The inclusion of source arrows is additive. -/
theorem source_add (f g : X ⟶ Y) :
    source (I := I) (F := F) (f + g) = source f + source g := by
  simp [source, sourceCoefficient, Preadditive.comp_add, of_add_left]

/-- The inclusion of source arrows is linear. -/
theorem source_smul (z : ℂ) (f : X ⟶ Y) :
    source (I := I) (F := F) (z • f) = z • source f := by
  simp [source, sourceCoefficient, of_smul_left]

instance : (inclusion I F).Additive where
  map_add := by
    intro X Y f g
    exact source_add (I := I) (F := F) f g

instance : (inclusion I F).Linear ℂ where
  map_smul f z := source_smul (I := I) (F := F) z f

end SymPlGH.CompactOpening
