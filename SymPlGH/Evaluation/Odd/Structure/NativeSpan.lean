module

public import SymPlGH.Evaluation.Odd.Chains.ChainData
public import SymPlGH.Decision.Spaces.Pair.BimFunctor
public import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# The native span of an actual class (Section 44)

Section 44 (the ambient arrows between products of `W` and `Wᵛ` are the bimodule maps in the linear span of the
native diagrams on the underlying legs, and the arrows of the natural category are ambient arrows), Lemma 15.17 (the
actual maps, with adjoints, tensor products, dualities, composites, linear spans and subobjects, form a symmetric
verification category).

* `ActualClass.span`: **the native maps between two objects**, the linear span of the actual maps; it contains the
  identities and the structure maps and their inverses, and is closed under composition, whiskering, tensor products
  and adjoints (`comp_mem_span`, `whiskerLeft_mem_span`, `whiskerRight_mem_span`, `tensorHom_mem_span`,
  `adjoint_mem_span`);
* `NativeSpan act`: **the native span of an actual class**, the objects of `C` with the native maps as maps, a
  `ℂ`-linear monoidal category with the dagger of `C` (`NativeSpan.dagger`), the actual class read on it
  (`NativeSpan.nativeAct`, of whole finite type with `act`: `NativeSpan.nativeAct_finite`), and the faithful inclusion
  into `C` (`NativeSpan.incl`), which keeps the underlying maps;
* `BimFunctor.native`: a realization of `C` read on the native span, with the same objects and maps.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Chains

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

namespace ActualClass

variable (act : ActualClass d)

/-- **The native maps between two objects**: the linear span of the actual maps. -/
def span (X Y : C) : Submodule ℂ (X ⟶ Y) := Submodule.span ℂ {f | f ∈ act.actual}

variable {act}

/-- Actual maps lie in their native span. -/
theorem mem_span {X Y : C} {f : X ⟶ Y} (hf : f ∈ act.actual) : f ∈ act.span X Y :=
  Submodule.subset_span hf

/-- **The native maps are closed under composition.** -/
theorem comp_mem_span {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : f ∈ act.span X Y) (hg : g ∈ act.span Y Z) :
    f ≫ g ∈ act.span X Z := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    induction hg using Submodule.span_induction with
    | mem g hg => exact mem_span (act.comp_mem hf hg)
    | zero => rw [Limits.comp_zero]; exact Submodule.zero_mem _
    | add g g' _ _ h h' => rw [Preadditive.comp_add]; exact Submodule.add_mem _ h h'
    | smul c g _ h => rw [Linear.comp_smul]; exact Submodule.smul_mem _ c h
  | zero => rw [Limits.zero_comp]; exact Submodule.zero_mem _
  | add f f' _ _ h h' => rw [Preadditive.add_comp]; exact Submodule.add_mem _ h h'
  | smul c f _ h => rw [Linear.smul_comp]; exact Submodule.smul_mem _ c h

/-- **The native maps are closed under whiskering on the left.** -/
theorem whiskerLeft_mem_span (X : C) {Y Z : C} {f : Y ⟶ Z} (hf : f ∈ act.span Y Z) :
    X ◁ f ∈ act.span (X ⊗ Y) (X ⊗ Z) := by
  induction hf using Submodule.span_induction with
  | mem f hf => exact mem_span (act.whiskerLeft_mem X hf)
  | zero => rw [MonoidalPreadditive.whiskerLeft_zero]; exact Submodule.zero_mem _
  | add f f' _ _ h h' => rw [MonoidalPreadditive.whiskerLeft_add]; exact Submodule.add_mem _ h h'
  | smul c f _ h => rw [MonoidalLinear.whiskerLeft_smul]; exact Submodule.smul_mem _ c h

/-- **The native maps are closed under whiskering on the right.** -/
theorem whiskerRight_mem_span {X Y : C} (Z : C) {f : X ⟶ Y} (hf : f ∈ act.span X Y) :
    f ▷ Z ∈ act.span (X ⊗ Z) (Y ⊗ Z) := by
  induction hf using Submodule.span_induction with
  | mem f hf => exact mem_span (act.whiskerRight_mem Z hf)
  | zero => rw [MonoidalPreadditive.zero_whiskerRight]; exact Submodule.zero_mem _
  | add f f' _ _ h h' => rw [MonoidalPreadditive.add_whiskerRight]; exact Submodule.add_mem _ h h'
  | smul c f _ h => rw [MonoidalLinear.smul_whiskerRight]; exact Submodule.smul_mem _ c h

/-- **The native maps are closed under tensor products.** -/
theorem tensorHom_mem_span {X Y X' Y' : C} {f : X ⟶ Y} {g : X' ⟶ Y'} (hf : f ∈ act.span X Y)
    (hg : g ∈ act.span X' Y') : f ⊗ₘ g ∈ act.span (X ⊗ X') (Y ⊗ Y') := by
  rw [tensorHom_def]
  exact comp_mem_span (whiskerRight_mem_span _ hf) (whiskerLeft_mem_span _ hg)

/-- **The native maps are closed under adjoints.** -/
theorem adjoint_mem_span {X Y : C} {f : X ⟶ Y} (hf : f ∈ act.span X Y) : d.adjoint f ∈ act.span Y X := by
  induction hf using Submodule.span_induction with
  | mem f hf => exact mem_span (act.adjoint_mem hf)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add f f' _ _ h h' => rw [map_add]; exact Submodule.add_mem _ h h'
  | smul c f _ h => rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ h

/-- Inverse associators are actual. -/
theorem associator_inv_mem (X Y Z : C) : (α_ X Y Z).inv ∈ act.actual := by
  rw [← d.adjoint_associator]
  exact act.adjoint_mem (act.associator_mem X Y Z)

/-- Inverse left unitors are actual. -/
theorem leftUnitor_inv_mem (X : C) : (λ_ X).inv ∈ act.actual := by
  rw [← d.adjoint_leftUnitor]
  exact act.adjoint_mem (act.leftUnitor_mem X)

/-- Inverse right unitors are actual. -/
theorem rightUnitor_inv_mem (X : C) : (ρ_ X).inv ∈ act.actual := by
  rw [← d.adjoint_rightUnitor]
  exact act.adjoint_mem (act.rightUnitor_mem X)

end ActualClass

/-- **The native span of an actual class**: the objects of `C`, with the native maps (the linear spans of the actual
maps) as maps. -/
@[nolint unusedArguments]
def NativeSpan (_act : ActualClass d) : Type u := C

namespace NativeSpan

variable {act : ActualClass d}

/-- The object of `C` of an object of the native span. -/
abbrev obj (X : NativeSpan act) : C := X

/-- An object of `C` as an object of the native span. -/
abbrev of (act : ActualClass d) (X : C) : NativeSpan act := X

/-- The category structure on the native span. -/
instance category : Category.{v} (NativeSpan act) where
  Hom X Y := ↥(act.span X.obj Y.obj)
  id X := ⟨𝟙 X.obj, ActualClass.mem_span (act.id_mem _)⟩
  comp f g := ⟨f.1 ≫ g.1, ActualClass.comp_mem_span f.2 g.2⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- Maps of the native span are determined by their underlying maps. -/
@[ext]
theorem hom_ext {X Y : NativeSpan act} {f g : X ⟶ Y} (h : f.1 = g.1) : f = g := Subtype.ext h

/-- The underlying map of an identity of the native span is the identity of the underlying object. -/
@[simp] theorem id_val (X : NativeSpan act) : (𝟙 X : X ⟶ X).1 = 𝟙 X.obj := rfl

/-- The underlying map of a composite in the native span is the composite of the underlying maps. -/
@[simp] theorem comp_val {X Y Z : NativeSpan act} (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).1 = f.1 ≫ g.1 := rfl

/-- **A native map** of `C` as a map of the native span. -/
abbrev homMk {X Y : NativeSpan act} (f : X.obj ⟶ Y.obj) (hf : f ∈ act.span X.obj Y.obj) : X ⟶ Y := ⟨f, hf⟩

/-- **The inclusion of the native span**: the identity on objects and the underlying maps. -/
@[simps]
def incl (act : ActualClass d) : NativeSpan act ⥤ C where
  obj X := X.obj
  map f := f.1

instance : (incl act).Faithful := ⟨fun h => Subtype.ext h⟩

/-- `NativeSpan act` is a preadditive category. -/
instance preadditive : Preadditive (NativeSpan act) where
  homGroup X Y := inferInstanceAs (AddCommGroup ↥(act.span X.obj Y.obj))
  add_comp _ _ _ f f' g := Subtype.ext (Preadditive.add_comp _ _ _ f.1 f'.1 g.1)
  comp_add _ _ _ f g g' := Subtype.ext (Preadditive.comp_add _ _ _ f.1 g.1 g'.1)

/-- The underlying map of a sum in the native span is the sum of the underlying maps. -/
@[simp] theorem add_val {X Y : NativeSpan act} (f g : X ⟶ Y) : (f + g).1 = f.1 + g.1 := rfl

/-- The underlying map of zero in the native span is zero. -/
@[simp] theorem zero_val (X Y : NativeSpan act) : (0 : X ⟶ Y).1 = 0 := rfl

/-- `NativeSpan act` is a `ℂ`-linear category. -/
instance linear : Linear ℂ (NativeSpan act) where
  homModule X Y := inferInstanceAs (Module ℂ ↥(act.span X.obj Y.obj))
  smul_comp _ _ _ c f g := Subtype.ext (Linear.smul_comp _ _ _ c f.1 g.1)
  comp_smul _ _ _ f c g := Subtype.ext (Linear.comp_smul _ _ _ f.1 c g.1)

/-- The underlying map of a scalar multiple in the native span is the scalar multiple of the
    underlying map. -/
@[simp] theorem smul_val {X Y : NativeSpan act} (c : ℂ) (f : X ⟶ Y) : (c • f).1 = c • f.1 := rfl

/-- The tensor product, unit and structure morphisms on `NativeSpan act`. -/
instance monoidalStruct : MonoidalCategoryStruct (NativeSpan act) where
  tensorObj X Y := of act (X.obj ⊗ Y.obj)
  whiskerLeft X _ _ f := ⟨X.obj ◁ f.1, ActualClass.whiskerLeft_mem_span _ f.2⟩
  whiskerRight f Y := ⟨f.1 ▷ Y.obj, ActualClass.whiskerRight_mem_span _ f.2⟩
  tensorHom f g := ⟨f.1 ⊗ₘ g.1, ActualClass.tensorHom_mem_span f.2 g.2⟩
  tensorUnit := of act (𝟙_ C)
  associator X Y Z :=
    { hom := ⟨(α_ X.obj Y.obj Z.obj).hom, ActualClass.mem_span (act.associator_mem _ _ _)⟩
      inv := ⟨(α_ X.obj Y.obj Z.obj).inv, ActualClass.mem_span (ActualClass.associator_inv_mem _ _ _)⟩
      hom_inv_id := Subtype.ext (Iso.hom_inv_id _)
      inv_hom_id := Subtype.ext (Iso.inv_hom_id _) }
  leftUnitor X :=
    { hom := ⟨(λ_ X.obj).hom, ActualClass.mem_span (act.leftUnitor_mem _)⟩
      inv := ⟨(λ_ X.obj).inv, ActualClass.mem_span (ActualClass.leftUnitor_inv_mem _)⟩
      hom_inv_id := Subtype.ext (Iso.hom_inv_id _)
      inv_hom_id := Subtype.ext (Iso.inv_hom_id _) }
  rightUnitor X :=
    { hom := ⟨(ρ_ X.obj).hom, ActualClass.mem_span (act.rightUnitor_mem _)⟩
      inv := ⟨(ρ_ X.obj).inv, ActualClass.mem_span (ActualClass.rightUnitor_inv_mem _)⟩
      hom_inv_id := Subtype.ext (Iso.hom_inv_id _)
      inv_hom_id := Subtype.ext (Iso.inv_hom_id _) }

/-- The underlying map of a left whiskering in the native span is the left whiskering of the
    underlying map. -/
@[simp] theorem whiskerLeft_val (X : NativeSpan act) {Y Z : NativeSpan act} (f : Y ⟶ Z) :
    (X ◁ f).1 = X.obj ◁ f.1 := rfl

/-- The underlying map of a right whiskering in the native span is the right whiskering of the
    underlying map. -/
@[simp] theorem whiskerRight_val {X Y : NativeSpan act} (f : X ⟶ Y) (Z : NativeSpan act) :
    (f ▷ Z).1 = f.1 ▷ Z.obj := rfl

/-- The underlying map of a tensor product in the native span is the tensor product of the
    underlying maps. -/
@[simp] theorem tensorHom_val {X Y X' Y' : NativeSpan act} (f : X ⟶ Y) (g : X' ⟶ Y') :
    (f ⊗ₘ g).1 = f.1 ⊗ₘ g.1 := rfl

/-- The underlying map of the associator of the native span is the associator of the underlying
    objects. -/
@[simp] theorem associator_hom_val (X Y Z : NativeSpan act) : (α_ X Y Z).hom.1 = (α_ X.obj Y.obj Z.obj).hom := rfl

/-- The underlying map of the inverse associator of the native span is the inverse associator of
    the underlying objects. -/
@[simp] theorem associator_inv_val (X Y Z : NativeSpan act) : (α_ X Y Z).inv.1 = (α_ X.obj Y.obj Z.obj).inv := rfl

/-- The underlying map of the left unitor of the native span is the left unitor of the underlying
    object. -/
@[simp] theorem leftUnitor_hom_val (X : NativeSpan act) : (λ_ X).hom.1 = (λ_ X.obj).hom := rfl

/-- The underlying map of the inverse left unitor of the native span is the inverse left unitor of
    the underlying object. -/
@[simp] theorem leftUnitor_inv_val (X : NativeSpan act) : (λ_ X).inv.1 = (λ_ X.obj).inv := rfl

/-- The underlying map of the right unitor of the native span is the right unitor of the underlying
    object. -/
@[simp] theorem rightUnitor_hom_val (X : NativeSpan act) : (ρ_ X).hom.1 = (ρ_ X.obj).hom := rfl

/-- The underlying map of the inverse right unitor of the native span is the inverse right unitor
    of the underlying object. -/
@[simp] theorem rightUnitor_inv_val (X : NativeSpan act) : (ρ_ X).inv.1 = (ρ_ X.obj).inv := rfl

/-- The monoidal structure on `NativeSpan act`. -/
instance monoidal : MonoidalCategory (NativeSpan act) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := by intro X Y; ext; exact id_tensorHom_id X.obj Y.obj)
    (id_tensorHom := by intro X Y₁ Y₂ f; ext; exact id_tensorHom X.obj f.1)
    (tensorHom_id := by intro X₁ X₂ f Y; ext; exact tensorHom_id f.1 Y.obj)
    (tensorHom_comp_tensorHom := by
      intro X₁ Y₁ Z₁ X₂ Y₂ Z₂ f₁ f₂ g₁ g₂; ext; exact tensorHom_comp_tensorHom f₁.1 f₂.1 g₁.1 g₂.1)
    (associator_naturality := by
      intro X₁ X₂ X₃ Y₁ Y₂ Y₃ f₁ f₂ f₃; ext; exact associator_naturality f₁.1 f₂.1 f₃.1)
    (leftUnitor_naturality := by
      intro X Y f
      ext
      simp only [comp_val, tensorHom_val, leftUnitor_hom_val, id_val]
      monoidal)
    (rightUnitor_naturality := by
      intro X Y f
      ext
      simp only [comp_val, tensorHom_val, rightUnitor_hom_val, id_val]
      monoidal)
    (pentagon := by
      intro W X Y Z
      ext
      simp only [comp_val, tensorHom_val, associator_hom_val, id_val]
      monoidal)
    (triangle := by
      intro X Y
      ext
      simp only [comp_val, tensorHom_val, associator_hom_val, leftUnitor_hom_val, rightUnitor_hom_val, id_val]
      monoidal)

/-- The tensor product on `NativeSpan act` is additive in each variable. -/
instance monoidalPreadditive : MonoidalPreadditive (NativeSpan act) where
  whiskerLeft_zero := by intros; ext; exact MonoidalPreadditive.whiskerLeft_zero
  zero_whiskerRight := by intros; ext; exact MonoidalPreadditive.zero_whiskerRight
  whiskerLeft_add := by intros; ext; exact MonoidalPreadditive.whiskerLeft_add _ _
  add_whiskerRight := by intros; ext; exact MonoidalPreadditive.add_whiskerRight _ _

/-- The tensor product on `NativeSpan act` is `ℂ`-linear in each variable. -/
instance monoidalLinear : MonoidalLinear ℂ (NativeSpan act) where
  whiskerLeft_smul := by intro X Y Z r f; ext; exact MonoidalLinear.whiskerLeft_smul X.obj r f.1
  smul_whiskerRight := by intro r Y Z f X; ext; exact MonoidalLinear.smul_whiskerRight r f.1 X.obj

variable (act) in
/-- **The dagger of the native span**: the adjoint of `C` on the native maps. -/
def dagger : MonoidalDagger (NativeSpan act) where
  adjoint :=
    { toFun := fun f => ⟨d.adjoint f.1, ActualClass.adjoint_mem_span f.2⟩
      map_add' := fun f g => Subtype.ext (map_add d.adjoint f.1 g.1)
      map_smul' := fun c f => Subtype.ext (map_smulₛₗ d.adjoint c f.1) }
  adjoint_adjoint f := Subtype.ext (d.adjoint_adjoint f.1)
  adjoint_comp f g := Subtype.ext (d.adjoint_comp f.1 g.1)
  adjoint_id X := Subtype.ext (d.adjoint_id X.obj)
  adjoint_whiskerLeft X _ _ f := Subtype.ext (d.adjoint_whiskerLeft X.obj f.1)
  adjoint_whiskerRight f X := Subtype.ext (d.adjoint_whiskerRight f.1 X.obj)
  adjoint_associator X Y Z := Subtype.ext (d.adjoint_associator X.obj Y.obj Z.obj)
  adjoint_leftUnitor X := Subtype.ext (d.adjoint_leftUnitor X.obj)
  adjoint_rightUnitor X := Subtype.ext (d.adjoint_rightUnitor X.obj)

/-- The underlying map of an adjoint in the native span is the adjoint of the underlying map. -/
@[simp] theorem adjoint_val {X Y : NativeSpan act} (f : X ⟶ Y) : ((dagger act).adjoint f).1 = d.adjoint f.1 := rfl

variable (act) in
/-- **The actual class read on the native span**: the native maps whose underlying map is actual. -/
def nativeAct : ActualClass (dagger act) where
  actual := fun {_ _} => {f | f.1 ∈ act.actual}
  id_mem X := act.id_mem X.obj
  comp_mem hf hg := act.comp_mem hf hg
  whiskerLeft_mem X _ _ _ hf := act.whiskerLeft_mem X.obj hf
  whiskerRight_mem Z hf := act.whiskerRight_mem Z.obj hf
  adjoint_mem hf := act.adjoint_mem hf
  associator_mem X Y Z := act.associator_mem X.obj Y.obj Z.obj
  leftUnitor_mem X := act.leftUnitor_mem X.obj
  rightUnitor_mem X := act.rightUnitor_mem X.obj

/-- An actual map of `C` as an actual map of the native span. -/
abbrev actualMk {X Y : NativeSpan act} (f : X.obj ⟶ Y.obj) (hf : f ∈ act.actual) : X ⟶ Y :=
  ⟨f, ActualClass.mem_span hf⟩

/-- **The actual class read on the native span has whole finite type** when `act` has: the rays of the native span
are carried injectively to rays of `C` by the underlying maps. -/
theorem nativeAct_finite (h : ActualFiniteRays act) : ActualFiniteRays (nativeAct act) := by
  intro X Y
  refine (Set.Finite.preimage (Submodule.map_injective_of_injective
    (act.span X.obj Y.obj).injective_subtype).injOn (h X.obj Y.obj)).subset ?_
  rintro L ⟨f, hf, hf0, rfl⟩
  refine ⟨f.1, hf, fun h0 => hf0 (Subtype.ext h0), ?_⟩
  rw [Submodule.map_span, Set.image_singleton]
  rfl

end NativeSpan

end SymPlGH.Evaluation.Odd.Structure

namespace SymPlGH.Decision.Spaces.Pair.BimFunctor

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **A realization read on the native span of an actual class**: the same objects, maps, tensorators and unit. -/
def native (G : BimFunctor d F) (act : ActualClass d) : BimFunctor (NativeSpan.dagger act) F where
  obj X := G.obj X.obj
  map {X Y} := G.map.comp (act.span X.obj Y.obj).subtype
  injective h := Subtype.ext (G.injective h)
  map_id X := G.map_id X.obj
  map_comp f g := G.map_comp f.1 g.1
  map_adjoint f := G.map_adjoint f.1
  μ X Y := G.μ X.obj Y.obj
  μ_unitary X Y := G.μ_unitary X.obj Y.obj
  ε := G.ε
  ε_unitary := G.ε_unitary
  map_tensor f g := G.map_tensor f.1 g.1
  map_associator X Y Z := G.map_associator X.obj Y.obj Z.obj
  map_leftUnitor X := G.map_leftUnitor X.obj
  map_rightUnitor X := G.map_rightUnitor X.obj

/-- The native functor sends an object of the native span to the image of its object. -/
@[simp] theorem native_obj (G : BimFunctor d F) (act : ActualClass d) (X : NativeSpan act) :
    (G.native act).obj X = G.obj X.obj := rfl

/-- The native functor sends a map of the native span to the image of its underlying map. -/
@[simp] theorem native_map (G : BimFunctor d F) (act : ActualClass d) {X Y : NativeSpan act} (f : X ⟶ Y) :
    (G.native act).map f = G.map f.1 := rfl

end SymPlGH.Decision.Spaces.Pair.BimFunctor
