module

public import SymPlGH.Evaluation.Symmetric.ObjectPassage
public import SymPlGH.Evaluation.Symmetric.Extension
public import SymPlGH.Evaluation.Symmetric.GradeAssembly

/-!
# Passages of an included range past the generated maps with the extras

See Section 17. In the ranges with the extras, the included
words `extWord W` (the words of strands of `F₁`) are the words of `F₂`; every generated matrix of
`F₂` between two words is a map between them (`extMap`). A range `Y` of `F₁` passes an included
word by the inclusion of its braiding (`inclPassage`). It passes every generated map of `F₁`
(naturality of the braiding, `passes_lift`); if it passes the extras (`PassesExtras`), it passes
every generated map with the extras (`passes_extMap`): the passed matrices form a subspace closed
under composition, tensor products (the hexagon) and adjoints (unitary braiding). Passing the
extras is inherited by retracts, tensor products and the unit.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces CodeOpeningData
open scoped Kronecker Matrix

variable {F₁ : Alphabet Unit} (Φ : TypedFamily F₁) (E : Word Unit → Word Unit → Type)
  (t : ∀ {X Y : Word Unit}, E X Y → Word.Mat F₁.dim X Y)

/-- An included word: a word of strands as a range with the extras. -/
abbrev extWord (W : Word Unit) : ExtRanges (extendAlphabet F₁ E t) :=
  (rangeInclusion E t Φ).obj (strictWord Φ W)

/-- The lifted arrow of a word identity is the identity on the lifted word. -/
theorem liftHom_wordP' (W : Word Unit) :
    liftHom E t (wordP (F₁ := F₁) W) = 𝟙 (liftObj E t ⟨W⟩) := by
  apply Obj.read_injective
  rw [read_liftHom, wordP_eq]
  rfl

/-- A generated matrix with the extras as a map between included words. -/
def extMap {A B : Word Unit} (m : Word.Mat (extendAlphabet F₁ E t).dim A B)
    (hm : m ∈ (extendAlphabet F₁ E t).homSpan A B) : extWord Φ E t A ⟶ extWord Φ E t B :=
  ObjectProperty.homMk ⟨Obj.ofMem (F := extendAlphabet F₁ E t) (X := ⟨A⟩) (Y := ⟨B⟩) m hm, by
    change liftHom E t (wordP (F₁ := F₁) A) ≫ Obj.ofMem (F := extendAlphabet F₁ E t) (X := ⟨A⟩) (Y := ⟨B⟩) m hm ≫
      liftHom E t (wordP (F₁ := F₁) B) = Obj.ofMem (F := extendAlphabet F₁ E t) (X := ⟨A⟩) (Y := ⟨B⟩) m hm
    rw [liftHom_wordP', liftHom_wordP', Category.id_comp, Category.comp_id]⟩

variable {Φ E t}

/-- Maps of extended words with the same reading are equal. -/
theorem extMap_ext {A B : Word Unit} {f g : extWord Φ E t A ⟶ extWord Φ E t B}
    (h : Obj.read f.hom.f = Obj.read g.hom.f) : f = g :=
  ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ (Obj.read_injective h))

/-- Every map between included words is the map of its matrix. -/
theorem eq_extMap {A B : Word Unit} (f : extWord Φ E t A ⟶ extWord Φ E t B) :
    f = extMap Φ E t (f.hom.f.1 : Word.Mat (extendAlphabet F₁ E t).dim A B) f.hom.f.2 :=
  extMap_ext rfl

/-- The extended map of a product is the composite of the extended maps. -/
theorem extMap_comp {A B D : Word Unit} {g : Word.Mat (extendAlphabet F₁ E t).dim A B} {h : Word.Mat (extendAlphabet F₁ E t).dim B D}
    (hg : g ∈ (extendAlphabet F₁ E t).homSpan A B) (hh : h ∈ (extendAlphabet F₁ E t).homSpan B D)
    (hhg : h * g ∈ (extendAlphabet F₁ E t).homSpan A D) :
    extMap Φ E t (h * g) hhg = extMap Φ E t g hg ≫ extMap Φ E t h hh :=
  extMap_ext rfl

/-- The extended map of a Kronecker product is the tensor of the extended maps. -/
theorem extMap_tensor {A B A' B' : Word Unit} {g : Word.Mat (extendAlphabet F₁ E t).dim A B} {h : Word.Mat (extendAlphabet F₁ E t).dim A' B'}
    (hg : g ∈ (extendAlphabet F₁ E t).homSpan A B) (hh : h ∈ (extendAlphabet F₁ E t).homSpan A' B')
    (hgh : (g ⊗ₖ h : Word.Mat (extendAlphabet F₁ E t).dim (.tensor A A') (.tensor B B')) ∈
      (extendAlphabet F₁ E t).homSpan (.tensor A A') (.tensor B B')) :
    extMap Φ E t (A := .tensor A A') (B := .tensor B B') (g ⊗ₖ h) hgh =
      extMap Φ E t g hg ⊗ₘ extMap Φ E t h hh :=
  extMap_ext rfl

/-- The extended map of an adjoint is the adjoint of the extended map. -/
theorem extMap_adjoint {A B : Word Unit} {g : Word.Mat (extendAlphabet F₁ E t).dim A B}
    (hg : g ∈ (extendAlphabet F₁ E t).homSpan A B)
    (hgh : gᴴ ∈ (extendAlphabet F₁ E t).homSpan B A) :
    extMap Φ E t gᴴ hgh = (extRangeDagger (extendAlphabet F₁ E t)).adjoint (extMap Φ E t g hg) :=
  extMap_ext rfl

/-- The extended map of a sum is the sum of the extended maps. -/
theorem extMap_add {A B : Word Unit} {g h : Word.Mat (extendAlphabet F₁ E t).dim A B}
    (hg : g ∈ (extendAlphabet F₁ E t).homSpan A B) (hh : h ∈ (extendAlphabet F₁ E t).homSpan A B)
    (hgh : g + h ∈ (extendAlphabet F₁ E t).homSpan A B) :
    extMap Φ E t (g + h) hgh = extMap Φ E t g hg + extMap Φ E t h hh :=
  extMap_ext rfl

/-- The extended map is homogeneous. -/
theorem extMap_smul {A B : Word Unit} (c : ℂ) {g : Word.Mat (extendAlphabet F₁ E t).dim A B}
    (hg : g ∈ (extendAlphabet F₁ E t).homSpan A B)
    (hcg : c • g ∈ (extendAlphabet F₁ E t).homSpan A B) :
    extMap Φ E t (c • g) hcg = c • extMap Φ E t g hg :=
  extMap_ext rfl

/-- The extended map of zero is zero. -/
theorem extMap_zero {A B : Word Unit} (h0 : (0 : Word.Mat (extendAlphabet F₁ E t).dim A B) ∈
    (extendAlphabet F₁ E t).homSpan A B) : extMap Φ E t (0 : Word.Mat (extendAlphabet F₁ E t).dim A B) h0 = 0 :=
  extMap_ext rfl

/-- A generated map of `F₁` is the included map of ranges. -/
theorem extMap_lift {A B : Word Unit} {m : Word.Mat F₁.dim A B} (hm : m ∈ F₁.homSpan A B) :
    extMap Φ E t m (homSpan_le_extend A B hm) =
      (rangeInclusion E t Φ).map (genMap (Φ := Φ) (Obj.ofMem (X := ⟨A⟩) (Y := ⟨B⟩) m hm)) :=
  extMap_ext rfl

section Inclusion

variable (Φ E t)

/-- The range inclusion preserves left whiskering. -/
theorem incl_whiskerLeft (Z : Φ.Ranges) {Y Y' : Φ.Ranges} (f : Y ⟶ Y') :
    (rangeInclusion E t Φ).obj Z ◁ (rangeInclusion E t Φ).map f =
      (rangeInclusion E t Φ).map (Z ◁ f) :=
  ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ rfl)

/-- The range inclusion preserves right whiskering. -/
theorem incl_whiskerRight {Y Y' : Φ.Ranges} (f : Y ⟶ Y') (Z : Φ.Ranges) :
    (rangeInclusion E t Φ).map f ▷ (rangeInclusion E t Φ).obj Z =
      (rangeInclusion E t Φ).map (f ▷ Z) :=
  ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ rfl)

/-- The range inclusion preserves the associator. -/
theorem incl_associator_hom (X Y Z : Φ.Ranges) :
    (α_ ((rangeInclusion E t Φ).obj X) ((rangeInclusion E t Φ).obj Y)
      ((rangeInclusion E t Φ).obj Z)).hom = (rangeInclusion E t Φ).map (α_ X Y Z).hom :=
  ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ rfl)

/-- The range inclusion carries the inverse associator to the inverse associator. -/
theorem incl_associator_inv (X Y Z : Φ.Ranges) :
    (α_ ((rangeInclusion E t Φ).obj X) ((rangeInclusion E t Φ).obj Y)
      ((rangeInclusion E t Φ).obj Z)).inv = (rangeInclusion E t Φ).map (α_ X Y Z).inv :=
  ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ rfl)

/-- The range inclusion preserves the left unitor. -/
theorem incl_leftUnitor_hom (X : Φ.Ranges) :
    (λ_ ((rangeInclusion E t Φ).obj X)).hom = (rangeInclusion E t Φ).map (λ_ X).hom :=
  ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ rfl)

/-- The range inclusion carries the inverse right unitor to the inverse right unitor. -/
theorem incl_rightUnitor_inv (X : Φ.Ranges) :
    (ρ_ ((rangeInclusion E t Φ).obj X)).inv = (rangeInclusion E t Φ).map (ρ_ X).inv :=
  ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ rfl)

end Inclusion

variable (Φ E t)

/-- The passage of a range past an included range: the inclusion of the braiding. -/
def inclPassage (Y Z : Φ.Ranges) :
    (rangeInclusion E t Φ).obj Y ⊗ (rangeInclusion E t Φ).obj Z ≅
      (rangeInclusion E t Φ).obj Z ⊗ (rangeInclusion E t Φ).obj Y :=
  (rangeInclusion E t Φ).mapIso (β_ Y Z)

variable {Φ E t}

/-- The included passage is unitary. -/
theorem inclPassage_unitary (Y Z : Φ.Ranges) :
    (extRangeDagger (extendAlphabet F₁ E t)).adjoint (inclPassage Φ E t Y Z).hom =
      (inclPassage Φ E t Y Z).inv :=
  (rangeInclusion_adjoint E t Φ (β_ Y Z).hom).trans
    (congrArg (rangeInclusion E t Φ).map (Φ.range_braiding_unitary Y Z))

/-- The included passage past a tensor product is the tensor passage. -/
theorem inclPassage_tensor (Y A B : Φ.Ranges) :
    inclPassage Φ E t Y (A ⊗ B) = tensorPassage _ (inclPassage Φ E t Y A) (inclPassage Φ E t Y B) := by
  apply Iso.ext
  have h := congrArg (rangeInclusion E t Φ).map (BraidedCategory.braiding_tensor_right_hom Y A B)
  simp only [Functor.map_comp] at h
  rw [← incl_associator_inv, ← incl_whiskerRight, ← incl_associator_hom, ← incl_whiskerLeft,
    ← incl_associator_inv] at h
  exact h

/-- The included passage of a tensor product is the left tensor passage. -/
theorem inclPassage_leftTensor (Y Y' Z : Φ.Ranges) :
    inclPassage Φ E t (Y ⊗ Y') Z = leftTensorPassage (inclPassage Φ E t Y Z) (inclPassage Φ E t Y' Z) := by
  apply Iso.ext
  have h := congrArg (rangeInclusion E t Φ).map (BraidedCategory.braiding_tensor_left_hom Y Y' Z)
  simp only [Functor.map_comp] at h
  rw [← incl_associator_hom, ← incl_whiskerLeft, ← incl_associator_inv, ← incl_whiskerRight,
    ← incl_associator_hom] at h
  exact h

/-- The included passage past the unit is the unit passage. -/
theorem inclPassage_unit (Z : Φ.Ranges) : inclPassage Φ E t (𝟙_ Φ.Ranges) Z = unitPassage _ := by
  apply Iso.ext
  have h := congrArg (rangeInclusion E t Φ).map (braiding_tensorUnit_left Z)
  rw [Functor.map_comp, ← incl_leftUnitor_hom, ← incl_rightUnitor_inv] at h
  exact h

/-- The included passage is natural. -/
theorem inclPassage_natural {Y Y' : Φ.Ranges} (φ : Y ⟶ Y') (Z : Φ.Ranges) :
    ((rangeInclusion E t Φ).map φ ▷ (rangeInclusion E t Φ).obj Z) ≫ (inclPassage Φ E t Y' Z).hom =
      (inclPassage Φ E t Y Z).hom ≫ ((rangeInclusion E t Φ).obj Z ◁ (rangeInclusion E t Φ).map φ) := by
  have h := congrArg (rangeInclusion E t Φ).map (BraidedCategory.braiding_naturality_left φ Z)
  rw [Functor.map_comp, Functor.map_comp, ← incl_whiskerRight, ← incl_whiskerLeft] at h
  exact h

/-- **A range passes every generated map of `F₁`**: naturality of the braiding. -/
theorem passes_lift (Y : Φ.Ranges) {A B : Word Unit} {m : Word.Mat F₁.dim A B}
    (hm : m ∈ F₁.homSpan A B) :
    Passes _ (inclPassage Φ E t Y (strictWord Φ A)) (inclPassage Φ E t Y (strictWord Φ B))
      (extMap Φ E t m (homSpan_le_extend A B hm)) := by
  unfold Passes
  rw [extMap_lift]
  have h := congrArg (rangeInclusion E t Φ).map
    (BraidedCategory.braiding_naturality_right Y (genMap (Φ := Φ) (Obj.ofMem (X := ⟨A⟩) (Y := ⟨B⟩) m hm)))
  rw [Functor.map_comp, Functor.map_comp, ← incl_whiskerRight, ← incl_whiskerLeft] at h
  exact h

/-- A range passes the extras. -/
def PassesExtras (Y : Φ.Ranges) : Prop :=
  ∀ {A B : Word Unit} (e : E A B),
    Passes _ (inclPassage Φ E t Y (strictWord Φ A)) (inclPassage Φ E t Y (strictWord Φ B))
      (extMap Φ E t (t e) (extra_mem e))

/-- The matrices passed by a range, as a subspace. -/
def passedSpan (Y : Φ.Ranges) (A B : Word Unit) : Submodule ℂ (Word.Mat (extendAlphabet F₁ E t).dim A B) where
  carrier := {m | ∃ hm : m ∈ (extendAlphabet F₁ E t).homSpan A B,
    Passes _ (inclPassage Φ E t Y (strictWord Φ A)) (inclPassage Φ E t Y (strictWord Φ B))
      (extMap Φ E t m hm)}
  add_mem' := by
    rintro g h ⟨hg, pg⟩ ⟨hh, ph⟩
    refine ⟨Submodule.add_mem _ hg hh, ?_⟩
    rw [extMap_add hg hh]
    exact passes_add pg ph
  zero_mem' := ⟨Submodule.zero_mem _, by rw [extMap_zero]; exact passes_zero⟩
  smul_mem' := by
    rintro c g ⟨hg, pg⟩
    refine ⟨Submodule.smul_mem _ c hg, ?_⟩
    rw [extMap_smul c hg]
    exact passes_smul c pg

/-- **A range passing the extras passes every generated map with the extras.** -/
theorem passes_extMap {Y : Φ.Ranges} (hY : PassesExtras (Φ := Φ) (E := E) (t := t) Y)
    {A B : Word Unit} {m : Word.Mat (extendAlphabet F₁ E t).dim A B} (hm : m ∈ (extendAlphabet F₁ E t).homSpan A B) :
    Passes _ (inclPassage Φ E t Y (strictWord Φ A)) (inclPassage Φ E t Y (strictWord Φ B))
      (extMap Φ E t m hm) := by
  have hle := (extendAlphabet F₁ E t).homSpan_le (passedSpan Y)
    (fun {X Y'} g => by
      rcases g with g | e
      · exact ⟨_, passes_lift Y (F₁.gen_mem g)⟩
      · exact ⟨_, hY e⟩)
    (fun X => ⟨_, passes_lift Y (F₁.one_mem X)⟩)
    (fun X Y' Z => ⟨_, passes_lift Y (F₁.read_mem (.assoc X Y' Z))⟩)
    (fun X => ⟨_, passes_lift Y (F₁.read_mem (.unitL X))⟩)
    (fun X => ⟨_, passes_lift Y (F₁.read_mem (.unitR X))⟩)
    (fun {X Y' Z} {g h} ⟨hg, pg⟩ ⟨hh, ph⟩ => by
      refine ⟨(extendAlphabet F₁ E t).comp_mem hg hh, ?_⟩
      rw [extMap_comp hg hh]
      exact passes_comp pg ph)
    (fun {X Y' Z W} {g h} ⟨hg, pg⟩ ⟨hh, ph⟩ => by
      refine ⟨(extendAlphabet F₁ E t).tensor_mem hg hh, ?_⟩
      rw [extMap_tensor hg hh]
      have := passes_tensor pg ph
      rw [← inclPassage_tensor, ← inclPassage_tensor] at this
      exact this)
    (fun {X Y'} {g} ⟨hg, pg⟩ => by
      refine ⟨(extendAlphabet F₁ E t).adjoint_mem hg, ?_⟩
      rw [extMap_adjoint hg]
      exact passes_adjoint _ (inclPassage_unitary _ _) (inclPassage_unitary _ _) pg)
    A B
  obtain ⟨_, p⟩ := hle hm
  exact p

/-- A range passing the extras passes every map between included words. -/
theorem passes_word {Y : Φ.Ranges} (hY : PassesExtras (Φ := Φ) (E := E) (t := t) Y)
    {A B : Word Unit} (f : extWord Φ E t A ⟶ extWord Φ E t B) :
    Passes _ (inclPassage Φ E t Y (strictWord Φ A)) (inclPassage Φ E t Y (strictWord Φ B)) f := by
  rw [eq_extMap f]
  exact passes_extMap hY _

/-- **Passing the extras is inherited by retracts.** -/
theorem passesExtras_of_retract {Y Y' : Φ.Ranges} (s : Y ⟶ Y') (r : Y' ⟶ Y) (hsr : s ≫ r = 𝟙 Y)
    (h : PassesExtras (Φ := Φ) (E := E) (t := t) Y') : PassesExtras (Φ := Φ) (E := E) (t := t) Y :=
  fun e => passes_of_retract ((rangeInclusion E t Φ).map s) ((rangeInclusion E t Φ).map r)
    (by rw [← CategoryTheory.Functor.map_comp, hsr, CategoryTheory.Functor.map_id]) (inclPassage_natural s _)
    (inclPassage_natural r _) (h e)

/-- Passing the extras is invariant under isomorphism. -/
theorem passesExtras_of_iso {Y Y' : Φ.Ranges} (φ : Y ≅ Y')
    (h : PassesExtras (Φ := Φ) (E := E) (t := t) Y') : PassesExtras (Φ := Φ) (E := E) (t := t) Y :=
  passesExtras_of_retract φ.hom φ.inv φ.hom_inv_id h

/-- **Passing the extras is inherited by tensor products.** -/
theorem passesExtras_tensor {Y Y' : Φ.Ranges} (h : PassesExtras (Φ := Φ) (E := E) (t := t) Y)
    (h' : PassesExtras (Φ := Φ) (E := E) (t := t) Y') :
    PassesExtras (Φ := Φ) (E := E) (t := t) (Y ⊗ Y') := fun e => by
  have := passes_leftTensor (h e) (h' e)
  rw [← inclPassage_leftTensor, ← inclPassage_leftTensor] at this
  exact this

/-- The unit passes the extras. -/
theorem passesExtras_unit : PassesExtras (Φ := Φ) (E := E) (t := t) (𝟙_ Φ.Ranges) := fun e => by
  have := passes_unit (C := ExtRanges (extendAlphabet F₁ E t)) (extMap Φ E t (t e) (extra_mem e))
  rw [← inclPassage_unit, ← inclPassage_unit] at this
  exact this

end SymPlGH.Evaluation.Symmetric
