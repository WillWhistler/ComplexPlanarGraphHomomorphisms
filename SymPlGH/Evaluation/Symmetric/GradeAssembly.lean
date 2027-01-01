module

public import SymPlGH.Evaluation.Symmetric.CodeMonodromy
public import SymPlGH.Evaluation.Symmetric.GradeWords
public import SymPlGH.Evaluation.Symmetric.CodeBalanced

/-!
# Grade projectors on a unit component from the grades of the strand

See Section 17.

A word of strands is read in the ranges as an iterated tensor product of the strand
(`strictWord`), and every generated map between two words is a map between these ranges
(`genMap`). On a unit component the total-grade projectors of the strand words are natural for
every generated map once they are natural for the generators. Every range is a retract of the word
of its idempotent, which carries the total-grade projectors to it (`rangeGrade`); they are natural
for every map of ranges, and for every arrow of the first opening once the code sectors are neutral,
since pure arrows factor through the sector states. They form grade projectors of the component
(`rangeProjectors`), and with the strand data they give opened grades (`openedGradesOfInputs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Opening

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  {K : CodeOpeningData Φ Kin}

/-- The identity idempotent of a word, as the iterated tensor product of letter identities. -/
def wordP : (W : Word Unit) → ((⟨W⟩ : Obj F₁) ⟶ ⟨W⟩)
  | .empty => 𝟙 (𝟙_ (Obj F₁))
  | .letter () => 𝟙 _
  | .tensor A B => wordP A ⊗ₘ wordP B

/-- The word projection of every word is the identity. -/
theorem wordP_eq : ∀ W : Word Unit, wordP (F₁ := F₁) W = 𝟙 _
  | .empty => rfl
  | .letter () => rfl
  | .tensor A B => by
    change wordP A ⊗ₘ wordP B = 𝟙 _
    rw [wordP_eq A, wordP_eq B, id_tensorHom_id]

variable (Φ) in
/-- A word of strands as an iterated tensor product of the strand range. -/
def strictWord (W : Word Unit) : Φ.Ranges :=
  ⟨⟨⟨W⟩, wordP W, by rw [wordP_eq, Category.comp_id]⟩, by
    change (Obj.complexDagger F₁).adjoint (wordP W) = wordP W
    rw [wordP_eq]
    exact (Obj.complexDagger F₁).adjoint_id _⟩

/-- A generated map between two words as a map of ranges. -/
def genMap {A B : Word Unit} (g : (⟨A⟩ : Obj F₁) ⟶ ⟨B⟩) : strictWord Φ A ⟶ strictWord Φ B :=
  ObjectProperty.homMk ⟨g, by
    change wordP A ≫ g ≫ wordP B = g
    rw [wordP_eq, wordP_eq, Category.id_comp, Category.comp_id]⟩

/-- The generator map preserves composites. -/
theorem genMap_comp {A B D : Word Unit} (g : (⟨A⟩ : Obj F₁) ⟶ ⟨B⟩) (h : (⟨B⟩ : Obj F₁) ⟶ ⟨D⟩) :
    genMap (Φ := Φ) (g ≫ h) = genMap g ≫ genMap h := by
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  rfl

/-- The generator map preserves identities. -/
theorem genMap_id (A : Word Unit) : genMap (Φ := Φ) (𝟙 (⟨A⟩ : Obj F₁)) = 𝟙 _ := by
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  change 𝟙 _ = wordP A
  rw [wordP_eq]

/-- The generator map preserves tensor products of arrows. -/
theorem genMap_tensor {A B A' B' : Word Unit} (g : (⟨A⟩ : Obj F₁) ⟶ ⟨B⟩)
    (h : (⟨A'⟩ : Obj F₁) ⟶ ⟨B'⟩) :
    genMap (Φ := Φ) (A := .tensor A A') (B := .tensor B B') (g ⊗ₘ h) = genMap g ⊗ₘ genMap h := by
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  rfl

/-- The generator map carries the associator of words to the associator of ranges. -/
theorem genMap_assoc (A B D : Word Unit) :
    genMap (Φ := Φ) (A := .tensor (.tensor A B) D) (B := .tensor A (.tensor B D))
      (α_ (⟨A⟩ : Obj F₁) ⟨B⟩ ⟨D⟩).hom =
      (α_ (strictWord Φ A) (strictWord Φ B) (strictWord Φ D)).hom := by
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  change (α_ (⟨A⟩ : Obj F₁) ⟨B⟩ ⟨D⟩).hom = ((wordP A ⊗ₘ wordP B) ⊗ₘ wordP D) ≫ (α_ _ _ _).hom
  rw [wordP_eq, wordP_eq, wordP_eq, id_tensorHom_id, id_tensorHom_id, Category.id_comp]

/-- The generator map carries the left unitor of words to the left unitor of ranges. -/
theorem genMap_leftUnitor (A : Word Unit) :
    genMap (Φ := Φ) (A := .tensor .empty A) (B := A) (λ_ (⟨A⟩ : Obj F₁)).hom =
      (λ_ (strictWord Φ A)).hom := by
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  change (λ_ (⟨A⟩ : Obj F₁)).hom = (𝟙 (𝟙_ (Obj F₁)) ⊗ₘ wordP A) ≫ (λ_ _).hom
  rw [wordP_eq, id_tensorHom_id, Category.id_comp]

/-- The generator map carries the right unitor of words to the right unitor of ranges. -/
theorem genMap_rightUnitor (A : Word Unit) :
    genMap (Φ := Φ) (A := .tensor A .empty) (B := A) (ρ_ (⟨A⟩ : Obj F₁)).hom =
      (ρ_ (strictWord Φ A)).hom := by
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  change (ρ_ (⟨A⟩ : Obj F₁)).hom = (wordP A ⊗ₘ 𝟙 (𝟙_ (Obj F₁))) ≫ (ρ_ _).hom
  rw [wordP_eq, id_tensorHom_id, Category.id_comp]

/-- The generator map commutes with adjoints. -/
theorem genMap_adjoint {A B : Word Unit} (g : (⟨A⟩ : Obj F₁) ⟶ ⟨B⟩) :
    genMap (Φ := Φ) ((Obj.complexDagger F₁).adjoint g) = Φ.rangeDagger.adjoint (genMap g) := by
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  rfl

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear openedBraided

variable {χ : K.ComponentDatum}

attribute [local instance] component_congruence

attribute [local instance] component_whisker_stable componentPreadditive componentLinear componentMonoidal component_monoidal_preadditive component_monoidal_linear to_component_additive to_component_linear

variable (K χ) in
/-- A word of strands on the component. -/
abbrev wQ (W : Word Unit) : K.Component χ := (toComponent χ).obj (strictWord Φ W)

variable (K χ) in
/-- The tensor comparison of words on the component. -/
def eQ (A B : Word Unit) : wQ K χ (.tensor A B) ≅ wQ K χ A ⊗ wQ K χ B := Iso.refl _

variable (K χ) in
/-- The unit comparison of words on the component. -/
def e₀Q : wQ K χ .empty ≅ 𝟙_ (K.Component χ) := Iso.refl _

variable (K χ) in
/-- A generated map between two words, on the component. -/
def genQ {A B : Word Unit} (g : (⟨A⟩ : Obj F₁) ⟶ ⟨B⟩) : wQ K χ A ⟶ wQ K χ B :=
  K.inComponent χ (genMap g)

/-- The generator arrow in the component preserves composites. -/
theorem genQ_comp {A B D : Word Unit} (g : (⟨A⟩ : Obj F₁) ⟶ ⟨B⟩) (h : (⟨B⟩ : Obj F₁) ⟶ ⟨D⟩) :
    genQ K χ (g ≫ h) = genQ K χ g ≫ genQ K χ h := by
  unfold genQ
  rw [genMap_comp, ← OpenedGrades.inComponent_comp]

/-- The generator arrow in the component preserves identities. -/
theorem genQ_id (A : Word Unit) : genQ K χ (𝟙 (⟨A⟩ : Obj F₁)) = 𝟙 _ := by
  unfold genQ
  rw [genMap_id, OpenedGrades.inComponent_id]

/-- The generator arrow in the component is additive. -/
theorem genQ_add {A B : Word Unit} (g h : (⟨A⟩ : Obj F₁) ⟶ ⟨B⟩) :
    genQ K χ (g + h) = genQ K χ g + genQ K χ h := by
  have h1 : genMap (Φ := Φ) (g + h) = genMap g + genMap h := by
    apply ObjectProperty.hom_ext
    apply Karoubi.hom_ext
    rfl
  unfold genQ inComponent
  rw [h1]
  erw [Functor.map_add, Functor.map_add]

/-- The generator arrow in the component commutes with scalar multiplication. -/
theorem genQ_smul {A B : Word Unit} (c : ℂ) (g : (⟨A⟩ : Obj F₁) ⟶ ⟨B⟩) :
    genQ K χ (c • g) = c • genQ K χ g := by
  have h1 : genMap (Φ := Φ) (c • g) = c • genMap g := by
    apply ObjectProperty.hom_ext
    apply Karoubi.hom_ext
    rfl
  unfold genQ inComponent
  rw [h1]
  erw [Functor.map_smul, Functor.map_smul]

set_option maxHeartbeats 1000000 in
/-- The generator arrow in the component preserves tensor products of arrows. -/
theorem genQ_tensor {A B A' B' : Word Unit} (g : (⟨A⟩ : Obj F₁) ⟶ ⟨B⟩)
    (h : (⟨A'⟩ : Obj F₁) ⟶ ⟨B'⟩) :
    genQ K χ (A := .tensor A A') (B := .tensor B B') (g ⊗ₘ h) =
      (eQ K χ A A').hom ≫ (genQ K χ g ⊗ₘ genQ K χ h) ≫ (eQ K χ B B').inv := by
  unfold genQ eQ inComponent
  rw [genMap_tensor]
  erw [Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id, CategoryTheory.Quotient.quotient_map_tensorHom]
  have h2 : (CompactOpening.inclusion (centralImage K.J) K.fib).map (genMap g ⊗ₘ genMap h) =
      tensorArrow K.J ((CompactOpening.inclusion (centralImage K.J) K.fib).map (genMap g))
        ((CompactOpening.inclusion (centralImage K.J) K.fib).map (genMap h)) :=
    (tensorArrow_source K.J _ _).symm
  exact congrArg (toComponent χ).map h2

set_option maxHeartbeats 1000000 in
/-- The generated map of the associator is the associator. -/
theorem genQ_assoc (A B D : Word Unit) :
    genQ K χ (A := .tensor (.tensor A B) D) (B := .tensor A (.tensor B D))
      (α_ (⟨A⟩ : Obj F₁) ⟨B⟩ ⟨D⟩).hom =
      (eQ K χ (.tensor A B) D).hom ≫ ((eQ K χ A B).hom ▷ wQ K χ D) ≫
        (α_ (wQ K χ A) (wQ K χ B) (wQ K χ D)).hom ≫ (wQ K χ A ◁ (eQ K χ B D).inv) ≫
          (eQ K χ A (.tensor B D)).inv := by
  unfold genQ eQ inComponent
  rw [genMap_assoc]
  erw [Iso.refl_hom, Iso.refl_inv, id_whiskerRight, whiskerLeft_id, Category.id_comp,
    Category.id_comp, Category.comp_id, Category.comp_id]
  rfl

set_option maxHeartbeats 1000000 in
/-- The generated map of the left unitor is the left unitor. -/
theorem genQ_leftUnitor (A : Word Unit) :
    genQ K χ (A := .tensor .empty A) (B := A) (λ_ (⟨A⟩ : Obj F₁)).hom =
      (eQ K χ .empty A).hom ≫ ((e₀Q K χ).hom ▷ wQ K χ A) ≫ (λ_ (wQ K χ A)).hom := by
  unfold genQ eQ e₀Q inComponent
  rw [genMap_leftUnitor]
  erw [Iso.refl_hom, Iso.refl_hom, id_whiskerRight, Category.id_comp, Category.id_comp]
  rfl

set_option maxHeartbeats 1000000 in
/-- The generated map of the right unitor is the right unitor. -/
theorem genQ_rightUnitor (A : Word Unit) :
    genQ K χ (A := .tensor A .empty) (B := A) (ρ_ (⟨A⟩ : Obj F₁)).hom =
      (eQ K χ A .empty).hom ≫ (wQ K χ A ◁ (e₀Q K χ).hom) ≫ (ρ_ (wQ K χ A)).hom := by
  unfold genQ eQ e₀Q inComponent
  rw [genMap_rightUnitor]
  erw [Iso.refl_hom, Iso.refl_hom, whiskerLeft_id, Category.id_comp, Category.id_comp]
  rfl

/-- The generator arrow in the component commutes with adjoints. -/
theorem genQ_adjoint {A B : Word Unit} (g : (⟨A⟩ : Obj F₁) ⟶ ⟨B⟩) :
    genQ K χ ((Obj.complexDagger F₁).adjoint g) = (K.componentDagger χ).adjoint (genQ K χ g) := by
  unfold genQ inComponent
  rw [genMap_adjoint]
  exact congrArg (toComponent χ).map (K.daggerFibre.daggerOpened_source _).symm

variable {Γ : Type} [CommGroup Γ] [Fintype Γ] [DecidableEq Γ]
  (P : Γ → (wQ K χ (.letter ()) ⟶ wQ K χ (.letter ())))

/-- **Total-grade naturality of every diagram of generators** (Section 17): from naturality of
each generator and self-adjoint grade projectors of the strand. -/
theorem diagram_natural (hP : ∀ a, (K.componentDagger χ).adjoint (P a) = P a)
    (hgen : ∀ {X Y : Word Unit} (g : F₁.Gen X Y), GradeNatural (eQ K χ) P
      (genQ K χ (Obj.ofMem (X := ⟨X⟩) (Y := ⟨Y⟩) (F₁.read g) (F₁.read_mem (.gen g))))) :
    ∀ {X Y : Word Unit} (D : Diagram F₁.Gen X Y), GradeNatural (eQ K χ) P
      (genQ K χ (Obj.ofMem (X := ⟨X⟩) (Y := ⟨Y⟩) (F₁.read' D) (F₁.read_mem D)))
  | _, _, .gen g => hgen g
  | _, _, .id X => by
    have e : Obj.ofMem (X := ⟨X⟩) (Y := ⟨X⟩) (F₁.read' (.id X)) (F₁.read_mem (.id X)) = 𝟙 _ := rfl
    rw [e, genQ_id]
    exact gradeNatural_id _ _ _
  | _, _, .assoc X Y Z => by
    have e : Obj.ofMem (X := ⟨.tensor (.tensor X Y) Z⟩) (Y := ⟨.tensor X (.tensor Y Z)⟩)
        (F₁.read' (.assoc X Y Z)) (F₁.read_mem (.assoc X Y Z)) =
        (α_ (⟨X⟩ : Obj F₁) ⟨Y⟩ ⟨Z⟩).hom := rfl
    rw [e, genQ_assoc]
    exact gradeNatural_assoc _ _ _ _ _
  | _, _, .unitL X => by
    have e : Obj.ofMem (X := ⟨.tensor .empty X⟩) (Y := ⟨X⟩)
        (F₁.read' (.unitL X)) (F₁.read_mem (.unitL X)) = (λ_ (⟨X⟩ : Obj F₁)).hom := rfl
    rw [e, genQ_leftUnitor]
    exact gradeNatural_leftUnitor _ _ _ _
  | _, _, .unitR X => by
    have e : Obj.ofMem (X := ⟨.tensor X .empty⟩) (Y := ⟨X⟩)
        (F₁.read' (.unitR X)) (F₁.read_mem (.unitR X)) = (ρ_ (⟨X⟩ : Obj F₁)).hom := rfl
    rw [e, genQ_rightUnitor]
    exact gradeNatural_rightUnitor _ _ _ _
  | _, _, .comp D₁ D₂ => by
    have e : Obj.ofMem (F₁.read' (.comp D₁ D₂)) (F₁.read_mem (.comp D₁ D₂)) =
        Obj.ofMem (F₁.read' D₁) (F₁.read_mem D₁) ≫ Obj.ofMem (F₁.read' D₂) (F₁.read_mem D₂) := rfl
    rw [e, genQ_comp]
    exact gradeNatural_comp _ _ (diagram_natural hP hgen D₁) (diagram_natural hP hgen D₂)
  | _, _, .tensor D₁ D₂ => by
    have e : Obj.ofMem (F₁.read' (.tensor D₁ D₂)) (F₁.read_mem (.tensor D₁ D₂)) =
        Obj.ofMem (F₁.read' D₁) (F₁.read_mem D₁) ⊗ₘ Obj.ofMem (F₁.read' D₂) (F₁.read_mem D₂) := rfl
    rw [e, genQ_tensor]
    exact gradeNatural_tensor _ _ (diagram_natural hP hgen D₁) (diagram_natural hP hgen D₂)
  | _, _, .adjoint D => by
    have e : Obj.ofMem (F₁.read' (.adjoint D)) (F₁.read_mem (.adjoint D)) =
        (Obj.complexDagger F₁).adjoint (Obj.ofMem (F₁.read' D) (F₁.read_mem D)) := rfl
    rw [e, genQ_adjoint]
    exact gradeNatural_adjoint _ _ (K.componentDagger χ) hP
      (fun _ _ => (K.componentDagger χ).adjoint_id _) (diagram_natural hP hgen D)

/-- **Total-grade naturality of every generated map.** -/
theorem genQ_natural (hP : ∀ a, (K.componentDagger χ).adjoint (P a) = P a)
    (hgen : ∀ {X Y : Word Unit} (g : F₁.Gen X Y), GradeNatural (eQ K χ) P
      (genQ K χ (Obj.ofMem (X := ⟨X⟩) (Y := ⟨Y⟩) (F₁.read g) (F₁.read_mem (.gen g)))))
    {A B : Word Unit} (g : (⟨A⟩ : Obj F₁) ⟶ ⟨B⟩) : GradeNatural (eQ K χ) P (genQ K χ g) := by
  obtain ⟨m, hm⟩ := g
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, rfl⟩ := hx
    exact diagram_natural P hP hgen D
  | zero =>
    have e : (⟨0, (F₁.homSpan A B).zero_mem⟩ : (⟨A⟩ : Obj F₁) ⟶ ⟨B⟩) = 0 := rfl
    rw [e]
    have z : genQ K χ (0 : (⟨A⟩ : Obj F₁) ⟶ ⟨B⟩) = 0 := by
      rw [← zero_smul ℂ (0 : (⟨A⟩ : Obj F₁) ⟶ ⟨B⟩), genQ_smul, zero_smul]
    rw [z]
    exact gradeNatural_zero _ _ _ _
  | add x y hx hy ihx ihy =>
    have e : (⟨x + y, (F₁.homSpan A B).add_mem hx hy⟩ : (⟨A⟩ : Obj F₁) ⟶ ⟨B⟩) =
        ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [e, genQ_add]
    exact gradeNatural_add _ _ ihx ihy
  | smul c x hx ih =>
    have e : (⟨c • x, (F₁.homSpan A B).smul_mem c hx⟩ : (⟨A⟩ : Obj F₁) ⟶ ⟨B⟩) = c • ⟨x, hx⟩ := rfl
    rw [e, genQ_smul]
    exact gradeNatural_smul _ _ c ih

variable (Φ) in
/-- A range as a retract of its word: the inclusion. -/
def toWord (R : Φ.Ranges) : R ⟶ strictWord Φ R.obj.X.word :=
  ObjectProperty.homMk ⟨R.obj.p, by
    change R.obj.p ≫ R.obj.p ≫ wordP R.obj.X.word = R.obj.p
    rw [wordP_eq, Category.comp_id, R.obj.idem]⟩

variable (Φ) in
/-- A range as a retract of its word: the projection. -/
def fromWord (R : Φ.Ranges) : strictWord Φ R.obj.X.word ⟶ R :=
  ObjectProperty.homMk ⟨R.obj.p, by
    change wordP R.obj.X.word ≫ R.obj.p ≫ R.obj.p = R.obj.p
    rw [wordP_eq, Category.id_comp, R.obj.idem]⟩

/-- The map to the word followed by the map back is the identity. -/
theorem toWord_fromWord (R : Φ.Ranges) : toWord Φ R ≫ fromWord Φ R = 𝟙 R :=
  ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ R.obj.idem)

/-- The map from the word followed by the map to it is the generated word projection. -/
theorem fromWord_toWord (R : Φ.Ranges) :
    fromWord Φ R ≫ toWord Φ R = genMap (Φ := Φ) (A := R.obj.X.word) (B := R.obj.X.word) R.obj.p :=
  ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ R.obj.idem)

/-- The total-grade projector of a range on the component. -/
def rangeGrade (R : Φ.Ranges) (a : Γ) : (toComponent χ).obj R ⟶ (toComponent χ).obj R :=
  K.inComponent χ (toWord Φ R) ≫ totalGrade (eQ K χ) P R.obj.X.word a ≫ K.inComponent χ (fromWord Φ R)

set_option maxHeartbeats 1000000 in
omit [CommGroup Γ] [Fintype Γ] [DecidableEq Γ] in
/-- Passing to the component preserves tensor products. -/
theorem inComponent_tensor {R R' S S' : Φ.Ranges} (f : R ⟶ R') (g : S ⟶ S') :
    K.inComponent χ (f ⊗ₘ g) = K.inComponent χ f ⊗ₘ K.inComponent χ g := by
  unfold inComponent
  erw [CategoryTheory.Quotient.quotient_map_tensorHom]
  have h2 : (CompactOpening.inclusion (centralImage K.J) K.fib).map (f ⊗ₘ g) =
      tensorArrow K.J ((CompactOpening.inclusion (centralImage K.J) K.fib).map f)
        ((CompactOpening.inclusion (centralImage K.J) K.fib).map g) :=
    (tensorArrow_source K.J _ _).symm
  exact congrArg (toComponent χ).map h2

/-- The arrow to the word of a tensor of ranges is the tensor product of the arrows. -/
theorem toWord_tensor (R S : Φ.Ranges) : toWord Φ (R ⊗ S) = toWord Φ R ⊗ₘ toWord Φ S := by
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  rfl

/-- The arrow from the word of a tensor of ranges is the tensor product of the arrows. -/
theorem fromWord_tensor (R S : Φ.Ranges) : fromWord Φ (R ⊗ S) = fromWord Φ R ⊗ₘ fromWord Φ S := by
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  rfl

set_option maxHeartbeats 2000000 in
/-- The total-grade projectors of a tensor product of ranges. -/
theorem rangeGrade_tensor (R S : Φ.Ranges) (a : Γ) :
    rangeGrade P (R ⊗ S) a = ∑ b, rangeGrade P R b ⊗ₘ rangeGrade P S (b⁻¹ * a) := by
  unfold rangeGrade
  rw [toWord_tensor, fromWord_tensor]
  have h1 := inComponent_tensor (K := K) (χ := χ) (toWord Φ R) (toWord Φ S)
  have h2 := inComponent_tensor (K := K) (χ := χ) (fromWord Φ R) (fromWord Φ S)
  refine (congrArg₂ (fun x y => x ≫ totalGrade (eQ K χ) P (R ⊗ S).obj.X.word a ≫ y) h1 h2).trans ?_
  change (K.inComponent χ (toWord Φ R) ⊗ₘ K.inComponent χ (toWord Φ S)) ≫
    (𝟙 _ ≫ (∑ b, totalGrade (eQ K χ) P R.obj.X.word b ⊗ₘ
      totalGrade (eQ K χ) P S.obj.X.word (b⁻¹ * a)) ≫ 𝟙 _) ≫
    (K.inComponent χ (fromWord Φ R) ⊗ₘ K.inComponent χ (fromWord Φ S)) = _
  rw [Category.id_comp, Category.comp_id]
  simp only [Preadditive.comp_sum, Preadditive.sum_comp, tensorHom_comp_tensorHom]

/-- The total-grade projectors of the unit. -/
theorem rangeGrade_unit (a : Γ) :
    rangeGrade P (𝟙_ Φ.Ranges) a = if a = 1 then 𝟙 _ else 0 := by
  unfold rangeGrade
  change K.inComponent χ (toWord Φ (𝟙_ Φ.Ranges)) ≫ (if a = 1 then 𝟙 _ else 0) ≫
    K.inComponent χ (fromWord Φ (𝟙_ Φ.Ranges)) = _
  split_ifs
  · rw [Category.id_comp, OpenedGrades.inComponent_comp, toWord_fromWord, OpenedGrades.inComponent_id]
  · rw [Limits.zero_comp, Limits.comp_zero]

section Laws

variable (hP : ∀ a, (K.componentDagger χ).adjoint (P a) = P a)
  (hgen : ∀ {X Y : Word Unit} (g : F₁.Gen X Y), GradeNatural (eQ K χ) P
    (genQ K χ (Obj.ofMem (X := ⟨X⟩) (Y := ⟨Y⟩) (F₁.read g) (F₁.read_mem (.gen g)))))

include hP hgen in
/-- The grade projection of a range, conjugated through its word, is absorbed by the arrow to the
    word. -/
theorem toWord_grade_fromWord_toWord (R : Φ.Ranges) (a : Γ) :
    K.inComponent χ (toWord Φ R) ≫ totalGrade (eQ K χ) P R.obj.X.word a ≫
      K.inComponent χ (fromWord Φ R) ≫ K.inComponent χ (toWord Φ R) =
      K.inComponent χ (toWord Φ R) ≫ totalGrade (eQ K χ) P R.obj.X.word a := by
  have hp : K.inComponent χ (fromWord Φ R) ≫ K.inComponent χ (toWord Φ R) =
      genQ K χ (A := R.obj.X.word) (B := R.obj.X.word) R.obj.p := by
    rw [OpenedGrades.inComponent_comp, fromWord_toWord]
    rfl
  have nat := (genQ_natural P hP hgen (A := R.obj.X.word) (B := R.obj.X.word) R.obj.p a).symm
  have hi : K.inComponent χ (toWord Φ R) ≫ genQ K χ (A := R.obj.X.word) (B := R.obj.X.word) R.obj.p =
      K.inComponent χ (toWord Φ R) := by
    rw [← hp, ← Category.assoc, OpenedGrades.inComponent_comp, toWord_fromWord,
      OpenedGrades.inComponent_id, Category.id_comp]
  rw [hp, nat, ← Category.assoc, hi]

variable (hidem : ∀ a, P a ≫ P a = P a) (horth : ∀ a b, a ≠ b → P a ≫ P b = 0)
  (htotal : ∑ a, P a = 𝟙 _)

include hP hgen hidem horth in
/-- The grade projections of a range are orthogonal idempotents. -/
theorem rangeGrade_comp (R : Φ.Ranges) (a b : Γ) :
    rangeGrade P R a ≫ rangeGrade P R b = if a = b then rangeGrade P R a else 0 := by
  unfold rangeGrade
  rw [Category.assoc, Category.assoc, ← Category.assoc (K.inComponent χ (fromWord Φ R)),
    ← Category.assoc (totalGrade (eQ K χ) P R.obj.X.word a),
    ← Category.assoc (K.inComponent χ (toWord Φ R)),
    toWord_grade_fromWord_toWord P hP hgen, Category.assoc,
    ← Category.assoc (totalGrade (eQ K χ) P R.obj.X.word a),
    totalGrade_comp (eQ K χ) P hidem horth]
  split_ifs <;> simp

include htotal in
/-- The grade projections of a range sum to the identity. -/
theorem rangeGrade_sum (R : Φ.Ranges) : ∑ a, rangeGrade P R a = 𝟙 _ := by
  unfold rangeGrade
  have h : ∑ a, K.inComponent χ (toWord Φ R) ≫ totalGrade (eQ K χ) P R.obj.X.word a ≫
      K.inComponent χ (fromWord Φ R) =
      K.inComponent χ (toWord Φ R) ≫ (∑ a, totalGrade (eQ K χ) P R.obj.X.word a) ≫
        K.inComponent χ (fromWord Φ R) := by
    simp only [Preadditive.comp_sum, Preadditive.sum_comp]
  rw [h, totalGrade_sum (eQ K χ) P htotal, Category.id_comp, OpenedGrades.inComponent_comp,
    toWord_fromWord, OpenedGrades.inComponent_id]

include hP hgen in
/-- The total-grade projectors are natural for every map of ranges. -/
theorem rangeMap_natural {R R' : Φ.Ranges} (f : R ⟶ R') (a : Γ) :
    K.inComponent χ f ≫ rangeGrade P R' a = rangeGrade P R a ≫ K.inComponent χ f := by
  have hf : K.inComponent χ f = K.inComponent χ (toWord Φ R) ≫
      genQ K χ (A := R.obj.X.word) (B := R'.obj.X.word) f.hom.f ≫
        K.inComponent χ (fromWord Φ R') := by
    unfold genQ
    rw [OpenedGrades.inComponent_comp, OpenedGrades.inComponent_comp]
    congr 1
    apply ObjectProperty.hom_ext
    apply Karoubi.hom_ext
    exact f.hom.comm.symm
  have hg : genQ K χ (A := R.obj.X.word) (B := R'.obj.X.word) f.hom.f ≫
      K.inComponent χ (fromWord Φ R') ≫ K.inComponent χ (toWord Φ R') =
      genQ K χ (A := R.obj.X.word) (B := R'.obj.X.word) f.hom.f := by
    unfold genQ
    rw [OpenedGrades.inComponent_comp, OpenedGrades.inComponent_comp, fromWord_toWord,
      ← genMap_comp]
    exact congrArg (fun x => K.inComponent χ (genMap (Φ := Φ) x)) (Karoubi.comp_p f.hom)
  have nat := genQ_natural P hP hgen (A := R.obj.X.word) (B := R'.obj.X.word) f.hom.f a
  unfold rangeGrade
  rw [hf]
  simp only [Category.assoc]
  rw [reassoc_of% hg, reassoc_of% nat, reassoc_of% (toWord_grade_fromWord_toWord P hP hgen R a)]

variable (hneutral : ∀ (A : K.S) (b : Γ),
  rangeGrade P ((centralImage K.J).obj A) b = if b = 1 then 𝟙 _ else 0)

/-- Naturality of an arrow of the component for the total-grade projectors. -/
def RangeNatural {R R' : Φ.Ranges} (f : (toComponent χ).obj R ⟶ (toComponent χ).obj R') : Prop :=
  ∀ a, f ≫ rangeGrade P R' a = rangeGrade P R a ≫ f

/-- A composite of grade-natural arrows is grade-natural. -/
theorem rangeNatural_comp {R R' R'' : Φ.Ranges} {f : (toComponent χ).obj R ⟶ (toComponent χ).obj R'}
    {g : (toComponent χ).obj R' ⟶ (toComponent χ).obj R''} (hf : RangeNatural P f)
    (hg : RangeNatural P g) : RangeNatural P (R := R) (R' := R'') (f ≫ g) := fun a => by
  rw [Category.assoc, hg a, reassoc_of% (hf a)]

/-- A sum of grade-natural arrows is grade-natural. -/
theorem rangeNatural_add {R R' : Φ.Ranges} {f g : (toComponent χ).obj R ⟶ (toComponent χ).obj R'}
    (hf : RangeNatural P f) (hg : RangeNatural P g) : RangeNatural P (f + g) := fun a => by
  rw [Preadditive.add_comp, Preadditive.comp_add, hf a, hg a]

/-- The zero arrow is grade-natural. -/
theorem rangeNatural_zero {R R' : Φ.Ranges} :
    RangeNatural P (0 : (toComponent χ).obj R ⟶ (toComponent χ).obj R') := fun a => by
  rw [Limits.zero_comp, Limits.comp_zero]

/-- Right whiskering preserves grade naturality. -/
theorem rangeNatural_whiskerRight {R R' : Φ.Ranges} {f : (toComponent χ).obj R ⟶ (toComponent χ).obj R'}
    (hf : RangeNatural P f) (X : Φ.Ranges) :
    RangeNatural P (R := R ⊗ X) (R' := R' ⊗ X) (f ▷ (toComponent χ).obj X) := fun a => by
  rw [rangeGrade_tensor, rangeGrade_tensor]
  erw [Preadditive.comp_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun b _ => ?_
  erw [← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hf b, Category.id_comp,
    Category.comp_id]

include hP hgen in
/-- Included arrows of ranges are grade-natural. -/
theorem rangeNatural_inComponent {R R' : Φ.Ranges} (f : R ⟶ R') :
    RangeNatural P (K.inComponent χ f) :=
  fun a => rangeMap_natural P hP hgen f a

include hneutral in
/-- Sector states are grade-natural. -/
theorem rangeNatural_sectorState (A : K.S) (v : K.fib.obj A) :
    RangeNatural P (R := 𝟙_ Φ.Ranges) (R' := (centralImage K.J).obj A)
      ((toComponent χ).map (sectorState (I := centralImage K.J) (F := K.fib) A v)) := fun b => by
  rw [hneutral, rangeGrade_unit]
  split_ifs <;> simp

set_option maxHeartbeats 2000000 in
include hP hgen hneutral in
/-- **Every arrow of the first opening is natural** for the total-grade projectors: pure arrows
factor through the sector states, which are neutral. -/
theorem rangeNatural_opened {R R' : Φ.Ranges} (f : CompactOpening.Hom (centralImage K.J) K.fib R R') :
    RangeNatural P (R := R) (R' := R') ((toComponent χ).map f) := by
  refine CompactOpening.hom_induction f ?_ ?_ ?_
  · have z : (toComponent χ).map (0 : CompactOpening.Hom (centralImage K.J) K.fib R R') = 0 := by
      erw [Functor.map_zero]
    erw [z]
    exact rangeNatural_zero P
  · intro f g hf hg
    have e : (toComponent χ).map (f + g : CompactOpening.Hom (centralImage K.J) K.fib R R') =
        (toComponent χ).map f + (toComponent χ).map g := by
      erw [Functor.map_add]
    erw [e]
    exact rangeNatural_add P hf hg
  · intro A s v
    have e1 : (toComponent χ).map (CompactOpening.of A s v :
        CompactOpening.Hom (centralImage K.J) K.fib R R') =
        (toComponent χ).map (comp (comp (source ((λ_ R).inv))
          (rightWhisker R (sectorState (I := centralImage K.J) (F := K.fib) A v))) (source s)) := by
      rw [of_factor_through_state]
    have e2 : (toComponent χ).map (comp (comp (source ((λ_ R).inv))
          (rightWhisker R (sectorState (I := centralImage K.J) (F := K.fib) A v))) (source s)) =
        K.inComponent χ (λ_ R).inv ≫
          ((toComponent χ).map (sectorState (I := centralImage K.J) (F := K.fib) A v) ▷
            (toComponent χ).obj R) ≫ K.inComponent χ s :=
      (((toComponent χ).map_comp _ _).trans
        (congrArg (· ≫ _) ((toComponent χ).map_comp _ _))).trans (Category.assoc _ _ _)
    rw [e1, e2]
    exact rangeNatural_comp P (rangeNatural_inComponent P hP hgen _)
      (rangeNatural_comp P (rangeNatural_whiskerRight P (rangeNatural_sectorState P hneutral A v) R)
        (rangeNatural_inComponent P hP hgen s))

include hP hgen hneutral in
/-- Every arrow of the unit component commutes with the grade projections. -/
theorem component_natural {X Y : K.Component χ} (f : X ⟶ Y) (a : Γ) :
    f ≫ rangeGrade P Y.as a = rangeGrade P X.as a ≫ f := by
  obtain ⟨f', rfl⟩ := toComponent_map_surjective χ (X := X.as) (Y := Y.as) f
  exact rangeNatural_opened P hP hgen hneutral f' a

include hP hgen hidem horth in
/-- The tensor of the grade projections of two ranges composes with the projection of their product
    according to the grade product. -/
theorem rangeGrade_tensor_law (R S : Φ.Ranges) (g h : Γ) :
    (rangeGrade P R g ⊗ₘ rangeGrade P S h) ≫ rangeGrade P (R ⊗ S) (g * h) =
      rangeGrade P R g ⊗ₘ rangeGrade P S h := by
  rw [rangeGrade_tensor]
  erw [Preadditive.comp_sum]
  simp only [tensorHom_comp_tensorHom]
  rw [Finset.sum_eq_single g]
  · simp [rangeGrade_comp P hP hgen hidem horth]
  · intro b _ hb
    simp [rangeGrade_comp P hP hgen hidem horth, Ne.symm hb]
  · simp

/-- **The grade projectors of the component** (for Lemma 17.16): the total-grade projectors of the
words, carried to every range through its word. -/
def rangeProjectors : GradeProjectors (K.Component χ) Γ where
  projection g :=
    { app := fun X => rangeGrade P X.as g
      naturality := fun _ _ f => component_natural P hP hgen hneutral f g }
  idempotent X g := (rangeGrade_comp P hP hgen hidem horth X.as g g).trans (by simp)
  orthogonal X g h hgh := (rangeGrade_comp P hP hgen hidem horth X.as g h).trans ((ite_eq_right hgh).trans rfl)
  total X := rangeGrade_sum P htotal X.as
  unit := (rangeGrade_unit P 1).trans (by
    split_ifs with h
    · rfl
    · exact absurd rfl h)
  tensor X Y g h := rangeGrade_tensor_law P hP hgen hidem horth X.as Y.as g h

/-- A range is neutral when its total grade is the identity of the group. -/
def RangeNeutral (R : Φ.Ranges) : Prop :=
  ∀ b, rangeGrade P R b = if b = 1 then 𝟙 ((toComponent χ).obj R) else 0

/-- The unit range is neutral. -/
theorem rangeNeutral_unit : RangeNeutral P (𝟙_ Φ.Ranges) := rangeGrade_unit P

/-- Neutral ranges are closed under tensor products. -/
theorem rangeNeutral_tensor {R S : Φ.Ranges} (hR : RangeNeutral P R) (hS : RangeNeutral P S) :
    RangeNeutral P (R ⊗ S) := fun b => by
  refine (rangeGrade_tensor P R S b).trans ?_
  rw [Finset.sum_eq_single 1
    (fun c _ hc => by rw [hR c, ite_eq_right hc, MonoidalPreadditive.zero_tensor])
    (fun h => absurd (Finset.mem_univ 1) h)]
  rw [hR 1, hS, ite_eq_left rfl, inv_one, one_mul]
  by_cases hb : b = 1
  · rw [ite_eq_left hb, ite_eq_left hb, id_tensorHom_id]
    rfl
  · rw [ite_eq_right hb, ite_eq_right hb, MonoidalPreadditive.tensor_zero]

/-- A range is neutral when its idempotent lies in total grade one. -/
theorem rangeNeutral_of_idempotent (R : Φ.Ranges)
    (h : ∀ b, genQ K χ (A := R.obj.X.word) (B := R.obj.X.word) R.obj.p ≫
      totalGrade (eQ K χ) P R.obj.X.word b =
        if b = 1 then genQ K χ (A := R.obj.X.word) (B := R.obj.X.word) R.obj.p else 0) :
    RangeNeutral P R := fun b => by
  have hp : K.inComponent χ (fromWord Φ R) ≫ K.inComponent χ (toWord Φ R) =
      genQ K χ (A := R.obj.X.word) (B := R.obj.X.word) R.obj.p := by
    rw [OpenedGrades.inComponent_comp, fromWord_toWord]
    rfl
  have htf : K.inComponent χ (toWord Φ R) ≫ K.inComponent χ (fromWord Φ R) = 𝟙 _ := by
    rw [OpenedGrades.inComponent_comp, toWord_fromWord]
    exact OpenedGrades.inComponent_id _
  have hi : K.inComponent χ (toWord Φ R) ≫ genQ K χ (A := R.obj.X.word) (B := R.obj.X.word) R.obj.p =
      K.inComponent χ (toWord Φ R) := by
    rw [← hp, reassoc_of% htf]
  unfold rangeGrade
  rw [← hi, Category.assoc, reassoc_of% (h b)]
  by_cases hb : b = 1
  · rw [ite_eq_left hb, ite_eq_left hb, reassoc_of% hi, htf]
  · rw [ite_eq_right hb, ite_eq_right hb, Limits.zero_comp, Limits.comp_zero]

include hP hgen in
/-- Retracts of neutral ranges are neutral. -/
theorem rangeNeutral_retract {R R' : Φ.Ranges} (i : R ⟶ R') (r : R' ⟶ R) (h : i ≫ r = 𝟙 R)
    (hR' : RangeNeutral P R') : RangeNeutral P R := fun b => by
  have hir : K.inComponent χ i ≫ K.inComponent χ r = 𝟙 _ := by
    rw [OpenedGrades.inComponent_comp, h]
    exact OpenedGrades.inComponent_id _
  have e : rangeGrade P R b = K.inComponent χ i ≫ rangeGrade P R' b ≫ K.inComponent χ r := by
    rw [reassoc_of% (rangeMap_natural P hP hgen i b), hir, Category.comp_id]
  rw [e, hR' b]
  split_ifs
  · rw [Category.id_comp, hir]
  · rw [Limits.zero_comp, Limits.comp_zero]

include hP hgen in
/-- Neutrality is invariant under isomorphism. -/
theorem rangeNeutral_iso {R R' : Φ.Ranges} (e : R ≅ R') (hR' : RangeNeutral P R') :
    RangeNeutral P R :=
  rangeNeutral_retract P hP hgen e.hom e.inv e.hom_inv_id hR'

/-- On the strand the total-grade projectors are the grade projectors of the strand. -/
theorem rangeGrade_strand (a : Γ) :
    rangeGrade P Φ.strandRange a = P a := by
  have h1 : K.inComponent χ (toWord Φ Φ.strandRange) = 𝟙 _ := by
    have e : toWord Φ Φ.strandRange = 𝟙 _ := by
      apply ObjectProperty.hom_ext
      apply Karoubi.hom_ext
      rfl
    rw [e]
    exact OpenedGrades.inComponent_id _
  have h2 : K.inComponent χ (fromWord Φ Φ.strandRange) = 𝟙 _ := by
    have e : fromWord Φ Φ.strandRange = 𝟙 _ := by
      apply ObjectProperty.hom_ext
      apply Karoubi.hom_ext
      rfl
    rw [e]
    exact OpenedGrades.inComponent_id _
  unfold rangeGrade
  rw [h1, h2]
  change 𝟙 _ ≫ P a ≫ 𝟙 _ = P a
  rw [Category.id_comp, Category.comp_id]

attribute [local instance] componentBraided

include hP hgen hidem horth htotal hneutral in
/-- **Opened grades from the grades of the strand** (for Lemma 17.16): self-adjoint orthogonal
idempotents `P_a` of the strand summing to one, natural for the generators, with neutral code
sectors, are the strand values of natural grade projectors of the component (`rangeProjectors`);
with the opened projectors, `P̂_0 η = η`, the coisometries, the closures and the scalar double
crossing stated on the `P_a`, they are opened grades. -/
def openedGradesOfInputs (d : ℕ) (d_pos : 0 < d) (label : Γ → K.Point)
    (label_injective : Function.Injective label)
    (hstrand : ∀ a, P a = (toComponent χ).map (K.openedProjector d (label a)))
    (copy_mem : SymPlGH.Evaluation.Frames.copyMatrix (Fin (F₁.dim ())) ∈
      F₁.homSpan (.letter ()) (.tensor (.letter ()) (.letter ())))
    (unit_mem : (fun (_ : Fin (F₁.dim ())) (_ : Unit) => (1 : ℂ)) ∈ F₁.homSpan .empty (.letter ()))
    (unit_grade : K.inComponent χ (strandUnit Φ unit_mem) ≫ P 1 = K.inComponent χ (strandUnit Φ unit_mem))
    (coisometry : ∀ a b, (Fintype.card Γ : ℂ) • ((K.componentDagger χ).adjoint
        ((P a ⊗ₘ P b) ≫ (K.componentDagger χ).adjoint (K.inComponent χ (strandCopy Φ copy_mem))) ≫
      ((P a ⊗ₘ P b) ≫ (K.componentDagger χ).adjoint (K.inComponent χ (strandCopy Φ copy_mem)))) =
      P (a * b))
    (closure : ∀ a, K.inComponent χ (strandCup Φ) ≫ (P a ▷ wQ K χ (.letter ())) ≫
      (K.componentDagger χ).adjoint (K.inComponent χ (strandCup Φ)) = (d : ℂ) • 𝟙 _)
    (z : Γ → Γ → ℂ)
    (monodromy : ∀ a b, (P a ⊗ₘ P b) ≫ (β_ _ _).hom ≫ (β_ _ _).hom = z a b • (P a ⊗ₘ P b)) :
    K.OpenedGrades χ where
  Γ := Γ
  grades := rangeProjectors P hP hgen hidem horth htotal hneutral
  d := d
  d_pos := d_pos
  label := label
  label_injective := label_injective
  strand a := (rangeGrade_strand P a).trans (hstrand a)
  copy_mem := copy_mem
  unit_mem := unit_mem
  unit_grade := by
    have e : ∀ a, ((rangeProjectors P hP hgen hidem horth htotal hneutral).projection a).app
        ((toComponent χ).obj K.openedStrand) = P a := rangeGrade_strand P
    simp only [e]
    exact unit_grade
  coisometry a b := by
    have e : ∀ a, ((rangeProjectors P hP hgen hidem horth htotal hneutral).projection a).app
        ((toComponent χ).obj K.openedStrand) = P a := rangeGrade_strand P
    simp only [e]
    exact coisometry a b
  closure a := by
    have e : ∀ a, ((rangeProjectors P hP hgen hidem horth htotal hneutral).projection a).app
        ((toComponent χ).obj K.openedStrand) = P a := rangeGrade_strand P
    simp only [e]
    exact closure a
  z := z
  monodromy a b := by
    have e : ∀ a, ((rangeProjectors P hP hgen hidem horth htotal hneutral).projection a).app
        ((toComponent χ).obj K.openedStrand) = P a := rangeGrade_strand P
    simp only [e]
    exact monodromy a b

end Laws

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
