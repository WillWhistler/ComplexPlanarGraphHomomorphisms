module

public import SymPlGH.Evaluation.Symmetric.ExtensionWords
public import SymPlGH.Evaluation.Symmetric.GradeAssembly

/-!
# Words of strands on the component with the extras

See Section 17. On the component with
the extras (the null quotient of the extended opening at the character of a component datum) the
words of strands are the included words (`wQ₂`), with identity tensor comparisons. Every generated
matrix with the extras is an arrow between them (`genQ₂`): composition, identities, sums, scalars
and adjoints are respected. The unit component maps to the component with the extras
(`toExtComponent`), carrying the generated maps of `F₁` to their readings with the extras
(`toExtComponent_genQ`) and the strand grade projectors to `gradeP₂`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Opening
open scoped Matrix Kronecker

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  {K : CodeOpeningData Φ Kin}

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear openedBraided
  Extension.openedMonoidal₂ Extension.mapOMonoidal

variable (χ : K.ComponentDatum)

attribute [local instance] OpenedGrades.group OpenedGrades.fintype OpenedGrades.decEq

attribute [local instance] extended_congruence nullRel_whiskerStable component₂Preadditive
  component₂Linear component₂Monoidal component₂MonoidalPreadditive component₂MonoidalLinear
  to_component₂additive to_component₂linear toComponent₂Monoidal component_congruence
  component_whisker_stable componentPreadditive componentLinear componentMonoidal
  component_monoidal_preadditive component_monoidal_linear to_component_additive to_component_linear

/-- A word of strands on the component with the extras. -/
abbrev wQ₂ (W : Word Unit) : Component₂ χ :=
  (toComponent₂ χ).obj (extWord Φ χ.ext.E χ.ext.t W)

/-- The tensor comparison of words with the extras. -/
def eQ₂ (A B : Word Unit) : wQ₂ χ (.tensor A B) ≅ wQ₂ χ A ⊗ wQ₂ χ B := Iso.refl _

/-- The unit comparison of words with the extras. -/
def e₀Q₂ : wQ₂ χ .empty ≅ 𝟙_ (Component₂ χ) := Iso.refl _

/-- A map of ranges with the extras, on the component with the extras. -/
abbrev inComponent₂ {X Y : χ.ext.Ambient} (f : X ⟶ Y) :
    (toComponent₂ χ).obj X ⟶ (toComponent₂ χ).obj Y :=
  (toComponent₂ χ).map ((CompactOpening.inclusion (centralImage χ.ext.J') K.fib).map f)

/-- **A generated matrix with the extras as an arrow of the component with the extras.** -/
def genQ₂ {A B : Word Unit} (m : Word.Mat (extendAlphabet F₁ χ.ext.E χ.ext.t).dim A B)
    (hm : m ∈ (extendAlphabet F₁ χ.ext.E χ.ext.t).homSpan A B) : wQ₂ χ A ⟶ wQ₂ χ B :=
  inComponent₂ χ (extMap Φ χ.ext.E χ.ext.t m hm)

variable {χ}

/-- Passing to the second component preserves composition. -/
theorem inComponent₂_comp {X Y Z : χ.ext.Ambient} (f : X ⟶ Y) (g : Y ⟶ Z) :
    inComponent₂ χ (f ≫ g) = inComponent₂ χ f ≫ inComponent₂ χ g :=
  (congrArg (toComponent₂ χ).map ((CompactOpening.inclusion (centralImage χ.ext.J') K.fib).map_comp f g)).trans
    ((toComponent₂ χ).map_comp _ _)

/-- Passing to the second component preserves identities. -/
theorem inComponent₂_id (X : χ.ext.Ambient) : inComponent₂ χ (𝟙 X) = 𝟙 _ :=
  (congrArg (toComponent₂ χ).map ((CompactOpening.inclusion (centralImage χ.ext.J') K.fib).map_id X)).trans
    ((toComponent₂ χ).map_id _)

/-- The generated map of a product is the composite. -/
theorem genQ₂_comp {A B D : Word Unit} {g : Word.Mat (extendAlphabet F₁ χ.ext.E χ.ext.t).dim A B}
    {h : Word.Mat (extendAlphabet F₁ χ.ext.E χ.ext.t).dim B D}
    (hg : g ∈ (extendAlphabet F₁ χ.ext.E χ.ext.t).homSpan A B)
    (hh : h ∈ (extendAlphabet F₁ χ.ext.E χ.ext.t).homSpan B D)
    (hhg : h * g ∈ (extendAlphabet F₁ χ.ext.E χ.ext.t).homSpan A D) :
    genQ₂ χ (h * g) hhg = genQ₂ χ g hg ≫ genQ₂ χ h hh := by
  unfold genQ₂
  rw [extMap_comp hg hh, inComponent₂_comp]

/-- The generated map of an identity is the identity. -/
theorem genQ₂_one (A : Word Unit) :
    genQ₂ χ (1 : Word.Mat (extendAlphabet F₁ χ.ext.E χ.ext.t).dim A A)
      ((extendAlphabet F₁ χ.ext.E χ.ext.t).one_mem A) = 𝟙 _ := by
  unfold genQ₂
  rw [show extMap Φ χ.ext.E χ.ext.t (1 : Word.Mat (extendAlphabet F₁ χ.ext.E χ.ext.t).dim A A)
      ((extendAlphabet F₁ χ.ext.E χ.ext.t).one_mem A) = 𝟙 _ from extMap_ext (by
        change (1 : Word.Mat (extendAlphabet F₁ χ.ext.E χ.ext.t).dim A A) =
          Obj.read (liftHom χ.ext.E χ.ext.t (wordP (F₁ := F₁) A))
        rw [liftHom_wordP']
        rfl), inComponent₂_id]

/-- The generated map of a sum is the sum. -/
theorem genQ₂_add {A B : Word Unit} {g h : Word.Mat (extendAlphabet F₁ χ.ext.E χ.ext.t).dim A B}
    (hg : g ∈ (extendAlphabet F₁ χ.ext.E χ.ext.t).homSpan A B)
    (hh : h ∈ (extendAlphabet F₁ χ.ext.E χ.ext.t).homSpan A B)
    (hgh : g + h ∈ (extendAlphabet F₁ χ.ext.E χ.ext.t).homSpan A B) :
    genQ₂ χ (g + h) hgh = genQ₂ χ g hg + genQ₂ χ h hh := by
  unfold genQ₂ inComponent₂
  rw [extMap_add hg hh]
  erw [Functor.map_add, Functor.map_add]

/-- The generated map is homogeneous. -/
theorem genQ₂_smul {A B : Word Unit} (c : ℂ) {g : Word.Mat (extendAlphabet F₁ χ.ext.E χ.ext.t).dim A B}
    (hg : g ∈ (extendAlphabet F₁ χ.ext.E χ.ext.t).homSpan A B)
    (hcg : c • g ∈ (extendAlphabet F₁ χ.ext.E χ.ext.t).homSpan A B) :
    genQ₂ χ (c • g) hcg = c • genQ₂ χ g hg := by
  unfold genQ₂ inComponent₂
  rw [extMap_smul c hg]
  erw [Functor.map_smul, Functor.map_smul]

/-- The generated map of an adjoint is the adjoint. -/
theorem genQ₂_adjoint {A B : Word Unit} {g : Word.Mat (extendAlphabet F₁ χ.ext.E χ.ext.t).dim A B}
    (hg : g ∈ (extendAlphabet F₁ χ.ext.E χ.ext.t).homSpan A B)
    (hgh : gᴴ ∈ (extendAlphabet F₁ χ.ext.E χ.ext.t).homSpan B A) :
    genQ₂ χ gᴴ hgh = (component₂Dagger χ).adjoint (genQ₂ χ g hg) := by
  unfold genQ₂ inComponent₂
  rw [extMap_adjoint hg]
  exact (congrArg (toComponent₂ χ).map (χ.ext.daggerFibre'.daggerOpened_source _).symm).trans
    (toComponent₂_map_adjoint χ _)

variable (χ) in
/-- **The unit component read with the extras.** -/
abbrev toExtComponent : K.Component χ ⥤ Component₂ χ := kernelLift (toExtended χ)

/-- Passing to the extended component after the component. -/
theorem toExtComponent_inComponent {X Y : Φ.Ranges} (f : X ⟶ Y) :
    (toExtComponent χ).map (K.inComponent χ f) =
      inComponent₂ χ ((rangeInclusion χ.ext.E χ.ext.t Φ).map f) := by
  change (toComponent₂ χ).map (χ.ext.mapO.map ((CompactOpening.inclusion (centralImage K.J) K.fib).map f)) = _
  unfold inComponent₂
  congr 1
  exact (mapHom_source _ _ f).trans (by rfl)

/-- A generated map of `F₁` read with the extras is the reading of its arrow on the unit
component. -/
theorem toExtComponent_genQ {A B : Word Unit} {m : Word.Mat F₁.dim A B} (hm : m ∈ F₁.homSpan A B) :
    genQ₂ χ m (homSpan_le_extend A B hm) =
      (toExtComponent χ).map (genQ K χ (Obj.ofMem (X := ⟨A⟩) (Y := ⟨B⟩) m hm)) := by
  unfold genQ₂ genQ
  rw [toExtComponent_inComponent, extMap_lift]

set_option maxHeartbeats 1000000 in
/-- The generated map of a Kronecker product is the tensor product. -/
theorem genQ₂_tensor {A B A' B' : Word Unit}
    {g : Word.Mat (extendAlphabet F₁ χ.ext.E χ.ext.t).dim A B}
    {h : Word.Mat (extendAlphabet F₁ χ.ext.E χ.ext.t).dim A' B'}
    (hg : g ∈ (extendAlphabet F₁ χ.ext.E χ.ext.t).homSpan A B)
    (hh : h ∈ (extendAlphabet F₁ χ.ext.E χ.ext.t).homSpan A' B')
    (hgh : (g ⊗ₖ h : Word.Mat (extendAlphabet F₁ χ.ext.E χ.ext.t).dim (.tensor A A') (.tensor B B')) ∈
      (extendAlphabet F₁ χ.ext.E χ.ext.t).homSpan (.tensor A A') (.tensor B B')) :
    genQ₂ χ (A := .tensor A A') (B := .tensor B B') (g ⊗ₖ h) hgh =
      (eQ₂ χ A A').hom ≫ (genQ₂ χ g hg ⊗ₘ genQ₂ χ h hh) ≫ (eQ₂ χ B B').inv := by
  unfold genQ₂ eQ₂ inComponent₂
  rw [extMap_tensor hg hh]
  erw [Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id,
    CategoryTheory.Quotient.quotient_map_tensorHom]
  have h2 : (CompactOpening.inclusion (centralImage χ.ext.J') K.fib).map
      (extMap Φ χ.ext.E χ.ext.t g hg ⊗ₘ extMap Φ χ.ext.E χ.ext.t h hh) =
      tensorArrow χ.ext.J' ((CompactOpening.inclusion (centralImage χ.ext.J') K.fib).map
        (extMap Φ χ.ext.E χ.ext.t g hg))
        ((CompactOpening.inclusion (centralImage χ.ext.J') K.fib).map (extMap Φ χ.ext.E χ.ext.t h hh)) :=
    (tensorArrow_source χ.ext.J' _ _).symm
  exact congrArg (toComponent₂ χ).map h2

variable (χ) in
/-- **The strand grade projectors read with the extras.** -/
def gradeP₂ (G : K.OpenedGrades χ) (a : G.Γ) : wQ₂ χ (.letter ()) ⟶ wQ₂ χ (.letter ()) :=
  (toExtComponent χ).map ((G.grades.projection a).app (wQ K χ (.letter ())))


end SymPlGH.Evaluation.Symmetric.CodeOpeningData
