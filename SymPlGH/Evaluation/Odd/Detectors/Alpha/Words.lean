module

public import SymPlGH.Evaluation.Odd.Detectors.Lifts
public import SymPlGH.Evaluation.Odd.Detectors.EnvelopeDagger
public import SymPlGH.Core.Matrix.MatrixEnvelopeHalfBraiding
public import SymPlGH.Decision.Spaces.Pair.NaturalCategory
public import Mathlib.CategoryTheory.Monoidal.Free.Basic
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Words over an alphabet of objects and the detectors carried by them (Section 44)

Section 44 (each detector `X` has its passage `r^X_T`, cabled from its passage through the
letters; the objects of the natural category are products of letters and orthogonal ranges of finite sums of them;
sums and ranges are formal).

For an alphabet `L` read in the opened category by `f : L → C`:

* `AWords f` is the category induced on the free monoidal words in `L`, read by `f`; its tensor product is
  the formal one, read as the tensor product of `C`, and its adjoint is that of `C` (`AWords.dagger`);
* `AAmbient f = Mat_ (AWords f)`: finite orthogonal sums of words, with the dagger of the matrix envelope;
* an object `X` with passages through the letters (`ALetters f X`) passes every word by cabling
  (`ALetters.word`), and a word with such passages is a detector of the ambient (`aDetector`): the cabled
  passage at every summand, at the exchanged addresses.

The letters of the odd detectors are the probes of both chains and the total-zero lifts (Section 44); see
`Alpha/Lifted.lean`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Detectors.LiftDagger

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {L : Type}

/-- The reading of a word in the alphabet. -/
abbrev aread (f : L → C) : FreeMonoidalCategory L → C := FreeMonoidalCategory.projectObj f

/-- **The category of words over an alphabet**, induced by the opened category. -/
abbrev AWords (f : L → C) := InducedCategory C (aread f)

variable {f : L → C}

/-- The tensor product, unit and structure morphisms on `AWords f`. -/
instance aWordsMonoidalStruct : MonoidalCategoryStruct (AWords f) where
  tensorObj X Y := FreeMonoidalCategory.tensor X Y
  whiskerLeft X _ _ g := InducedCategory.homMk (aread f X ◁ g.hom)
  whiskerRight g Y := InducedCategory.homMk (g.hom ▷ aread f Y)
  tensorHom g h := InducedCategory.homMk (g.hom ⊗ₘ h.hom)
  tensorUnit := FreeMonoidalCategory.unit
  associator X Y Z := InducedCategory.isoMk (α_ (aread f X) (aread f Y) (aread f Z))
  leftUnitor X := InducedCategory.isoMk (λ_ (aread f X))
  rightUnitor X := InducedCategory.isoMk (ρ_ (aread f X))

namespace AWords

/-- The underlying map of a left whiskering of words is the left whiskering of readings. -/
@[simp] theorem whiskerLeft_hom (X : AWords f) {Y Z : AWords f} (g : Y ⟶ Z) :
    (X ◁ g).hom = aread f X ◁ g.hom := rfl
/-- The underlying map of a right whiskering of words is the right whiskering of readings. -/
@[simp] theorem whiskerRight_hom {X Y : AWords f} (g : X ⟶ Y) (Z : AWords f) :
    (g ▷ Z).hom = g.hom ▷ aread f Z := rfl
/-- The underlying map of a tensor product of word maps is the tensor product. -/
@[simp] theorem tensorHom_hom {X Y X' Y' : AWords f} (g : X ⟶ Y) (h : X' ⟶ Y') :
    (g ⊗ₘ h).hom = g.hom ⊗ₘ h.hom := rfl
/-- The underlying map of the associator of words is the associator of readings. -/
@[simp] theorem associator_hom_hom (X Y Z : AWords f) :
    (α_ X Y Z).hom.hom = (α_ (aread f X) (aread f Y) (aread f Z)).hom := rfl
/-- The underlying map of the inverse associator of words is the inverse associator of readings. -/
@[simp] theorem associator_inv_hom (X Y Z : AWords f) :
    (α_ X Y Z).inv.hom = (α_ (aread f X) (aread f Y) (aread f Z)).inv := rfl
/-- The underlying map of the left unitor of words is the left unitor of the reading. -/
@[simp] theorem leftUnitor_hom_hom (X : AWords f) : (λ_ X).hom.hom = (λ_ (aread f X)).hom := rfl
/-- The underlying map of the inverse left unitor of words is the inverse left unitor. -/
@[simp] theorem leftUnitor_inv_hom (X : AWords f) : (λ_ X).inv.hom = (λ_ (aread f X)).inv := rfl
/-- The underlying map of the right unitor of words is the right unitor of the reading. -/
@[simp] theorem rightUnitor_hom_hom (X : AWords f) : (ρ_ X).hom.hom = (ρ_ (aread f X)).hom := rfl
/-- The underlying map of the inverse right unitor of words is the inverse right unitor. -/
@[simp] theorem rightUnitor_inv_hom (X : AWords f) : (ρ_ X).inv.hom = (ρ_ (aread f X)).inv := rfl

end AWords

open AWords in
/-- The monoidal structure on `AWords f`. -/
instance aWordsMonoidal : MonoidalCategory (AWords f) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun _ _ => by ext; exact id_tensorHom_id _ _)
    (id_tensorHom := fun _ _ _ _ => by ext; exact id_tensorHom _ _)
    (tensorHom_id := fun _ _ => by ext; exact tensorHom_id _ _)
    (tensorHom_comp_tensorHom := fun _ _ _ _ => by ext; exact tensorHom_comp_tensorHom _ _ _ _)
    (associator_naturality := fun _ _ _ => by ext; exact associator_naturality _ _ _)
    (leftUnitor_naturality := fun _ => by
      ext; simp only [InducedCategory.comp_hom, InducedCategory.id_hom, tensorHom_hom,
        associator_hom_hom, leftUnitor_hom_hom, rightUnitor_hom_hom]; monoidal)
    (rightUnitor_naturality := fun _ => by
      ext; simp only [InducedCategory.comp_hom, InducedCategory.id_hom, tensorHom_hom,
        associator_hom_hom, leftUnitor_hom_hom, rightUnitor_hom_hom]; monoidal)
    (pentagon := fun _ _ _ _ => by
      ext; simp only [InducedCategory.comp_hom, InducedCategory.id_hom, tensorHom_hom,
        associator_hom_hom, leftUnitor_hom_hom, rightUnitor_hom_hom]; monoidal)
    (triangle := fun _ _ => by
      ext; simp only [InducedCategory.comp_hom, InducedCategory.id_hom, tensorHom_hom,
        associator_hom_hom, leftUnitor_hom_hom, rightUnitor_hom_hom]; monoidal)

namespace AWords

/-- The underlying map of a sum of word maps is the sum. -/
@[simp] theorem add_hom {X Y : AWords f} (g h : X ⟶ Y) : (g + h).hom = g.hom + h.hom := rfl
/-- The underlying map of the zero word map is zero. -/
@[simp] theorem zero_hom {X Y : AWords f} : (0 : X ⟶ Y).hom = 0 := rfl
/-- The underlying map of a scalar multiple of a word map is the scalar multiple. -/
@[simp] theorem smul_hom {X Y : AWords f} (c : ℂ) (g : X ⟶ Y) : (c • g).hom = c • g.hom := rfl

end AWords

/-- The tensor product on `AWords f` is additive in each variable. -/
instance aWordsMonoidalPreadditive : MonoidalPreadditive (AWords f) where
  whiskerLeft_zero := by intros; ext; exact MonoidalPreadditive.whiskerLeft_zero
  zero_whiskerRight := by intros; ext; exact MonoidalPreadditive.zero_whiskerRight
  whiskerLeft_add := by intros; ext; exact MonoidalPreadditive.whiskerLeft_add _ _
  add_whiskerRight := by intros; ext; exact MonoidalPreadditive.add_whiskerRight _ _

/-- The tensor product on `AWords f` is `ℂ`-linear in each variable. -/
instance aWordsMonoidalLinear : MonoidalLinear ℂ (AWords f) where
  whiskerLeft_smul := by intros; ext; exact MonoidalLinear.whiskerLeft_smul _ _ _
  smul_whiskerRight := by intros; ext; exact MonoidalLinear.smul_whiskerRight _ _ _

variable (d : MonoidalDagger C)

/-- The dagger of the words: the adjoint of the opened category. -/
def AWords.dagger (f : L → C) : MonoidalDagger (AWords f) where
  adjoint :=
    { toFun := fun g => InducedCategory.homMk (d.adjoint g.hom)
      map_add' := fun g h => by ext; simp
      map_smul' := fun c g => by ext; simp }
  adjoint_adjoint g := by ext; simp
  adjoint_comp g h := by ext; simp
  adjoint_id X := by ext; simp
  adjoint_whiskerLeft X _ _ g := by ext; exact d.adjoint_whiskerLeft _ _
  adjoint_whiskerRight g Z := by ext; exact d.adjoint_whiskerRight _ _
  adjoint_associator X Y Z := by ext; exact d.adjoint_associator _ _ _
  adjoint_leftUnitor X := by ext; exact d.adjoint_leftUnitor _
  adjoint_rightUnitor X := by ext; exact d.adjoint_rightUnitor _

/-- The underlying map of the adjoint of a word map is the adjoint. -/
@[simp] theorem AWords.dagger_adjoint_hom {X Y : AWords f} (g : X ⟶ Y) :
    ((AWords.dagger d f).adjoint g).hom = d.adjoint g.hom := rfl

/-- **The ambient**: finite orthogonal sums of words. -/
abbrev AAmbient (f : L → C) := Mat_ (AWords f)

/-- The dagger of the ambient. -/
def aAmbientDagger (f : L → C) : MonoidalDagger (AAmbient f) :=
  Envelope.monoidalDagger (AWords.dagger d f)

variable {d}

/-- Passages of an object of the opened category through the letters. -/
abbrev ALetters (d : MonoidalDagger C) (f : L → C) (X : C) := ∀ l, Passage d X (f l)

/-- **The cabled passage through a word.** -/
def ALetters.word {X : C} (p : ALetters d f X) :
    ∀ w : FreeMonoidalCategory L, Passage d X (aread f w)
  | .of l => p l
  | .unit => Passage.throughUnit X
  | .tensor A B => (ALetters.word p A).cable (ALetters.word p B)

/-- The passage of a detector through a tensor word is the cable of its passages through the
    factors. -/
@[simp] theorem ALetters.word_tensor {X : C} (p : ALetters d f X)
    (A B : FreeMonoidalCategory L) :
    p.word (.tensor A B) = (p.word A).cable (p.word B) := rfl

/-- The passage of a detector through the unit word is the passage through the unit. -/
@[simp] theorem ALetters.word_unit {X : C} (p : ALetters d f X) :
    p.word .unit = Passage.throughUnit X := rfl

end SymPlGH.Evaluation.Odd.Detectors.Alpha
