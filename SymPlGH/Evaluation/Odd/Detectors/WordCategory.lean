module

public import SymPlGH.Evaluation.Odd.Detectors.Lifts
public import Mathlib.CategoryTheory.Monoidal.Free.Basic
public import Mathlib.CategoryTheory.Monoidal.Transport
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The category of chain words (Section 44 at a support pair; Lemma 15.16)

Each detector `X` has its passage `r^X_T : X T → T X` through every product `T`
of `W` and `Wᵛ`, the empty product included (Section 44), and it realises `Q` inside
an independent word on `W` and `Wᵛ` (Section 15). The objects on which the detectors of the odd reference act
are the words in the four letters `W`, `Wᵛ`, `P`, `Q` of a `ChainData`: free monoidal words
(`FreeMonoidalCategory ChainLetter`) read in the opened category by `projectObj`
(`ChainData.letterObj`). `ChainData.Words D` is the category induced on these words by the opened
category; its tensor product of words is the formal one, read as the tensor product of the opened
category, so the monoidal structure, the `ℂ`-linear structure and the dagger are those of the opened
category (`Words.monoidalDagger`).

A family of passages of an object `X` through the four letters (`LetterPassages`) passes every word
by cabling (`LetterPassages.word`): through `A ⊗ B` it is `Passage.cable` of the passages through `A`
and `B`, through the unit the unitors.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Detectors

/-- The four letters of the chain words: the wire, its dual, the left and the right probe. -/
inductive ChainLetter
  | W
  | Wd
  | P
  | Q
  deriving DecidableEq, Inhabited

end SymPlGH.Evaluation.Odd.Detectors

namespace SymPlGH.Evaluation.Odd.Chains.ChainData

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.LiftDagger

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d} (D : ChainData d act)

/-- The reading of the letters in the opened category. -/
def letterObj : ChainLetter → C
  | .W => D.W
  | .Wd => D.Wd
  | .P => D.P.obj
  | .Q => D.Q.obj

/-- The reading of a word in the opened category. -/
abbrev wordRead : FreeMonoidalCategory ChainLetter → C :=
  FreeMonoidalCategory.projectObj D.letterObj

/-- **The category of chain words**, induced by the opened category. -/
abbrev Words := InducedCategory C D.wordRead

end SymPlGH.Evaluation.Odd.Chains.ChainData

namespace SymPlGH.Evaluation.Odd.Detectors.Words

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors.LiftDagger

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d} {D : ChainData d act}

/-- The tensor product, unit and structure morphisms on `D.Words`. -/
instance wordsMonoidalStruct : MonoidalCategoryStruct D.Words where
  tensorObj X Y := FreeMonoidalCategory.tensor X Y
  whiskerLeft X _ _ f := InducedCategory.homMk (D.wordRead X ◁ f.hom)
  whiskerRight f Y := InducedCategory.homMk (f.hom ▷ D.wordRead Y)
  tensorHom f g := InducedCategory.homMk (f.hom ⊗ₘ g.hom)
  tensorUnit := FreeMonoidalCategory.unit
  associator X Y Z := InducedCategory.isoMk (α_ (D.wordRead X) (D.wordRead Y) (D.wordRead Z))
  leftUnitor X := InducedCategory.isoMk (λ_ (D.wordRead X))
  rightUnitor X := InducedCategory.isoMk (ρ_ (D.wordRead X))

/-- The underlying map of a left whiskering of chain words is the left whiskering of readings. -/
@[simp] theorem whiskerLeft_hom (X : D.Words) {Y Z : D.Words} (f : Y ⟶ Z) :
    (X ◁ f).hom = D.wordRead X ◁ f.hom := rfl
/-- The underlying map of a right whiskering of chain words is the right whiskering of readings. -/
@[simp] theorem whiskerRight_hom {X Y : D.Words} (f : X ⟶ Y) (Z : D.Words) :
    (f ▷ Z).hom = f.hom ▷ D.wordRead Z := rfl
/-- The underlying map of a tensor product of chain word maps is the tensor product. -/
@[simp] theorem tensorHom_hom {X Y X' Y' : D.Words} (f : X ⟶ Y) (g : X' ⟶ Y') :
    (f ⊗ₘ g).hom = f.hom ⊗ₘ g.hom := rfl
/-- The underlying map of the associator of chain words is the associator of readings. -/
@[simp] theorem associator_hom_hom (X Y Z : D.Words) :
    (α_ X Y Z).hom.hom = (α_ (D.wordRead X) (D.wordRead Y) (D.wordRead Z)).hom := rfl
/-- The underlying map of the inverse associator of chain words is the inverse associator. -/
@[simp] theorem associator_inv_hom (X Y Z : D.Words) :
    (α_ X Y Z).inv.hom = (α_ (D.wordRead X) (D.wordRead Y) (D.wordRead Z)).inv := rfl
/-- The underlying map of the left unitor of chain words is the left unitor. -/
@[simp] theorem leftUnitor_hom_hom (X : D.Words) : (λ_ X).hom.hom = (λ_ (D.wordRead X)).hom := rfl
/-- The underlying map of the inverse left unitor of chain words is the inverse left unitor. -/
@[simp] theorem leftUnitor_inv_hom (X : D.Words) : (λ_ X).inv.hom = (λ_ (D.wordRead X)).inv := rfl
/-- The underlying map of the right unitor of chain words is the right unitor. -/
@[simp] theorem rightUnitor_hom_hom (X : D.Words) : (ρ_ X).hom.hom = (ρ_ (D.wordRead X)).hom := rfl
/-- The underlying map of the inverse right unitor of chain words is the inverse right unitor. -/
@[simp] theorem rightUnitor_inv_hom (X : D.Words) : (ρ_ X).inv.hom = (ρ_ (D.wordRead X)).inv := rfl

/-- The monoidal structure on `D.Words`. -/
instance wordsMonoidal : MonoidalCategory D.Words :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun _ _ => by ext; exact id_tensorHom_id _ _)
    (id_tensorHom := fun _ _ _ _ => by ext; exact id_tensorHom _ _)
    (tensorHom_id := fun _ _ => by ext; exact tensorHom_id _ _)
    (tensorHom_comp_tensorHom := fun _ _ _ _ => by ext; exact tensorHom_comp_tensorHom _ _ _ _)
    (associator_naturality := fun _ _ _ => by ext; exact associator_naturality _ _ _)
    (leftUnitor_naturality := fun _ => by
      ext; simp only [InducedCategory.comp_hom, InducedCategory.id_hom, tensorHom_hom, associator_hom_hom, leftUnitor_hom_hom, rightUnitor_hom_hom]; monoidal)
    (rightUnitor_naturality := fun _ => by
      ext; simp only [InducedCategory.comp_hom, InducedCategory.id_hom, tensorHom_hom, associator_hom_hom, leftUnitor_hom_hom, rightUnitor_hom_hom]; monoidal)
    (pentagon := fun _ _ _ _ => by
      ext; simp only [InducedCategory.comp_hom, InducedCategory.id_hom, tensorHom_hom, associator_hom_hom, leftUnitor_hom_hom, rightUnitor_hom_hom]; monoidal)
    (triangle := fun _ _ => by
      ext; simp only [InducedCategory.comp_hom, InducedCategory.id_hom, tensorHom_hom, associator_hom_hom, leftUnitor_hom_hom, rightUnitor_hom_hom]; monoidal)

/-- The underlying map of a sum of chain word maps is the sum. -/
@[simp] theorem add_hom {X Y : D.Words} (f g : X ⟶ Y) : (f + g).hom = f.hom + g.hom := rfl
/-- The underlying map of the zero chain word map is zero. -/
@[simp] theorem zero_hom {X Y : D.Words} : (0 : X ⟶ Y).hom = 0 := rfl
/-- The underlying map of a scalar multiple of a chain word map is the scalar multiple. -/
@[simp] theorem smul_hom {X Y : D.Words} (c : ℂ) (f : X ⟶ Y) : (c • f).hom = c • f.hom := rfl

/-- The tensor product on `D.Words` is additive in each variable. -/
instance wordsMonoidalPreadditive : MonoidalPreadditive D.Words where
  whiskerLeft_zero := by intros; ext; exact MonoidalPreadditive.whiskerLeft_zero
  zero_whiskerRight := by intros; ext; exact MonoidalPreadditive.zero_whiskerRight
  whiskerLeft_add := by intros; ext; exact MonoidalPreadditive.whiskerLeft_add _ _
  add_whiskerRight := by intros; ext; exact MonoidalPreadditive.add_whiskerRight _ _

/-- The tensor product on `D.Words` is `ℂ`-linear in each variable. -/
instance wordsMonoidalLinear : MonoidalLinear ℂ D.Words where
  whiskerLeft_smul := by intros; ext; exact MonoidalLinear.whiskerLeft_smul _ _ _
  smul_whiskerRight := by intros; ext; exact MonoidalLinear.smul_whiskerRight _ _ _

/-- The dagger of the words: the adjoint of the opened category. -/
def monoidalDagger (D : ChainData d act) : MonoidalDagger D.Words where
  adjoint :=
    { toFun := fun f => InducedCategory.homMk (d.adjoint f.hom)
      map_add' := fun f g => by ext; simp
      map_smul' := fun c f => by ext; simp }
  adjoint_adjoint f := by ext; simp
  adjoint_comp f g := by ext; simp
  adjoint_id X := by ext; simp
  adjoint_whiskerLeft X _ _ f := by ext; exact d.adjoint_whiskerLeft _ _
  adjoint_whiskerRight f Z := by ext; exact d.adjoint_whiskerRight _ _
  adjoint_associator X Y Z := by ext; exact d.adjoint_associator _ _ _
  adjoint_leftUnitor X := by ext; exact d.adjoint_leftUnitor _
  adjoint_rightUnitor X := by ext; exact d.adjoint_rightUnitor _

/-- The underlying map of an adjoint of chain words is the adjoint. -/
@[simp] theorem monoidalDagger_adjoint_hom {X Y : D.Words} (f : X ⟶ Y) :
    ((monoidalDagger D).adjoint f).hom = d.adjoint f.hom := rfl

end SymPlGH.Evaluation.Odd.Detectors.Words

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  LiftDagger

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d} {D : ChainData d act}

/-- Passages of an object of the opened category through the four letters. -/
abbrev LetterPassages (D : ChainData d act) (X : C) := ∀ l, Passage d X (D.letterObj l)

/-- **The cabled passage through a word.** -/
def LetterPassages.word {X : C} (p : LetterPassages D X) :
    ∀ w : FreeMonoidalCategory ChainLetter, Passage d X (D.wordRead w)
  | .of l => p l
  | .unit => Passage.throughUnit X
  | .tensor A B => (LetterPassages.word p A).cable (LetterPassages.word p B)

/-- The passage through a tensor of chain words is the cable of the passages. -/
@[simp] theorem LetterPassages.word_tensor {X : C} (p : LetterPassages D X)
    (A B : FreeMonoidalCategory ChainLetter) :
    p.word (.tensor A B) = (p.word A).cable (p.word B) := rfl

/-- The passage through the unit chain word is the passage through the unit. -/
@[simp] theorem LetterPassages.word_unit {X : C} (p : LetterPassages D X) :
    p.word .unit = Passage.throughUnit X := rfl

end SymPlGH.Evaluation.Odd.Detectors
