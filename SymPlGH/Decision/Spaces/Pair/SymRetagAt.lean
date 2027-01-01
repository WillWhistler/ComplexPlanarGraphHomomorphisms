module

public import SymPlGH.Decision.Spaces.Pair.SymRetag

/-!
# Single ranges of nested symmetric ranges

See Section 44 (the graded test over the resulting sum of corners) with Lemma 43.1 (the minimal unit
projections act equally from both sides of every object by naturality with the unit). A range of the symmetric
ranges of a unit endomorphism `e` whose object is a symmetric range of `e'` is read as a range of the symmetric ranges
of `e'` (`symRetagAt`): the same idempotent on the same object, with no inclusion of the symmetric ranges of `e` among
those of `e'`. Arrows are the same arrows of the underlying ranges (`symRetagAtM`, `symUnretagAtM`), so composition,
tensor products, the structure isomorphisms and adjoints are kept on the nose.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Symmetry

universe u v

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

section RetagAt

variable {e e' : 𝟙_ C ⟶ 𝟙_ C}

/-- **A range of the symmetric ranges of `e` whose object is a symmetric range of `e'`, as a range of the symmetric
ranges of `e'`**: the same idempotent on the same object. -/
abbrev symRetagAt (Y : TargetRanges (symDagger d e)) (hY : SymRange d e' Y.obj.X.obj) : TargetRanges (symDagger d e') :=
  ⟨⟨⟨Y.obj.X.obj, hY⟩, ObjectProperty.homMk Y.obj.p.hom,
      ObjectProperty.hom_ext _ (congrArg (fun f => f.hom) Y.obj.idem)⟩,
    ObjectProperty.hom_ext _ (congrArg (fun f => f.hom)
      (show (symDagger d e).adjoint Y.obj.p = Y.obj.p from Y.property))⟩

variable {Y Y' Y'' : TargetRanges (symDagger d e)} {hY : SymRange d e' Y.obj.X.obj}
  {hY' : SymRange d e' Y'.obj.X.obj} {hY'' : SymRange d e' Y''.obj.X.obj}

/-- An arrow of ranges of the symmetric ranges of `e` between retagged ranges: the same arrow. -/
def symRetagAtM (f : Y ⟶ Y') : symRetagAt Y hY ⟶ symRetagAt Y' hY' :=
  ObjectProperty.homMk ⟨ObjectProperty.homMk f.hom.f.hom, ObjectProperty.hom_ext _
    (congrArg (fun k => k.hom) f.hom.comm)⟩

/-- **An arrow between retagged ranges as an arrow of the ranges**: the same arrow. -/
def symUnretagAtM (g : symRetagAt Y hY ⟶ symRetagAt Y' hY') : Y ⟶ Y' :=
  ObjectProperty.homMk ⟨ObjectProperty.homMk g.hom.f.hom, ObjectProperty.hom_ext _
    (congrArg (fun k => k.hom) g.hom.comm)⟩

/-- Retagging the untagged map at a single range gives the map. -/
@[simp]
theorem symRetagAtM_symUnretagAtM (g : symRetagAt Y hY ⟶ symRetagAt Y' hY') :
    symRetagAtM (hY := hY) (hY' := hY') (symUnretagAtM g) = g := rfl

/-- Untagging the retagged map at a single range gives the map. -/
@[simp]
theorem symUnretagAtM_symRetagAtM (f : Y ⟶ Y') :
    symUnretagAtM (symRetagAtM (hY := hY) (hY' := hY') f) = f := rfl

variable {Y₁ Y₂ Y₃ Y₄ : TargetRanges (symDagger d e)} {h₁ : SymRange d e' Y₁.obj.X.obj}
  {h₂ : SymRange d e' Y₂.obj.X.obj} {h₃ : SymRange d e' Y₃.obj.X.obj} {h₄ : SymRange d e' Y₄.obj.X.obj}
  {h₁₃ : SymRange d e' (Y₁ ⊗ Y₃).obj.X.obj} {h₂₄ : SymRange d e' (Y₂ ⊗ Y₄).obj.X.obj}

end RetagAt

end SymPlGH.Decision.Spaces.Pair
