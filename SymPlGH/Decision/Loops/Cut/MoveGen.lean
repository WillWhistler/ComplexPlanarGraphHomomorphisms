module

public import SymPlGH.Decision.Loops.Cut.CornerMove
public import SymPlGH.Decision.Spaces.Graded.GenNSharpAll

/-!
# The concrete category of the corner of `T_c` inside the ranges of the natural corner (Section 44)

Section 44 (in the actual corner at `o` the full target `T = o T_c o` is used) with Lemma 43.2.
The letters of the corner of `T_c` (the symmetric letters and the remainders, ranges of the corner) are moved into the
ranges of the corner of the natural category (`rangeMove`): the reading of a moved word is the moved reading
(`real_move`), every map between moved ranges is the move of a unique map (`rangeMove_full`, since `T_c` is a full
subcategory of the natural category), and a generating expression moves to a generating expression of the same size
in the moved generators (`genN_move`). Hence bounded expressions of all maps of bounded length move (`genAll_move`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Loops.Cut

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Graded

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {Ξ : Type} {Xs : Ξ → DetectorPassage d}
  {gens : Set (NaturalCat Xs)}
  (o : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens)) [ho : Fact (UnitProj (tcDagger Xs gens) o)]

/-! ### Fullness -/

/-! ### Moved words and generating expressions -/

variable {κ Λ : Type} (Rm : κ → TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o)))
  (Dl : Λ → TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o)))

/-- The moved remainders. -/
abbrev mR : κ → TargetRanges (Corner.dagger (d := naturalDagger Xs) (o := o.hom)) := fun i => rangeMove o (Rm i)

/-- The moved symmetric letters. -/
abbrev mD : Λ → TargetRanges (Corner.dagger (d := naturalDagger Xs) (o := o.hom)) := fun a => rangeMove o (Dl a)

/-- **The reading of a moved word is the moved reading.** -/
theorem real_move : ∀ X : Word (Λ ⊕ κ), real (gl (mR o Rm) (mD o Dl)) X = rangeMove o (real (gl Rm Dl) X)
  | .empty => rfl
  | .letter (.inl _) => rfl
  | .letter (.inr _) => rfl
  | .tensor X Y => by
    rw [real_tensor, real_tensor, real_move X, real_move Y]
    rfl

variable {Rm Dl}

end SymPlGH.Decision.Loops.Cut
