module

public import SymPlGH.Decision.Spaces.Pair.Realize
public import SymPlGH.Decision.Spaces.Pair.Lift
public import SymPlGH.Decision.Spaces.Pair.Signs

/-!
# Half-braidings of realized ranges of central words

See Lemma 43.6. The cabled half-braiding of a central word
is a unitary half-braiding in the target (`wordHalfBraiding`); restricted to a central
projection it gives the half-braiding of the realized range (`rangeHalfBraiding`), and the
realized symmetry of the ranges of central words is this half-braiding
(`realize_braiding`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {Λ : Type} {D : Λ → C} {d : MonoidalDagger C}

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] IdempotentCompletion.symmetric

variable (Z : CentralLetters D d)

/-- **The cabled half-braiding of a central word.** -/
def wordHalfBraiding (W : Word Λ) : HalfBraiding d (real D W) where
  hb Y := Z.crossing W Y
  natural f := Z.crossing_natural W f
  tensor Y Y' := Z.crossing_tensor W Y Y'
  unit := Z.crossing_unit W
  unitary Y := Z.adjoint_crossing_comp W Y
  unitary' Y := crossing_comp_adjoint Z W Y

variable {Z}

/-- **The half-braiding of a realized range** of a central word. -/
def rangeHalfBraiding (X : CentralRanges Z) :
    HalfBraiding (DaggerKaroubi.monoidalDagger d) (realizeObj Z X) :=
  liftHalfBraiding (wordHalfBraiding Z X.obj.X.obj) X.obj.p.hom
    (congrArg (fun k : X.obj.X ⟶ X.obj.X => k.hom) X.obj.idem)
    (congrArg (fun k : X.obj.X ⟶ X.obj.X => k.hom) X.property) X.obj.p.2

/-- The realization of the braiding of central ranges is the half braiding of the range. -/
theorem realize_braiding (X Y : CentralRanges Z) :
    realize (β_ X Y).hom = (rangeHalfBraiding X).hb (realizeObj Z Y) := rfl

end SymPlGH.Decision.Spaces.Pair
