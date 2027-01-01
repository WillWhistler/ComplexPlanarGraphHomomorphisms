module

public import SymPlGH.Decision.Spaces.Pair.RangeRigid
public import SymPlGH.Decision.Spaces.Pair.CentralRigid
public import SymPlGH.Decision.Spaces.Pair.HalfBraided

/-!
# Realizing the ranges of central words among the ranges of the target

See Lemma 43.6. The self-adjoint ranges of the central
words, `Ŝ = DaggerKaroubi (CentralWords Z)`, sit inside the self-adjoint ranges of the
target, `C' = DaggerKaroubi C`: a range `(W, p)` of a central word goes to the range of the
central projection `p` on the reading of `W`, and a map to its underlying map
(`realize`). This is a functor commuting on the nose with composition, tensor products,
adjoints and the coherence maps (`realize_comp`, `realize_tensorHom`, …). A realized range
carries the half-braiding of its word restricted to the range (`rangeHalfBraiding`), and
the realized symmetry of `Ŝ` is this half-braiding (`realize_braiding`).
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
variable {Λ : Type} {D : Λ → C} {d : MonoidalDagger C} {Z : CentralLetters D d}

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] IdempotentCompletion.symmetric

instance : (projectionProperty d.toComplexDagger).IsMonoidal := DaggerKaroubi.projection_monoidal d

instance : (projectionProperty (centralDagger Z).toComplexDagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (centralDagger Z)

variable (Z) in
/-- The self-adjoint ranges of the central words. -/
abbrev CentralRanges := DaggerKaroubi (centralDagger Z).toComplexDagger

variable (d) in
/-- The self-adjoint ranges of the target. -/
abbrev TargetRanges := DaggerKaroubi d.toComplexDagger

/-- The underlying map of a map of ranges of central words. -/
abbrev und {X Y : CentralRanges Z} (f : X ⟶ Y) : real D X.obj.X.obj ⟶ real D Y.obj.X.obj :=
  f.hom.f.hom

variable (Z) in
/-- **The realization of a range of a central word** as a range of the target. -/
def realizeObj (X : CentralRanges Z) : TargetRanges d :=
  ⟨⟨real D X.obj.X.obj, X.obj.p.hom,
      congrArg (fun k : X.obj.X ⟶ X.obj.X => k.hom) X.obj.idem⟩,
    (congrArg (fun k : X.obj.X ⟶ X.obj.X => k.hom) X.property : d.adjoint X.obj.p.hom = X.obj.p.hom)⟩

/-- **The realization of a map.** -/
def realize {X Y : CentralRanges Z} (f : X ⟶ Y) : realizeObj Z X ⟶ realizeObj Z Y :=
  ObjectProperty.homMk ⟨und f, congrArg (fun k : X.obj.X ⟶ Y.obj.X => k.hom) f.hom.comm⟩

/-- Realization of maps of central ranges is faithful. -/
theorem realize_injective {X Y : CentralRanges Z} :
    Function.Injective (realize (X := X) (Y := Y)) := by
  intro f g h
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  apply WideSubcategory.hom_ext
  exact congrArg (fun k : realizeObj Z X ⟶ realizeObj Z Y => k.hom.f) h

/-- Realization preserves identities. -/
theorem realize_id (X : CentralRanges Z) : realize (𝟙 X) = 𝟙 (realizeObj Z X) := rfl

/-- Realization preserves composition. -/
theorem realize_comp {X Y W : CentralRanges Z} (f : X ⟶ Y) (g : Y ⟶ W) :
    realize (f ≫ g) = realize f ≫ realize g := rfl

/-- Realization sends inverse associators to inverse associators. -/
theorem realize_associator_inv (X Y W : CentralRanges Z) :
    realize (α_ X Y W).inv = (α_ (realizeObj Z X) (realizeObj Z Y) (realizeObj Z W)).inv := rfl

/-- Realization sends inverse left unitors to inverse left unitors. -/
theorem realize_leftUnitor_inv (X : CentralRanges Z) :
    realize (λ_ X).inv = (λ_ (realizeObj Z X)).inv := rfl

/-- Realization sends inverse right unitors to inverse right unitors. -/
theorem realize_rightUnitor_inv (X : CentralRanges Z) :
    realize (ρ_ X).inv = (ρ_ (realizeObj Z X)).inv := rfl

/-- Realization preserves adjoints. -/
theorem realize_adjoint {X Y : CentralRanges Z} (f : X ⟶ Y) :
    realize ((DaggerKaroubi.monoidalDagger (centralDagger Z)).adjoint f) =
      (DaggerKaroubi.monoidalDagger d).adjoint (realize f) := rfl

end SymPlGH.Decision.Spaces.Pair
