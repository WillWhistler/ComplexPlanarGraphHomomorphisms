module

public import SymPlGH.Decision.Compile.Bal.OddCol.SymWiden
public import SymPlGH.Decision.Compile.Bal.OddCol.ExtRead
public import SymPlGH.Decision.Loops.Cut.SymMove
public import SymPlGH.Decision.Compile.Bal.Graded.OddSupplyLift

/-!
# The realized ranges of the natural category in the balanced word category

See Section 44. The ranges of the natural category of the detectors, all symmetric for
the identity of the unit (`natRanges`), are realized by the ranges of the realization of the ambient restricted to the
natural category (`natReal`). The symmetric ranges of a unit projection `e` of `T_c`, moved to the natural category
and widened, are realized exactly as by the realization of `T_c` (`natReal_obj_widen_symMove`). Letters of the
balanced word category with outer letters, each named by a range with a unitary isomorphism of its realization with
the letter, give the word functor of the realized ranges into the balanced word category (`natExtΦ`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Loops.Cut SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Structure

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

variable (Od : OddDetectorData d)

/-- **The ranges of the natural category**, as symmetric ranges of the identity of the unit. -/
abbrev natRanges : Type _ := TargetRanges (symDagger (naturalDagger Od.Xs) (𝟙 (𝟙_ (NaturalCat Od.Xs))))

/-- The monoidal dagger of the ranges of the natural category. -/
abbrev natRangesDagger : MonoidalDagger (natRanges Od) :=
  DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) (𝟙 (𝟙_ (NaturalCat Od.Xs))))

variable (G₀ : BimFunctor d F)

/-- **The realization of the ranges of the natural category**: the realization of the ambient restricted to the
natural category, on the ranges of the realized projections. -/
abbrev natReal : BimFunctor (natRangesDagger Od) F :=
  ((G₀.toNatural Od.Xs).ranges.restrictFull (SymRange (naturalDagger Od.Xs) (𝟙 (𝟙_ (NaturalCat Od.Xs))))).ranges

variable (e : 𝟙_ (NaturalComponent Od.Xs Od.gens) ⟶ 𝟙_ (NaturalComponent Od.Xs Od.gens))
  [Fact (UnitProj (tcDagger Od.Xs Od.gens) e)]

/-- The realization of the symmetric ranges of `e` in `T_c`. -/
abbrev tcSymReal : BimFunctor (DaggerKaroubi.monoidalDagger (symDagger (tcDagger Od.Xs Od.gens) e)) F :=
  ((tcRealization Od G₀).ranges.restrictFull (SymRange (tcDagger Od.Xs Od.gens) e)).ranges

/-! ### The ranges of the identities of the natural category -/

/-- **A range of the natural category as a range of the symmetric ranges of the identity**: its identity range. -/
abbrev natUnit (Y : TargetRanges (naturalDagger Od.Xs)) : natRanges Od :=
  incl (symDagger (naturalDagger Od.Xs) (𝟙 (𝟙_ (NaturalCat Od.Xs)))) ⟨Y, symRange_one Y⟩

/-- A map of ranges of the natural category between the identity ranges. -/
def natUnitMap {Y Y' : TargetRanges (naturalDagger Od.Xs)} (f : Y ⟶ Y') : natUnit Od Y ⟶ natUnit Od Y' :=
  fullMap rfl rfl (ObjectProperty.homMk f)

/-- The unit-map functor on natural target ranges preserves composition. -/
theorem natUnitMap_comp {Y Y' Y'' : TargetRanges (naturalDagger Od.Xs)} (f : Y ⟶ Y') (g : Y' ⟶ Y'') :
    natUnitMap Od (f ≫ g) = natUnitMap Od f ≫ natUnitMap Od g := rfl

/-- The unit-map functor on natural target ranges preserves adjoints. -/
theorem natUnitMap_adjoint {Y Y' : TargetRanges (naturalDagger Od.Xs)} (f : Y ⟶ Y') :
    natUnitMap Od ((DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs)).adjoint f) =
      (natRangesDagger Od).adjoint (natUnitMap Od f) := rfl

end SymPlGH.Decision.Compile.Bal.OddCol
