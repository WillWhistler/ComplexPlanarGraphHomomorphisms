module

public import SymPlGH.Evaluation.Symmetric.OrbitCutFibre
public import SymPlGH.Evaluation.Symmetric.LabelFermionFibre

/-!
# A fermion of the pointed cut category of a selected orbit

See Lemmas 17.16 and 17.27. A fermion of the pointed cut category of
a selected orbit (`CutFermion`) is an object `f` with a unitary square `ε : f ⊗ f ≅ 𝟙` whose two contractions on
`f ⊗ f ⊗ f` agree, moving every roster cut. Its roster cuts split into the pairs `{b, b ⊗ f}`
(`CutFermion.Pairs`, the set `J₀` of Lemma 17.27); the cuts are labels over the pairs and the exponents of the fermion
(`CutFermion.labels`) with the moves of the fermion (`CutFermion.move`), and a reading in the pointed cut category
has the regular fibre with the move of the fermion over the pairs (`orbitCutFermionFibre`), whose underlying regular
fibre is that over the labels of the pairs (`orbitCutFermionFibre_toRegularFibre`). The square roots of the positive
endomorphism squares of the completion, on which the roster cuts depend, are bundled as `CompletedSquareRoots`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger

universe u

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {d : ComplexDagger C} {N : CStarNorm d} [T : N.TensorContractive]
  {Ab : Type} [Group Ab] (S : CompletedOrbitSelection N Ab)

attribute [local instance] orbitFibreCompletedMonoidal orbitFibreCompletedPreadditive orbitFibreCompletedLinear
  orbitFibreResolves orbitFibreCongruence orbitFibreMonoidal orbitFibrePreadditive orbitFibreLinear
  orbitFibreKaroubiMonoidal' orbitFibreKaroubiLinear orbitFibreKaroubiPreadditive orbitFibreKaroubiMonoidalLinear
  orbitFibreProjectionMonoidal

local notation "OC" => OrbitCut N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point
local notation "DOC" => orbitCutDagger N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point

/-- **The square roots of the positive endomorphism squares of a completion**: every `f ≫ f†` has the form
`g ≫ g†`. A structure, so that two of its forms over the same completion are compared argument by argument. -/
structure CompletedSquareRoots (N₀ : CStarNorm d) : Prop where
  /-- The square root of a positive endomorphism square. -/
  square : ∀ {W X : N₀.Completed} (f : W ⟶ X), ∃ g : W ⟶ W, f ≫ N₀.dagger.adjoint f = g ≫ N₀.dagger.adjoint g

/-- **A fermion of the pointed cut category of a selected orbit** (Lemmas 17.16 and 17.27): an object with a
unitary square `ε : f ⊗ f ≅ 𝟙` whose two contractions on `f ⊗ f ⊗ f` agree, moving every roster cut. -/
structure CutFermion
    (squares : ∀ {W X : N.Completed} (f : W ⟶ X),
      ∃ g : W ⟶ W, f ≫ N.dagger.adjoint f = g ≫ N.dagger.adjoint g) where
  /-- The fermion. -/
  obj : OC
  /-- The square of the fermion. -/
  square : obj ⊗ obj ≅ 𝟙_ (OC)
  /-- The square is unitary. -/
  unitary : (DOC).adjoint square.hom = square.inv
  /-- The two contractions of `f ⊗ f ⊗ f` agree. -/
  contracts : (α_ obj obj obj).hom ≫ (obj ◁ square.hom) ≫ (ρ_ obj).hom = (square.hom ▷ obj) ≫ (λ_ obj).hom
  /-- The fermion moves every roster cut. -/
  free : ∀ r, (orbitRosterPointed S squares).labelShift square r ≠ r

namespace CutFermion

variable {S} {squares : ∀ {W X : N.Completed} (f : W ⟶ X),
  ∃ g : W ⟶ W, f ≫ N.dagger.adjoint f = g ≫ N.dagger.adjoint g} (cf : CutFermion S squares)

/-- The pairs `{b, b ⊗ f}` of roster cuts: the set `J₀` of Lemma 17.27. -/
abbrev Pairs : Type := (orbitRosterPointed S squares).FermionPairs cf.square

/-- The roster cuts as labels over the pairs and the exponents of the fermion. -/
abbrev labels : PointedLabels (DOC) (cf.Pairs × Bool) :=
  (orbitRosterPointed S squares).fermionLabels cf.square cf.free

/-- **The moves of the roster cuts by the fermion** (Lemma 17.16). -/
def move : FermionMove cf.labels cf.obj cf.square :=
  (orbitRosterPointed S squares).fermionMove cf.square cf.unitary cf.contracts cf.free

end CutFermion

variable {L : Type} {A : Alphabet L}
  {squares : ∀ {W X : N.Completed} (f : W ⟶ X), ∃ g : W ⟶ W, f ≫ N.dagger.adjoint f = g ≫ N.dagger.adjoint g}

end SymPlGH.Evaluation.Symmetric
