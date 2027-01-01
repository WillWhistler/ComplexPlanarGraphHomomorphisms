module

public import SymPlGH.Decision.Spaces.Pair.DetectorSetup
public import SymPlGH.Decision.Spaces.Pair.CentralUnits

/-!
# The pair setup of the detector ranges at a central unit component of `Tc`

Section 43 (the map `J = 1_K ⊗ √s (P_zero ⊗ 1)(1 ⊗ μ^*)` is isometric in the physical grade coordinates of
Section 17) and Lemma 43.6 (the pair criterion works on a connected component of the unit, joining two simple
units when there is a nonzero object between them, and this restriction is monoidal; the centre has simple
unit, since an endomorphism of the unit there has one scalar per simple unit and the passage equation equates
the scalars across any nonzero connecting object).

At a central unit component `c` of the natural component `Tc` (`CentralUnit`), the compressed detector ranges are
central letters of the corner, and with the compressed conjugates, the restricted functionals and finite dimension
they form the pair setup of Lemma 43.6 (`detectorPairSetupC`): the unit of the corner is nonzero, and every central
endomorphism of the unit of the corner is a scalar (`CentralUnit.corner_scalar`). A central unit component exists
when the ambient has row states, finite Hom spaces and a nonzero unit (`exists_tcCentralUnit`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Sharp SymPlGH.Tensor.Symmetry

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {Ξ : Type} {Xs : Ξ → DetectorPassage d} {gens : Set (NaturalCat Xs)}
  (R : DetectorRanges Xs gens)
  {c : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens)}
  [Fact (UnitProj (tcDagger Xs gens) c)]

/-- The unit of the corner of a central unit component is nonzero. -/
theorem CentralUnit.corner_unit_ne (hc : CentralUnit (tcDagger Xs gens) c) :
    𝟙 (𝟙_ (Corner (tcDagger Xs gens) c)) ≠ 0 := fun h =>
  hc.ne_zero (congrArg (fun f : 𝟙_ (Corner (tcDagger Xs gens) c) ⟶ 𝟙_ (Corner (tcDagger Xs gens) c) =>
    f.hom.hom.f) h)

/-- **A central unit component of `Tc` exists** in an ambient with row states, finite Hom spaces and a nonzero
unit. -/
theorem exists_tcCentralUnit (rows : ∀ X : C, d.toComplexDagger.RowState X)
    (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)) (hne : 𝟙 (𝟙_ C) ≠ 0) :
    ∃ o : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens),
      Fact (UnitProj (tcDagger Xs gens) o) ∧ CentralUnit (tcDagger Xs gens) o :=
  (exists_centralUnit (tcRowState rows) (tc_finiteDimensional fin) (tc_unit_ne_zero hne)).imp
    fun _ h => ⟨⟨h.proj⟩, h⟩

/-- **The pair setup of the detector ranges at a central unit component of `Tc`** (for Theorem 43.9): the
compressed detector ranges with their restricted passages, the compressed conjugates, the restricted functionals
and finite dimension, and the scalar central endomorphisms of the unit of the corner. -/
def detectorPairSetupC (rows : ∀ X : C, d.toComplexDagger.RowState X)
    (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)) (Q : CentralDuals R.tcRangeCentralLetters)
    (hc : CentralUnit (tcDagger Xs gens) c) :
    PairSetup (Corner.dagger (d := tcDagger Xs gens) (o := c)) (fun x => cmp c (R.letter x)) where
  Z := detectorLetters R
  Q := cmpDuals c R.tcRangeCentralLetters Q
  rows := Corner.rowState (tcRowState rows)
  fin := Corner.finiteDimensional (tc_finiteDimensional fin)
  ne := hc.corner_unit_ne
  hcu f hf := hc.corner_scalar f (isCentralUnit_of_crossing hf)

end SymPlGH.Decision.Spaces.Pair
