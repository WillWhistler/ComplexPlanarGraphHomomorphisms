module

public import SymPlGH.Decision.Spaces.Pair.NaturalDetectorRanges
public import SymPlGH.Decision.Spaces.Pair.NaturalComponent
public import SymPlGH.Decision.Spaces.Pair.CompressCentral
public import SymPlGH.Decision.Spaces.Pair.CornerSums
public import SymPlGH.Decision.Spaces.Pair.SimpleUnits

/-!
# The pair setup of the detector ranges at a simple unit of `Tc`

Lemma 43.6 (the pair criterion: for a simple unit `o` the remainder may be compressed as a whole and each
central factor separately; naturality at `o` gives `o Z = Z o` for a central object …, and its restricted
passage is a half-braiding in the corner), Section 44 (every simple-unit corner of `Tc` satisfies the pair criterion)
and Section 43 (the detector `Z_P = F(Z)` of the case of a nonzero moment at an odd degree).

For detectors `Xs` of an ambient category with ranges `R : DetectorRanges Xs gens` and a simple unit
`o` of the natural component `Tc`, the compressed detector ranges `cmp o (R.letter x)` are central
letters of the corner `Corner dT o` (`cmpLetters`); with conjugates of the detector ranges, compressed
to the corner (`cmpDuals`), the ambient
functionals and finite dimension, they form the pair setup of Lemma 43.6
(`detectorPairSetup`). The unit of the corner is scalar-simple (`detector_scalarSimple`), and ambient
orthogonal sums with natural inclusions give orthogonal sums of the corner
(`detector_hasOrthSums`).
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
  {o : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens)}
  [Fact (UnitProj (tcDagger Xs gens) o)]

/-- **The unit of a simple-unit corner of `Tc` is scalar-simple** (Lemma 43.6 and Section 44). -/
theorem detector_scalarSimple (ho : SimpleUnit (tcDagger Xs gens) o) :
    ScalarSimple (𝟙_ (Corner (tcDagger Xs gens) o)) :=
  Corner.unit_scalarSimple ho.ne_zero ho.minimal

/-- **Orthogonal sums of a corner of `Tc`** from ambient orthogonal sums whose inclusions satisfy
the relations of Section 44 for every detector. -/
theorem detector_hasOrthSums
    (sums : ∀ (n : ℕ) (A : Fin n → C), ∃ (X : C) (O : OrthDecomp d X n A),
      ∀ j x, (Xs x).Natural (O.ι j)) :
    HasOrthSums (Corner.dagger (d := tcDagger Xs gens) (o := o)) :=
  corner_has_orth_sums (tc_hasOrthSums sums)

/-- The compressed detector ranges as central letters of the corner (Section 44). -/
abbrev detectorLetters :
    CentralLetters (fun x => cmp o (R.letter x)) (Corner.dagger (d := tcDagger Xs gens) (o := o)) :=
  cmpLetters o R.tcRangeCentralLetters

/-- **The pair setup of the detector ranges at a simple unit of `Tc`** (Lemma 43.6 and Sections 43 and 44): the
compressed detector ranges with their restricted passages, the compressed conjugates
of the detector ranges with central cups and caps, the ambient functionals and finite dimension restricted to the
corner,
and the scalar central endomorphisms of its unit. -/
def detectorPairSetup (rows : ∀ X : C, d.toComplexDagger.RowState X)
    (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)) (Q : CentralDuals R.tcRangeCentralLetters)
    (ho : SimpleUnit (tcDagger Xs gens) o) :
    PairSetup (Corner.dagger (d := tcDagger Xs gens) (o := o)) (fun x => cmp o (R.letter x)) where
  Z := detectorLetters R
  Q := cmpDuals o R.tcRangeCentralLetters Q
  rows := Corner.rowState (tcRowState rows)
  fin := Corner.finiteDimensional (tc_finiteDimensional fin)
  ne := (detector_scalarSimple ho).id_ne_zero
  hcu f _ := (detector_scalarSimple ho).scalar f

end SymPlGH.Decision.Spaces.Pair
