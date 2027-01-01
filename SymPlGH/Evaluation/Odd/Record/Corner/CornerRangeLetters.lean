module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreSideRanges
public import SymPlGH.Evaluation.Odd.Chains.ProbeCornerMap

/-!
# The central corners of range letters, and the identification of the corners on them (Section 15)

Section 15 (a supported actual map is the restriction of an actual map to the ranges of actual
orthogonal projections at its two ends; `eP = Pe = e calA`).

Over an actual class `act₀` of words in base letters, for an actual endomorphism `e` of the unit:

* `rangeLetter_ofSplit`: the corner `e Z` of a range `Z`, split by a central split whose range projection is the left
  action of `e`, is a range letter: the range of the range-actual projection `e` (`RangeActual.unitLeft`,
  `rangeLetter_ofRangeActual`); its inclusion and the adjoint are range-actual (`RangeActual.split_j`,
  `RangeActual.split_adj_j`);
* `RangeActual.probeFineIncl`: the inclusion of the corner `e calA` into the descended probe (`probeFineIncl`) is
  range-actual on these ranges when the seed gauge and the corner isometry `k` are, a composite of the inclusions of
  the corners, their adjoints, the gauge and the adjoint of `k`;
* `RangeActual.probeCorner`: so is the corner map `κ = (probeFineIncl)^* j_{calA} : P → calA` (`Chains.probeCorner`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {L₀ : Type} {read₀ : L₀ → C}
  {act₀ : ActualClass (ReadWords.dagger read₀ d)} {e : 𝟙_ C ⟶ 𝟙_ C}
  (he : (InducedCategory.homMk e : @Quiver.Hom (ReadWords.Words read₀) _ Word.empty Word.empty) ∈ act₀.actual)

section Split

variable {Z : FrobeniusAlgebra d} (rZ : ReadWords.RangeLetterData act₀ Z.obj) (S : CentralSplit Z)
  (rS : d.adjoint S.j ≫ S.j = Chains.unitLeft e Z.obj)

/-- **The corner of a range cut by an actual position is a range letter** (Section 15): the range of the range-actual
projection `e`, through the inclusion of a central split. -/
abbrev rangeLetter_ofSplit : ReadWords.RangeLetterData act₀ S.E :=
  rangeLetter_ofRangeActual rZ S.j S.iso ((RangeActual.unitLeft he rZ).congr rS.symm)

/-- **The inclusion of the corner is range-actual.** -/
theorem RangeActual.split_j : RangeActual act₀ (rangeLetter_ofSplit he rZ S rS) rZ S.j :=
  RangeActual.rangeι rZ S.j S.iso _

/-- **The adjoint of the inclusion of the corner is range-actual.** -/
theorem RangeActual.split_adj_j : RangeActual act₀ rZ (rangeLetter_ofSplit he rZ S rS) (d.adjoint S.j) :=
  (RangeActual.split_j he rZ S rS).adjoint

end Split

section ProbeFine

open EndAlgebra EndAlgebra.FrobeniusProbe

variable {A : EndAlgebra d} {hl : A.Laws} {hs : A.Snake} {X : A.FrobeniusProbe hl hs} (hev : A.EvNorm)
  (G : X.SeedData) {Z : FrobeniusAlgebra d} {k : X.DF.obj ⟶ Z.obj} (SD : CentralSplit X.DF)
  (SP : CentralSplit (X.toFrobeniusP' hev)) (SZ : CentralSplit Z)
  (rD : ReadWords.RangeLetterData act₀ X.DF.obj) (rP : ReadWords.RangeLetterData act₀ (X.toFrobeniusP' hev).obj)
  (rZ : ReadWords.RangeLetterData act₀ Z.obj)
  (rSD : d.adjoint SD.j ≫ SD.j = Chains.unitLeft e X.DF.obj)
  (rSP : d.adjoint SP.j ≫ SP.j = Chains.unitLeft e (X.toFrobeniusP' hev).obj)
  (rSZ : d.adjoint SZ.j ≫ SZ.j = Chains.unitLeft e Z.obj)

include rSD in
/-- **The identification of the corners is range-actual** (Section 15): `e P → e calA`, on the corner ranges, the
inverse of the gauge read on the corners followed by `k` read on the corners. -/
theorem RangeActual.probeFineIso (hg : RangeActual act₀ rD rP G.gauge) (hk : RangeActual act₀ rD rZ k) :
    RangeActual act₀ (rangeLetter_ofSplit he rP SP rSP) (rangeLetter_ofSplit he rZ SZ rSZ)
      (Chains.probeFineIso hev G SD SP SZ (k := k)) :=
  ((RangeActual.split_j he rD SD rSD).comp (hg.comp (RangeActual.split_adj_j he rP SP rSP))).adjoint.comp
    ((RangeActual.split_j he rD SD rSD).comp (hk.comp (RangeActual.split_adj_j he rZ SZ rSZ)))

include rSD rSP in
/-- **The inclusion of the corner `e calA` into the descended probe is range-actual** (Section 15): for a
range-actual seed gauge `D → P` and corner isometry `k: D → calA`, on the corner ranges of `e calA` and `P`. -/
theorem RangeActual.probeFineIncl (hg : RangeActual act₀ rD rP G.gauge) (hk : RangeActual act₀ rD rZ k) :
    RangeActual act₀ (rangeLetter_ofSplit he rZ SZ rSZ) rP (probeFineIncl hev G SD SP SZ (k := k)) :=
  (RangeActual.probeFineIso he hev G SD SP SZ rD rP rZ rSD rSP rSZ hg hk).adjoint.comp
    (RangeActual.split_j he rP SP rSP)

end ProbeFine

end SymPlGH.Evaluation.Odd.Record
