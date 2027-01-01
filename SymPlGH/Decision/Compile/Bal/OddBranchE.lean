module

public import SymPlGH.Decision.Compile.Bal.OddBranchB
public import SymPlGH.Decision.Compile.Bal.DetectorBranchE

/-!
# The shape of a certificate of the sorted odd branch from a realization over the full reference

Section 44, Theorems 43.9 and 45.2; Sections 43 and 44.

The alphabet of the sorted odd branch is that of the pair setup of the corner of a simple unit `o` of `Tc`
(`detectorPairSetup`), read in the symmetric ranges of `o`, where it is flattened (`flatR`), with a realization `G` of
`Tc` over the reference of the whole category: its restriction `G.ranges.restrictFull (SymRange _ o)` realizes the
symmetric ranges. The sizes are those of the restricted words `o P_w o` as ranges, `cmpRange o (P_w)`, at most
`p^|w| k`, and of the restricted detector ranges, at most `p³` (`letter_card_leE`, from the restricted word
`o P P o`).

* `detector_shapeBE`: `detector_shapeBo` from `PairShapeDataBE` at a realization of `Tc`.
* `oddShape_existsE`: `oddShape_exists` at a realization of `Tc` over the full reference; the pair data stay uncut in
  `Tc`, the chains are self-dual (`frobeniusConjugate`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Pair SymPlGH.Tensor.Symmetry
open SymPlGH.Decision.Spaces.Fibres SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Symmetric
open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Evaluation.Odd.Chains
open SymPlGH.Decision.Compile SymPlGH.Decision.Bounded SymPlGH.Algorithm.Language SymPlGH.Decision.Branch
open SymPlGH.Evaluation.Odd.Structure

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v

namespace OddDetectorData

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} (D : OddDetectorData d)
variable {o : 𝟙_ (NaturalComponent D.Xs D.gens) ⟶ 𝟙_ (NaturalComponent D.Xs D.gens)}
  [Fact (UnitProj (tcDagger D.Xs D.gens) o)]

/-- **The restricted detector ranges are realized within the restricted words `o P P o`**
(Theorem 43.9 and Section 44), for
a realization of `Tc`: `ι` includes the detector range isometrically in `P P`, and the compression of an isometry is
an isometry. -/
theorem letter_card_leE {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
    (G : BimFunctor (tcDagger D.Xs D.gens) F) {p k : ℕ}
    (hw : ∀ w : List D.Γ, Fintype.card (G.ranges.obj (cmpRange o (listObj (fun q => incl (tcDagger D.Xs D.gens)
      (D.chainTc q).obj) w))).bim.ι ≤ p ^ w.length * k)
    (hkp : k ≤ p) : ∀ x, Fintype.card (G.ranges.obj (cmpRange o (D.R.letter x))).bim.ι ≤ p ^ 3 := fun x => by
  have hj : IsIsometry (DaggerKaroubi.monoidalDagger (tcDagger D.Xs D.gens))
      (D.ι x ≫ _ ◁ (ρ_ (incl (tcDagger D.Xs D.gens) (D.chainTc x).obj)).inv) :=
    IsIsometry.comp (D.iso x) (IsIsometry.whiskerLeft _
      (IsIsometry.of_unitary (LetterPassages.isUnitary_rightUnitor_inv _)))
  refine (card_le_of_isometry G.ranges
    (cmpMap o (D.ι x ≫ _ ◁ (ρ_ (incl (tcDagger D.Xs D.gens) (D.chainTc x).obj)).inv)).hom
    (congrArg (fun f => f.hom) (cmpMap_isometry (o := o) hj))).trans ((hw [x, x]).trans ?_)
  calc p ^ [x, x].length * k ≤ p ^ 2 * p := Nat.mul_le_mul_left _ hkp
    _ = p ^ 3 := by ring

end OddDetectorData

end SymPlGH.Decision.Compile.Bal
