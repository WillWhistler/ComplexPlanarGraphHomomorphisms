module

public import SymPlGH.Decision.Compile.Bal.OddBranchE
public import SymPlGH.Decision.Compile.Bal.DetectorBranchEsum

/-!
# The shape of a certificate of the sorted odd branch from a sum of corners of `Tc`

Section 44, Theorems 44.4 and 45.2, Section 43 (the unit may
split, with a chosen `o` in each component, and the pair theorem is used over the resulting sum of corners),
Theorem 43.9.

The alphabet of the sorted odd branch is that of the sum of the corners of a separated family of simple units `o_κ`
of `Tc`, one in each component of the natural category (Section 44): the orthogonal sums over the corners of the
letters and restricted remainders of the pair setups of the corners (`detectorPairSetup`), read in the symmetric ranges
of the sum of the units (`sumLetter`, `sumRem`), realized by the restriction of a realization `G` of `Tc` over the
reference of the whole category to these symmetric ranges. The sizes are those of the restricted words
`o_κ P_w o_κ`, at most `p^|w| k`, and of the restricted detector ranges, at most `p³` (`letter_card_leE`), at every
corner, with at most `k` corners.

* `detector_shapeBEsum`: a bounded shape from `PairShapeDataBEsum` and the data the branch lists at the alphabet of the
  sum.
* `oddShape_existsE_sum`: the shape component of a certificate of the graded specification at the integers of a code.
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

/-- **A bounded shape from detector ranges at a sum of corners of `Tc`, realized over the full reference**
(Theorem 45.2; Sections 43 and 44): `detector_shapeBE` for a separated family of
simple units `o_κ` of `Tc`. The restricted words of `w` at every corner are bounded by `p^|w| k`, the restricted
detector ranges by `p³`, and there are at most `k` corners. The data of the branch are listed at the alphabet of the
sum of the corners (`sumRem`, `sumLetter` at the pair setups `detectorPairSetup` of the corners), realized by the
restriction of `G` to the symmetric ranges of the sum of the units. -/
theorem detector_shapeBEsum (pnorm : PairInts → ℕ) (bnd : SkelInts → ℕ) (hB : PairShapeDataBEsum.{u, v} pnorm bnd)
    (prm : PairInts)
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C)
    (rows : ∀ X : C, d.toComplexDagger.RowState X) (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
    {Ξ : Type} (Xs : Ξ → DetectorPassage d) (gens : Set (NaturalCat Xs))
    (sums : ∀ (n : ℕ) (A : Fin n → C), ∃ (X : C) (O : OrthDecomp d X n A), ∀ j x, (Xs x).Natural (O.ι j))
    (R : DetectorRanges Xs gens) (Q : CentralDuals R.tcRangeCentralLetters)
    {ι : Type} [Fintype ι] (o : ι → (𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens)))
    [∀ κ, Fact (UnitProj (tcDagger Xs gens) (o κ))] (hs : ∀ κ, SimpleUnit (tcDagger Xs gens) (o κ))
    (hsep : CornerSep o)
    {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] (F : RefFrobenius K) (G : BimFunctor (tcDagger Xs gens) F)
    {Γ : Type} [Fintype Γ] [LinearOrder Γ] (lt : Γ → Ξ) (Pc : Γ → TargetRanges (tcDagger Xs gens))
    (hPD : PairData (DaggerKaroubi.monoidalDagger (tcDagger Xs gens)) Pc (fun p => R.letter (lt p)))
    (selfDual : ∀ p, ExactPairing (Pc p) (Pc p))
    (hn : Fintype.card Γ ≤ prm.1) (hk : F.k ≤ prm.2.2.1) (hkp : prm.2.2.1 ≤ prm.2.1)
    (hι : Fintype.card ι ≤ prm.2.2.1)
    (hw : ∀ κ (w : List Γ), Fintype.card (G.ranges.obj (cmpRange (o κ) (listObj Pc w))).bim.ι ≤
      prm.2.1 ^ w.length * prm.2.2.1)
    (hz : ∀ κ (x : Ξ), Fintype.card (G.ranges.obj (cmpRange (o κ) (R.letter x))).bim.ι ≤ prm.2.1 ^ 3)
    (valid : Shape → Bool) (tests : Shape → List TestSpec) (Env : List ℝ → Prop)
    (hbranch : (∀ κ p, ∃ (i : Finset Γ × Bool) (w : incl (Corner.dagger (d := tcDagger Xs gens) (o := o κ))
        (cmp (o κ) (Pc p)) ⟶ (detectorPairSetup R rows fin Q (hs κ)).remObjO lt (detector_hasOrthSums sums) Pc i),
        IsUnitary (DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Xs gens) (o := o κ))) w) →
      SkelSupply (G.ranges.restrictFull (SymRange (tcDagger Xs gens) (oSum o))).ranges
        (sumRem hsep (tc_hasOrthSums sums) (fun κ => detectorPairSetup R rows fin Q (hs κ)) lt Pc)
        (sumLetter hsep (tc_hasOrthSums sums) (fun κ => detectorPairSetup R rows fin Q (hs κ)) lt)
        id_zeroRangeOf prm bnd valid tests Env) :
    ∃ s₀ : Shape, tyNorm Prog.shapeT s₀ ≤ pnorm prm ∧ valid s₀.fillUniv = true ∧
      ∀ L, Env L → (s₀.fillUniv.compileV (tests s₀.fillUniv)).Holds (envOf L) := by
  have hZ : ∀ κ x, lact (unitK (tcDagger Xs gens) (o κ)) (R.letter x) =
      ract (unitK (tcDagger Xs gens) (o κ)) (R.letter x) :=
    fun κ x => lact_eq_ract (unitK (tcDagger Xs gens) (o κ)) (fun Y => R.tcRangeCentralLetters.hb x Y)
      (R.tcRangeCentralLetters.natural x (unitK (tcDagger Xs gens) (o κ))) (R.tcRangeCentralLetters.unit x)
  obtain ⟨hP, hall⟩ := hB (C := NaturalComponent Xs gens) (Zl := R.letter) (tcDagger Xs gens) o hsep
    (tcRowState rows) (tc_finiteDimensional fin) (tc_hasOrthSums sums)
    (G.ranges.restrictFull (SymRange (tcDagger Xs gens) (oSum o))) hZ
    (fun κ => detectorPairSetup R rows fin Q (hs κ)) lt Pc hPD selfDual _ _ _ hn hk hkp hι hw hz
  exact shape_of_supply _ pnorm bnd prm inferInstance hall valid tests Env (hbranch hP)

/-- **The shape of the sorted odd certificate from the detector data at a sum of corners of `Tc`, realized over the
full reference** (Section 44 and Theorem 45.2): `oddShape_existsE` for a separated family
of at most `k` simple units `o_κ` of `Tc`, in which every chain word `w` restricted to each `o_κ` as a whole has at
most `p^|w| k` coordinates, with the data the branch lists on every skeleton of the alphabet of the sum of the corners,
realized by the restriction of `G` to the symmetric ranges of the sum of the units. -/
theorem oddShape_existsE_sum (pnorm : PairInts → ℕ) (bnd : SkelInts → ℕ)
    (hB : PairShapeDataBEsum.{u, v} pnorm bnd) (x : OddInts)
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C)
    (rows : ∀ X : C, d.toComplexDagger.RowState X) (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
    (Od : OddDetectorData d)
    (sums : ∀ (n : ℕ) (A : Fin n → C), ∃ (X : C) (O : OrthDecomp d X n A), ∀ j x, (Od.Xs x).Natural (O.ι j))
    (Q : CentralDuals Od.R.tcRangeCentralLetters)
    {ι : Type} [Fintype ι] (o : ι → (𝟙_ (NaturalComponent Od.Xs Od.gens) ⟶ 𝟙_ (NaturalComponent Od.Xs Od.gens)))
    [∀ κ, Fact (UnitProj (tcDagger Od.Xs Od.gens) (o κ))] (hs : ∀ κ, SimpleUnit (tcDagger Od.Xs Od.gens) (o κ))
    (hsep : CornerSep o)
    {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] (F : RefFrobenius K)
    (G : BimFunctor (tcDagger Od.Xs Od.gens) F)
    (hn : Fintype.card Od.Γ ≤ 2 * oddTableQ x.1 x.2.1)
    (hk : F.k ≤ oddTableK (oddTableQ x.1 x.2.1))
    (hι : Fintype.card ι ≤ oddTableK (oddTableQ x.1 x.2.1))
    (hw : ∀ κ (w : List Od.Γ), Fintype.card (G.ranges.obj (cmpRange (o κ) (listObj (fun p => incl
      (tcDagger Od.Xs Od.gens) (Od.chainTc p).obj) w))).bim.ι ≤
        oddDimP (oddTableQ x.1 x.2.1) ^ w.length * oddTableK (oddTableQ x.1 x.2.1))
    (rv : Shape → Bool) (tests : Shape → List TestSpec) (t : ℕ) (L : List ℝ)
    (hbranch : (∀ κ p, ∃ (i : Finset Od.Γ × Bool) (w : incl (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := o κ))
          (cmp (o κ) (incl (tcDagger Od.Xs Od.gens) (Od.chainTc p).obj)) ⟶
            (detectorPairSetup Od.R rows fin Q (hs κ)).remObjO id (detector_hasOrthSums sums)
              (fun p => incl (tcDagger Od.Xs Od.gens) (Od.chainTc p).obj) i),
        IsUnitary (DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := o κ))) w) →
      SkelSupply (G.ranges.restrictFull (SymRange (tcDagger Od.Xs Od.gens) (oSum o))).ranges
        (sumRem hsep (tc_hasOrthSums sums) (fun κ => detectorPairSetup Od.R rows fin Q (hs κ)) id
          (fun p => incl (tcDagger Od.Xs Od.gens) (Od.chainTc p).obj))
        (sumLetter hsep (tc_hasOrthSums sums) (fun κ => detectorPairSetup Od.R rows fin Q (hs κ)) id)
        id_zeroRangeOf (oddParams x) bnd rv tests (ZetaEnv t L)) :
    ∃ s : Shape, tyNorm Prog.shapeT s ≤ pnorm (oddParams x) ∧ rv s.fillUniv = true ∧
      ∀ Lz : List ℝ, Lz.length = zetaVars t → NumC.val (envOf (Lz ++ L)) (zetaN t) = zetaTwo t →
        (s.fillUniv.compileV (tests s.fillUniv)).Holds (envOf (Lz ++ L)) := by
  obtain ⟨s₀, hnorm, hv, hh⟩ := detector_shapeBEsum pnorm bnd hB (oddParams x) d rows fin Od.Xs Od.gens sums Od.R
    Q o hs hsep F G id (fun p => incl (tcDagger Od.Xs Od.gens) (Od.chainTc p).obj) Od.pair
    (fun p => (frobeniusConjugate (Od.chainTc p)).exactPairing) hn hk (le_max_left _ _) hι hw
    (fun κ => Od.letter_card_leE G (hw κ) (le_max_left _ _)) rv tests (ZetaEnv t L) hbranch
  exact ⟨s₀, hnorm, hv, fun Lz hl' hz => hh _ ⟨Lz, hl', hz, rfl⟩⟩

end SymPlGH.Decision.Compile.Bal
