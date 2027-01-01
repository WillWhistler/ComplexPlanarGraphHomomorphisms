module

public import SymPlGH.Paper.PlainLengths.Params
public import SymPlGH.Decision.Compile.Bal.Graded.OddComplete
public import SymPlGH.Evaluation.Odd.Record.NativeColumnInputs

/-!
# The supply of the sorted odd branch, at any admissible lengths

The bounded specification of the sorted odd branch and its completeness from the supply, with the integers of the
skeletons `oddParamsP Λ` at a parameter `Λ : OddLengths` of the lengths of the loop calculus:

* `oddShape_existsE_sumP`: the shape of the sorted odd certificate from the detector data at a sum of corners of `Tc`
  within the integers `oddParamsP Λ x`;
* `OddListDataP`, `LiftListedDataP`, `oddSupplyAt_of_liftP`: the data the branch lists at a realization of `Tc`, at the
  lift detectors, and the supply from them;
* `OddSupplyAtP`, `oddCSizeP`: the supply of the branch at a code and the size bound of the branch;
* `oddGSpec_completeB_of_supplyP`, `sortedOdd_soundComplete_of_supplyP`: **the specification of the sorted odd branch
  with the size bound `oddCSizeP Λ ints dM gB` is sound, and complete given the supply**;
* `nativeOddSupplyAtP`: the supply at the lift detectors of the native lifts.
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

variable (Λ : Loops.Cut.PlainLengths)

/-- **The shape of the sorted odd certificate from the detector data at a sum of corners of `Tc`, realized over the
full reference**: `oddShape_existsE` for a separated family
of at most `k` simple units `o_κ` of `Tc`, in which every chain word `w` restricted to each `o_κ` as a whole has at
most `p^|w| k` coordinates, with the data the branch lists on every skeleton of the alphabet of the sum of the corners,
realized by the restriction of `G` to the symmetric ranges of the sum of the units. -/
theorem oddShape_existsE_sumP (pnorm : ℕ → PairInts → ℕ) (bnd : ℕ → SkelInts → ℕ)
    (hB : PairShapeDataBEsumT.{u, v} pnorm bnd) (x : OddInts) (dM : ℕ)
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
    (rv : Shape → Bool) (tests : Shape → List TestSpec) (gp : Shape → Graded.GPart) (t : ℕ) (L : List ℝ)
    (hbranch : (∀ κ p, ∃ (i : Finset Od.Γ × Bool) (w : incl (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := o κ))
          (cmp (o κ) (incl (tcDagger Od.Xs Od.gens) (Od.chainTc p).obj)) ⟶
            (detectorPairSetup Od.R rows fin Q (hs κ)).remObjO id (detector_hasOrthSums sums)
              (fun p => incl (tcDagger Od.Xs Od.gens) (Od.chainTc p).obj) i),
        IsUnitary (DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := o κ))) w) →
      haveI : Fact (UnitProj (tcDagger Od.Xs Od.gens) (oSum o)) :=
        ⟨unitProj_oSum (fun _ => Fact.out) fun _ _ hne => hsep.orth hne⟩
      SkelSupplyT (G.ranges.restrictFull (SymRange (tcDagger Od.Xs Od.gens) (oSum o))).ranges
        (sumRem hsep (tc_hasOrthSums sums) (fun κ => detectorPairSetup Od.R rows fin Q (hs κ)) id
          (fun p => incl (tcDagger Od.Xs Od.gens) (Od.chainTc p).obj))
        (sumLetter hsep (tc_hasOrthSums sums) (fun κ => detectorPairSetup Od.R rows fin Q (hs κ)) id)
        id_zeroRangeOf (oddParamsP Λ x) dM (bnd dM) rv tests gp (ZetaEnv t L)
        (fun dG Gs => SumSharpCov (tcDagger Od.Xs Od.gens) o hsep (tc_finiteDimensional fin) (tc_hasOrthSums sums)
          (fun κ => detectorPairSetup Od.R rows fin Q (hs κ)) id
          (fun p => incl (tcDagger Od.Xs Od.gens) (Od.chainTc p).obj)
          (oddParamsP Λ x).1 (oddParamsP Λ x).2.1 (oddParamsP Λ x).2.2.1 dG Gs)) :
    ∃ s : Shape, tyNorm Prog.shapeT s ≤ pnorm dM (oddParamsP Λ x) ∧ rv s.fillUniv = true ∧
      ∀ Lz : List ℝ, Lz.length = zetaVars t → NumC.val (envOf (Lz ++ L)) (zetaN t) = zetaTwo t →
        (s.fillUniv.compileVT (tests s.fillUniv) (gp s.fillUniv)).Holds (envOf (Lz ++ L)) := by
  obtain ⟨s₀, hnorm, hv, hh⟩ := detector_shapeBEsumT pnorm bnd hB (oddParamsP Λ x) dM d rows fin Od.Xs Od.gens sums Od.R
    Q o hs hsep F G id (fun p => incl (tcDagger Od.Xs Od.gens) (Od.chainTc p).obj) Od.pair
    (fun p => (frobeniusConjugate (Od.chainTc p)).exactPairing) hn hk (le_max_left _ _) hι hw
    (fun κ => Od.letter_card_leE G (hw κ) (le_max_left _ _)) rv tests gp (ZetaEnv t L) hbranch
  exact ⟨s₀, hnorm, hv, fun Lz hl' hz => hh _ ⟨Lz, hl', hz, rfl⟩⟩

end SymPlGH.Decision.Compile.Bal

namespace SymPlGH.Decision.Compile.Bal.Graded

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Pair SymPlGH.Tensor.Symmetry
open SymPlGH.Decision.Spaces.Fibres
open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Evaluation.Odd.Chains
open SymPlGH.Decision.Compile SymPlGH.Decision.Bounded SymPlGH.Algorithm.Language SymPlGH.Decision.Branch
open SymPlGH.Decision.Compile.Bal SymPlGH.Assembly
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha
open SymPlGH.Evaluation.Odd.Fine

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v

variable (Λ : Loops.Cut.PlainLengths)

section List

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- **The data the sorted odd branch lists at a realization of `Tc`**: at a separated family `o` of simple units of
`Tc`, when every chain compressed by each `o_κ` lies unitarily in a restricted remainder of the pair setup of that
corner, the data of the branch on every skeleton of the alphabet of the sum of the corners (the orthogonal sums over
the corners of their letters and restricted remainders, in the symmetric ranges of the sum of the units, realized by
the restriction of `G` to them), with the checks `oddRV oddMoreW c w · g` and `gpOK · g` and the tests `oddTests c w ·
g`, at the environments where a chain pins `ζ`. -/
def OddListDataP (x : OddInts) (dM : ℕ) (c : SheetCode) (w : PrimCert) (L : List ℝ) {d : MonoidalDagger C}
    (rows : ∀ X : C, d.toComplexDagger.RowState X) (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
    (Od : OddDetectorData d)
    (sums : ∀ (n : ℕ) (A : Fin n → C), ∃ (X : C) (O : OrthDecomp d X n A), ∀ j x, (Od.Xs x).Natural (O.ι j))
    (Q : CentralDuals Od.R.tcRangeCentralLetters)
    {ι : Type} [Fintype ι] (o : ι → (𝟙_ (NaturalComponent Od.Xs Od.gens) ⟶ 𝟙_ (NaturalComponent Od.Xs Od.gens)))
    [∀ κ, Fact (UnitProj (tcDagger Od.Xs Od.gens) (o κ))] (hs : ∀ κ, SimpleUnit (tcDagger Od.Xs Od.gens) (o κ))
    (hsep : CornerSep o) {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
    (G : BimFunctor (tcDagger Od.Xs Od.gens) F) (g : GPart) : Prop :=
  (∀ κ p, ∃ (i : Finset Od.Γ × Bool) (w' : incl (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := o κ))
        (cmp (o κ) (incl (tcDagger Od.Xs Od.gens) (Od.chainTc p).obj)) ⟶
          (detectorPairSetup Od.R rows fin Q (hs κ)).remObjO id (detector_hasOrthSums sums)
            (fun p => incl (tcDagger Od.Xs Od.gens) (Od.chainTc p).obj) i),
      IsUnitary (DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := o κ))) w') →
    haveI : Fact (UnitProj (tcDagger Od.Xs Od.gens) (oSum o)) :=
      ⟨unitProj_oSum (fun _ => Fact.out) fun _ _ hne => hsep.orth hne⟩
    SkelSupplyT (G.ranges.restrictFull (SymRange (tcDagger Od.Xs Od.gens) (oSum o))).ranges
      (sumRem hsep (tc_hasOrthSums sums) (fun κ => detectorPairSetup Od.R rows fin Q (hs κ)) id
        (fun p => incl (tcDagger Od.Xs Od.gens) (Od.chainTc p).obj))
      (sumLetter hsep (tc_hasOrthSums sums) (fun κ => detectorPairSetup Od.R rows fin Q (hs κ)) id)
      id_zeroRangeOf (oddParamsP Λ x) dM (pairBndST dM)
      (fun s => oddRV oddMoreW c w s (fillReq s g) && gpOK s (fillReq s g) && s.plainGensListed)
      (fun s => oddTests c w s (fillReq s g)) (fun s => fillReq s g) (ZetaEnv (tOf c w) L)
      (fun dG Gs => SumSharpCov (tcDagger Od.Xs Od.gens) o hsep (tc_finiteDimensional fin) (tc_hasOrthSums sums)
        (fun κ => detectorPairSetup Od.R rows fin Q (hs κ)) id
        (fun p => incl (tcDagger Od.Xs Od.gens) (Od.chainTc p).obj)
        (oddParamsP Λ x).1 (oddParamsP Λ x).2.1 (oddParamsP Λ x).2.2.1 dG Gs)

end List

/-- **The supply of the sorted odd branch at a code**:
detector data with the conjugates of the detector ranges, a separated family `o` of simple units of `Tc` of at most
`k` corners, a realization `G` of `Tc` within the integers `x` (its reference of dimension at most `k`, every chain
word restricted to each `o_κ` as a whole of dimension at most `p^|w| k`), a grading part `g` of size at most `gB`, and
the data the branch lists on every skeleton of the alphabet of the sum of the corners — the orthogonal sums over the
corners of the letters and restricted remainders of the pair setups of the corners, in the symmetric ranges of the sum
of the units, realized by the restriction of `G` to them — with the checks of the branch and of the grading part at
`g` and the tests at `g`, when every chain restricted to each corner lies unitarily in a restricted remainder of that
corner. -/
def OddSupplyAtP (x : OddInts) (dM gB : ℕ) (c : SheetCode) (w : PrimCert) (L : List ℝ) : Prop :=
  ∃ (C : Type u) (_ : Category.{v} C) (_ : MonoidalCategory C) (_ : Preadditive C) (_ : Linear ℂ C)
    (_ : MonoidalPreadditive C) (_ : MonoidalLinear ℂ C) (d : MonoidalDagger C)
    (rows : ∀ X : C, d.toComplexDagger.RowState X) (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
    (Od : OddDetectorData d)
    (sums : ∀ (n : ℕ) (A : Fin n → C), ∃ (X : C) (O : OrthDecomp d X n A), ∀ j x, (Od.Xs x).Natural (O.ι j))
    (Q : CentralDuals Od.R.tcRangeCentralLetters)
    (ι : Type) (_ : Fintype ι) (o : ι → (𝟙_ (NaturalComponent Od.Xs Od.gens) ⟶ 𝟙_ (NaturalComponent Od.Xs Od.gens)))
    (_ : ∀ κ, Fact (UnitProj (tcDagger Od.Xs Od.gens) (o κ))) (hs : ∀ κ, SimpleUnit (tcDagger Od.Xs Od.gens) (o κ))
    (hsep : CornerSep o)
    (K : Type) (_ : Ring K) (_ : Algebra ℂ K) (_ : StarRing K) (F : RefFrobenius K)
    (G : BimFunctor (tcDagger Od.Xs Od.gens) F) (g : GPart),
    tyNorm gPartT g ≤ gB ∧ Fintype.card Od.Γ ≤ 2 * oddTableQ x.1 x.2.1 ∧
    F.k ≤ oddTableK (oddTableQ x.1 x.2.1) ∧ Fintype.card ι ≤ oddTableK (oddTableQ x.1 x.2.1) ∧
    (∀ κ (w : List Od.Γ), Fintype.card (G.ranges.obj (cmpRange (o κ) (listObj (fun p => incl
      (tcDagger Od.Xs Od.gens) (Od.chainTc p).obj) w))).bim.ι ≤
        oddDimP (oddTableQ x.1 x.2.1) ^ w.length * oddTableK (oddTableQ x.1 x.2.1)) ∧
    ((∀ κ p, ∃ (i : Finset Od.Γ × Bool) (w' : incl (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := o κ))
          (cmp (o κ) (incl (tcDagger Od.Xs Od.gens) (Od.chainTc p).obj)) ⟶
            (detectorPairSetup Od.R rows fin Q (hs κ)).remObjO id (detector_hasOrthSums sums)
              (fun p => incl (tcDagger Od.Xs Od.gens) (Od.chainTc p).obj) i),
        IsUnitary (DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Od.Xs Od.gens) (o := o κ))) w') →
      haveI : Fact (UnitProj (tcDagger Od.Xs Od.gens) (oSum o)) :=
        ⟨unitProj_oSum (fun _ => Fact.out) fun _ _ hne => hsep.orth hne⟩
      SkelSupplyT (G.ranges.restrictFull (SymRange (tcDagger Od.Xs Od.gens) (oSum o))).ranges
        (sumRem hsep (tc_hasOrthSums sums) (fun κ => detectorPairSetup Od.R rows fin Q (hs κ)) id
          (fun p => incl (tcDagger Od.Xs Od.gens) (Od.chainTc p).obj))
        (sumLetter hsep (tc_hasOrthSums sums) (fun κ => detectorPairSetup Od.R rows fin Q (hs κ)) id)
        id_zeroRangeOf (oddParamsP Λ x) dM (pairBndST dM)
        (fun s => oddRV oddMoreW c w s (fillReq s g) && gpOK s (fillReq s g) && s.plainGensListed)
        (fun s => oddTests c w s (fillReq s g)) (fun s => fillReq s g) (ZetaEnv (tOf c w) L)
        (fun dG Gs => SumSharpCov (tcDagger Od.Xs Od.gens) o hsep (tc_finiteDimensional fin) (tc_hasOrthSums sums)
          (fun κ => detectorPairSetup Od.R rows fin Q (hs κ)) id
          (fun p => incl (tcDagger Od.Xs Od.gens) (Od.chainTc p).obj)
          (oddParamsP Λ x).1 (oddParamsP Λ x).2.1 (oddParamsP Λ x).2.2.1 dG Gs))

section Lift

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d}

variable {Dc : ChainData d act} {Pk : Type} {S : Pk → Dc.ProbeSide} [Dc.FamilyLaws S] (B : FamBridge Dc S)
  (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C) {Ξ : Type} [Fintype Ξ] [LinearOrder Ξ] {side : Ξ → Pk}
  (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (Dc.probeWordPassage (S a) (B.real b).word).Transparent
    ((S b).probe.unit ≫ (B.real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage) (symm : LiftSymm B.real X) (hn : ∀ x, (X x).n = 2)
  (gram : Gram X hn)

local notation "Od" => liftDetectorData B ru X hru fix hut law symm hn gram

/-- **The listed data of the sorted odd branch at the lift detectors**: when the opened category has a nonzero unit, a
separated family of at most `oddTableK q` simple units of `Tc` (one corner in each component) such that, when the
realization of `Tc` given by `G₀` is within the bounds of the integers `x` at the chain words compressed by each unit
of the family, a grading part of norm at most `gB` carries the listed data of the branch at that realization, the
conjugates of the detector ranges being the lift projections as their own mates. -/
def LiftListedDataP (x : OddInts) (dM gB : ℕ) (c : SheetCode) (w : PrimCert) (L : List ℝ)
    {ι : Type} [Fintype ι] [DecidableEq ι] {A : StarSubalgebra ℂ (Matrix ι ι ℂ)} {F₀ : RefFrobenius A}
    (G₀ : BimFunctor d F₀) (rows : ∀ Y : C, d.toComplexDagger.RowState Y)
    (fin : ∀ Y Y' : C, FiniteDimensional ℂ (Y ⟶ Y')) (mate : SelfMate (d := d) X) : Prop :=
  𝟙 (𝟙_ C) ≠ 0 →
    ∃ (J : Type) (_ : Fintype J)
      (o : J → (𝟙_ (NaturalComponent (Od).Xs (Od).gens) ⟶ 𝟙_ (NaturalComponent (Od).Xs (Od).gens)))
      (_ : ∀ κ, Fact (UnitProj (tcDagger (Od).Xs (Od).gens) (o κ)))
      (hs : ∀ κ, SimpleUnit (tcDagger (Od).Xs (Od).gens) (o κ)) (hsep : CornerSep o),
      Fintype.card J ≤ oddTableK (oddTableQ x.1 x.2.1) ∧
      ((∀ κ (w' : List (Od).Γ), Fintype.card ((tcRealization (Od) (aAmbientRealization G₀ (lobj X))).ranges.obj
          (cmpRange (o κ) (listObj (fun p => incl (tcDagger (Od).Xs (Od).gens) ((Od).chainTc p).obj) w'))).bim.ι ≤
            oddDimP (oddTableQ x.1 x.2.1) ^ w'.length * oddTableK (oddTableQ x.1 x.2.1)) →
        ∃ g : GPart, tyNorm gPartT g ≤ gB ∧
          OddListDataP Λ x dM c w L (aAmbient_rows (lobj X) rows) (aAmbient_finiteDimensional (lobj X) fin) (Od)
            (liftAmbient_sums B.real ru X hru fix hut law) (liftCentralDuals B.real ru X hru fix hut law symm mate)
            o hs hsep (tcRealization (Od) (aAmbientRealization G₀ (lobj X))) g)

/-- **The supply of the sorted odd branch from the lift detectors and a realization of the opened category**: at the
detector data of the total-zero lifts, with the conjugates of their detector ranges (each lift projection its own
mate) and the orthogonal sums of the ambient, given row states, finite Hom spaces and a nonzero unit in the opened
category, a realization `G₀` of the opened category over a star algebra of matrices whose reference has dimension at
most `oddTableK q` and whose realized probes of the lifts have dimension at most `oddDimP q`, at most `2q` lifts, and
the listed data at the realization of `Tc` given by `G₀` (the realization of the ambient restricted to the natural
category and to `Tc`, over the same reference) at a separated family of simple units of `Tc`, whose chain words
restricted to each unit of the family are within these bounds (`LiftListedDataP Λ`). -/
theorem oddSupplyAt_of_liftP (x : OddInts) (dM gB : ℕ) (c : SheetCode) (w : PrimCert) (L : List ℝ)
    {ι : Type} [Fintype ι] [DecidableEq ι] {A : StarSubalgebra ℂ (Matrix ι ι ℂ)} {F₀ : RefFrobenius A}
    (G₀ : BimFunctor d F₀)
    (rows : ∀ Y : C, d.toComplexDagger.RowState Y) (fin : ∀ Y Y' : C, FiniteDimensional ℂ (Y ⟶ Y'))
    (hne : 𝟙 (𝟙_ C) ≠ 0) (mate : SelfMate (d := d) X)
    (hΞ : Fintype.card Ξ ≤ 2 * oddTableQ x.1 x.2.1)
    (hk : F₀.k ≤ oddTableK (oddTableQ x.1 x.2.1))
    (hp : ∀ y, Fintype.card (G₀.obj (S (side y)).probe.obj).bim.ι ≤ oddDimP (oddTableQ x.1 x.2.1))
    (hlist : LiftListedDataP Λ B ru X hru fix hut law symm hn gram x dM gB c w L G₀ rows fin mate) :
    OddSupplyAtP.{1, v} Λ x dM gB c w L := by
  obtain ⟨J, hJ, o, ho, hs, hsep, hcard, hlist'⟩ := hlist hne
  have hw : ∀ κ (w' : List (Od).Γ), Fintype.card ((tcRealization (Od) (aAmbientRealization G₀ (lobj X))).ranges.obj
      (cmpRange (o κ) (listObj (fun p => incl (tcDagger (Od).Xs (Od).gens) ((Od).chainTc p).obj) w'))).bim.ι ≤
        oddDimP (oddTableQ x.1 x.2.1) ^ w'.length * oddTableK (oddTableQ x.1 x.2.1) :=
    fun κ w' => (card_tcRealization_le (Od) (o κ) (aAmbientRealization G₀ (lobj X))
      (p := oddDimP (oddTableQ x.1 x.2.1)) (fun y => (card_aAmbientRealization_embedding G₀ (lobj X)
        (FreeMonoidalCategory.of (Sum.inr (Sum.inl (side y))))).trans_le (hp y)) w').trans
      (Nat.mul_le_mul_left _ hk)
  obtain ⟨g, hg, hbr⟩ := hlist' hw
  exact ⟨AAmbient (lobj X), inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    aAmbientDagger d (lobj X), aAmbient_rows (lobj X) rows, aAmbient_finiteDimensional (lobj X) fin, Od,
    liftAmbient_sums B.real ru X hru fix hut law, liftCentralDuals B.real ru X hru fix hut law symm mate, J, hJ, o,
    ho, hs, hsep, A, inferInstance, inferInstance, inferInstance, F₀,
    tcRealization (Od) (aAmbientRealization G₀ (lobj X)), g, hg, hΞ, hk, hcard, hw, hbr⟩

end Lift

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Pair SymPlGH.Tensor.Symmetry
open SymPlGH.Decision.Spaces.Fibres
open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Evaluation.Odd.Chains
open SymPlGH.Decision.Compile SymPlGH.Decision.Bounded SymPlGH.Algorithm.Language SymPlGH.Decision.Branch
open SymPlGH.Decision.Compile.Bal SymPlGH.Assembly

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

/-- **The size bound of the sorted odd branch**: the shape at the integers of the code and the query word bound, the
grading part and the certificate of Lemma 45.1. -/
def oddCSizeP (ints : SheetCode → OddInts) (dM gB : SheetCode → ℕ) (c : SheetCode) : ℕ :=
  pairNormST (dM c) (oddParamsP Λ (ints c)) + gB c + primSize c

section Comp

variable {Λ} (hΛ : Λ.Valid) (hMem : Λ.MemValid)
include hΛ hMem

theorem oddCSizeP_computable {ints : SheetCode → OddInts} (hints : Computable ints) {dM : SheetCode → ℕ}
    (hdM : Computable dM) {gB : SheetCode → ℕ} (hgB : Computable gB) : Computable (oddCSizeP Λ ints dM gB) := by
  have h0 : Computable fun c => (dM c, oddParamsP Λ (ints c)) := hdM.pair ((oddParamsP_computable hΛ hMem).comp hints)
  have h1 := pairNormST_computable.comp h0
  exact (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp h1 hgB) primSize_computable).of_eq fun c => rfl

/-- **Bounded completeness of the sorted odd branch from the supply at a candidate**: if at every code of the branch
denoting a sheet of finite raw type the supply of the branch holds, within the integers `ints c`, the query word bound `dM c` and the bound `gB c`,
at some candidate passing the full check, the branch is complete for `oddGSpec oddMoreW` with the size bound
`oddCSizeP Λ ints dM gB`. -/
theorem oddGSpec_completeB_of_supplyP {ints : SheetCode → OddInts} (hints : Computable ints) {dM : SheetCode → ℕ}
    (hdM : Computable dM) {gB : SheetCode → ℕ} (hgB : Computable gB) (spec : Compile.Bal.Branch → BoundedSpec)
    (he : spec Compile.Bal.Branch.sortedOdd =
      oddGSpec oddMoreW oddMoreW_computable (oddCSizeP Λ ints dM gB) ((oddCSizeP_computable hΛ hMem) hints hdM hgB))
    (h : ∀ (c : SheetCode) (S : EdgeProblem) (L : List ℝ),
      branchOf c = Compile.Bal.Branch.sortedOdd → Denotes c S → S.IsSheet → S.FRT → Described c S L →
        ∃ w ∈ primCands c, primaryCertFull c w = true ∧ OddSupplyAtP.{u, v} Λ (ints c) (dM c) (gB c) c w L) :
    BranchCompleteB spec Compile.Bal.Branch.sortedOdd := by
  refine gSpec_completeB_of spec he primSize (fun c => pairNormST (dM c) (oddParamsP Λ (ints c)) + gB c)
    (fun _ => le_rfl) ?_
  intro c S L hb hd hS hf hL
  obtain ⟨w, hwc, hw1, C, _, _, _, _, _, _, d, rows, fin, Od, sums, Q, ι, _, o, _, hs, hsep, K, _, _, _, F, G, g, hg,
    hn, hk, hι, hw, hbr⟩ := h c S L hb hd hS hf hL
  obtain ⟨s, hnorm, hv, hsent⟩ := (oddShape_existsE_sumP Λ) pairNormST pairBndST pair_shapeDataBEsumT (ints c) (dM c)
    d rows fin Od sums Q o hs hsep F G hn hk hι hw _ _ _ (tOf c w) L hbr
  simp only [Bool.and_eq_true] at hv
  refine ⟨w, le_primSize hwc, hw1, cycOf_complete c w, s, g, ?_, hv.1.1, hv.1.2, hv.2, hsent⟩
  have hs' : tyNorm Prog.shapeT s ≤ pairNormST (dM c) (oddParamsP Λ (ints c)) := hnorm
  omega

/-- **The sorted odd branch is sound and complete for one specification**: with the supply at a
candidate at every code, the specification `oddGSpec oddMoreW` with the size bound `oddCSizeP Λ ints dM gB` is sound given
 (`oddGSpec_soundBP`) and complete with its bound (`oddGSpec_completeB_of_supplyP`): the two inputs of the
sorted odd branch at the frontier (`statements_of_frontier`). -/
theorem sortedOdd_soundComplete_of_supplyP {ints : SheetCode → OddInts} (hints : Computable ints)
    {dM : SheetCode → ℕ} (hdM : Computable dM) {gB : SheetCode → ℕ} (hgB : Computable gB)
    (h : ∀ (c : SheetCode) (S : EdgeProblem) (L : List ℝ),
      branchOf c = Compile.Bal.Branch.sortedOdd → Denotes c S → S.IsSheet → S.FRT → Described c S L →
        ∃ w ∈ primCands c, primaryCertFull c w = true ∧ OddSupplyAtP.{u, v} Λ (ints c) (dM c) (gB c) c w L) :
    BranchSoundBP (fun _ => oddGSpec oddMoreW oddMoreW_computable (oddCSizeP Λ ints dM gB)
        ((oddCSizeP_computable hΛ hMem) hints hdM hgB)) Compile.Bal.Branch.sortedOdd ∧
      BranchCompleteB
        (fun _ => oddGSpec oddMoreW oddMoreW_computable (oddCSizeP Λ ints dM gB)
          ((oddCSizeP_computable hΛ hMem) hints hdM hgB)) Compile.Bal.Branch.sortedOdd :=
  ⟨oddGSpec_soundBP _ _ _ rfl, (oddGSpec_completeB_of_supplyP hΛ hMem) hints hdM hgB _ rfl h⟩

end Comp

end SymPlGH.Decision.Compile.Bal.Graded

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair
  SymPlGH.Decision.Loops.Cut
open SymPlGH.Decision.Compile.Bal (OddDetectorData card_aAmbientRealization_embedding)
open SymPlGH.Decision.Compile.Bal.Graded (LiftListedDataP OddSupplyAtP oddSupplyAt_of_liftP)
open SymPlGH.Decision.Compile.Bal.OddCol (OddColumnInputs OddLeafRow leafWordD leafLit litQ encVec cupLit
  testedPull sortIota)
open SymPlGH.Decision.Compile.Bal.OddPal (sortK)
open SymPlGH.Evaluation.Odd.Typed (pinLetters pinLetters_realize pinLetters_mem FramedAt ThetaData ComplexMirror)
open SymPlGH.TwoSorted (Presentation ResiduePalette FramedProductData FramedCyclicPresentation)
open SymPlGH.Decision.ReplicaDatum (MixedReplicaOver)
open scoped TensorProduct Matrix

universe u v

variable (Λ : PlainLengths)

section Native

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S] (B : FamBridge D S)
  (U : ∀ p, D.UnitRealization (S p)) (hU : ∀ p, (U p).AtPosition)
  {Ξ : Type} [Fintype Ξ] [LinearOrder Ξ] {side : Ξ → Pk} (X : ∀ x, TotalZeroLift (S (side x)))
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (B.real b).word).Transparent ((S b).probe.unit ≫ (B.real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage) (symm : LiftSymm B.real X) (hn : ∀ x, (X x).n = 2)
  (gram : Gram X hn)

set_option hygiene false in
local notation "XN" => nativeLifts (S := S) (side := side) X

set_option hygiene false in
local notation "RuN" => fun k => (ChainData.nativeUnits U hU k).retract

set_option hygiene false in
local notation "HruN" => fun k => (ChainData.nativeUnits U hU k).unit_retract

set_option hygiene false in
local notation "FixN" => native_fix X fix

set_option hygiene false in
local notation "HutN" => native_hut B.real hut

set_option hygiene false in
local notation "LawN" => fun x => TotalZeroLift.native_anchorLaw _ _ _ (law x)

set_option hygiene false in
local notation "SymmN" => native_liftSymm B.real X symm

set_option hygiene false in
local notation "GramN" => native_gram X hn gram

set_option hygiene false in
local notation "OdN" => liftDetectorData B.native (RuN) (XN) (HruN) (FixN) (HutN) (LawN) (SymmN) hn (GramN)

/-- **The supply of the sorted odd branch at the lift detectors of the native lifts**: `oddSupplyAt_of_liftP` on the
native span, from the row states, the finite spaces of maps, the nonzero unit and the self-mates of the lifts of `D`,
at most `2q` lifts, a reference of dimension at most `k` and realized probes of dimension at most `p`, given the
listed data at the lift detectors of the native lifts. -/
theorem nativeOddSupplyAtP (x : SymPlGH.Decision.Compile.Bal.OddInts) (dM gB : ℕ) (c : SymPlGH.Decision.Run.SheetCode)
    (w : SymPlGH.Decision.Branch.PrimCert) (L : List ℝ)
    {ι : Type} [Fintype ι] [DecidableEq ι] {A : StarSubalgebra ℂ (Matrix ι ι ℂ)} {F₀ : RefFrobenius A}
    (G₀ : BimFunctor d F₀) (rows : ∀ Y : C, d.toComplexDagger.RowState Y)
    (fin : ∀ Y Y' : C, FiniteDimensional ℂ (Y ⟶ Y')) (hne : 𝟙 (𝟙_ C) ≠ 0) (mate : SelfMate (d := d) X)
    (hΞ : Fintype.card Ξ ≤ 2 * SymPlGH.Decision.Compile.Bal.oddTableQ x.1 x.2.1)
    (hk : F₀.k ≤ SymPlGH.Decision.Compile.Bal.oddTableK (SymPlGH.Decision.Compile.Bal.oddTableQ x.1 x.2.1))
    (hp : ∀ y, Fintype.card (G₀.obj (S (side y)).probe.obj).bim.ι ≤
      SymPlGH.Decision.Compile.Bal.oddDimP (SymPlGH.Decision.Compile.Bal.oddTableQ x.1 x.2.1))
    (hlist : LiftListedDataP Λ B.native (RuN) (XN) (HruN) (FixN) (HutN) (LawN) (SymmN) hn (GramN) x dM gB c w L
      (G₀.native act) (fun Y => NativeSpan.rowState (rows Y.obj)) (NativeSpan.finiteDimensional fin)
      (native_selfMate X mate)) :
    OddSupplyAtP.{1, v} Λ x dM gB c w L :=
  (oddSupplyAt_of_liftP Λ) B.native (RuN) (XN) (HruN) (FixN) (HutN) (LawN) (SymmN) hn (GramN) x dM gB c w L (G₀.native act)
    (fun Y => NativeSpan.rowState (rows Y.obj)) (NativeSpan.finiteDimensional fin) (NativeSpan.unit_ne_zero hne)
    (native_selfMate X mate) hΞ hk hp hlist

end Native

end SymPlGH.Evaluation.Odd.Detectors.Alpha
