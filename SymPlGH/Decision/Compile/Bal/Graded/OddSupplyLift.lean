module

public import SymPlGH.Decision.Compile.Bal.Graded.OddComplete
public import SymPlGH.Decision.Compile.Bal.OddRealization
public import SymPlGH.Decision.Spaces.Pair.EnvelopeOrdinary
public import SymPlGH.Decision.Loops.Cut.LiftOddW
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftShape

/-!
# The supply of the sorted odd branch from the lift detectors and a realization of the opened category

Section 44, Theorem 44.4, Lemma 43.6 and Theorem 45.2.

The supply of the sorted odd branch at a code (`OddSupplyAt`) asks for odd detector data with a separated family of
simple units `o_κ` of `Tc`, one corner in each component (Section 44), a realization of `Tc` over the reference of
the whole category within the integers of the code, a grading part and the data the branch lists on every skeleton of
the alphabet of the sum of the corners; `OddListData` is the last of these at given data.

`oddSupplyAt_of_lift`: take the detector data of the total-zero lifts (`liftDetectorData`), with the conjugates of the
detector ranges (`liftCentralDuals`) and the orthogonal sums of the ambient (`liftAmbient_sums`). A realization of the
opened category over a star algebra of matrices realizes the ambient (`Alpha.aAmbientRealization`) and, restricted to
the natural category and to `Tc`, realizes `Tc` over the same reference: its chain words compressed by any unit, of
length `ℓ`, have dimension at most `p^ℓ k` (`card_listObj_incl_le`), when the reference of the realization has
dimension at most `k = oddTableK q` and the realized probe of every lift dimension at most
`p = oddDimP q` (Theorem 44.4,
`q = q_in^4` bounding the order of the replicated core of the code). With at most `2q` lifts (Theorem 44.4), a nonzero
unit of the opened category, and the listed data at this realization of `Tc` at a separated family of at most `k`
simple units within these bounds (`LiftListedData`), the supply holds.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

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

section List

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- **The data the sorted odd branch lists at a realization of `Tc`** (Section 44, Theorems 44.4 and 45.2,
Section 43; the last condition of `OddSupplyAt`): at a separated family `o` of simple units of `Tc`, when every
chain compressed by each `o_κ` lies unitarily in a restricted remainder of the pair setup of that corner, the data of
the branch on every skeleton of the alphabet of the sum of the corners (the orthogonal sums over the corners of their
letters and restricted remainders, in the symmetric ranges of the sum of the units, realized by the restriction of `G`
to them), with the requests of the completed grading part `fillReq · g`, the checks `oddRV oddMoreW c w · (fillReq · g)`,
`gpOK · (fillReq · g)` and `plainGensListed`, and the tests `oddTests c w · (fillReq · g)`, at the environments
where a chain pins `ζ`, the listed generators being those of bounded sharp data at the sum and the skeletons listing
the queries of the layouts with words of at most `dM` codes. -/
def OddListData (x : OddInts) (dM : ℕ) (c : SheetCode) (w : PrimCert) (L : List ℝ) {d : MonoidalDagger C}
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
      id_zeroRangeOf (oddParams x) dM (pairBndST dM)
      (fun s => oddRV oddMoreW c w s (fillReq s g) && gpOK s (fillReq s g) && s.plainGensListed)
      (fun s => oddTests c w s (fillReq s g)) (fun s => fillReq s g) (ZetaEnv (tOf c w) L)
      (fun dG Gs => SumSharpCov (tcDagger Od.Xs Od.gens) o hsep (tc_finiteDimensional fin) (tc_hasOrthSums sums)
        (fun κ => detectorPairSetup Od.R rows fin Q (hs κ)) id
        (fun p => incl (tcDagger Od.Xs Od.gens) (Od.chainTc p).obj)
        (oddParams x).1 (oddParams x).2.1 (oddParams x).2.2.1 dG Gs)

end List

section Tc

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **The realization of `Tc` from a realization of the category**: its restriction to the natural category of the
detectors and then to `Tc`, over the same reference. -/
def tcRealization (Od : OddDetectorData d) (G : BimFunctor d F) : BimFunctor (tcDagger Od.Xs Od.gens) F :=
  (G.toNatural Od.Xs).restrictFull (tcObj Od.Xs Od.gens)

/-- **The sizes of the restricted chain words in the realization of `Tc`** (Section 44): a chain word of
length `ℓ` restricted to `o` as a whole has dimension at most `p^ℓ F.k` when the realized chains have dimension at
most `p`. -/
theorem card_tcRealization_le (Od : OddDetectorData d)
    (o : 𝟙_ (NaturalComponent Od.Xs Od.gens) ⟶ 𝟙_ (NaturalComponent Od.Xs Od.gens))
    [Fact (UnitProj (tcDagger Od.Xs Od.gens) o)] (G : BimFunctor d F) {p : ℕ}
    (hp : ∀ q, Fintype.card (G.obj (Od.chain q).obj).bim.ι ≤ p) (w : List Od.Γ) :
    Fintype.card ((tcRealization Od G).ranges.obj
      (cmpRange o (listObj (fun q => incl (tcDagger Od.Xs Od.gens) (Od.chainTc q).obj) w))).bim.ι ≤
        p ^ w.length * F.k :=
  (card_ranges_le (tcRealization Od G) _).trans
    (card_listObj_incl_le (tcRealization Od G) (fun q => (Od.chainTc q).obj) hp w)

end Tc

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

/-- **The listed data of the sorted odd branch at the lift detectors** (Section 44, Theorems 44.4 and 45.2;
the last hypothesis of `oddSupplyAt_of_lift`): when the opened category has a nonzero unit, a separated family of at
most `oddTableK q` simple units of `Tc` (one corner in each component) such that, when the realization of `Tc` given
by `G₀` is within the bounds of the integers `x` at the chain words compressed by each unit of the family, a grading
part of norm at most `gB` carries the listed data of the branch at that realization, the conjugates of the detector
ranges being the lift projections as their own mates. -/
def LiftListedData (x : OddInts) (dM gB : ℕ) (c : SheetCode) (w : PrimCert) (L : List ℝ)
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
          OddListData x dM c w L (aAmbient_rows (lobj X) rows) (aAmbient_finiteDimensional (lobj X) fin) (Od)
            (liftAmbient_sums B.real ru X hru fix hut law) (liftCentralDuals B.real ru X hru fix hut law symm mate)
            o hs hsep (tcRealization (Od) (aAmbientRealization G₀ (lobj X))) g)

/-- **The supply of the sorted odd branch from the lift detectors and a realization of the opened category**
(Sections 43 and 44): at the detector data of the total-zero lifts, with the conjugates
of their detector ranges (each lift projection its own mate) and the orthogonal sums of the ambient, given row states,
finite Hom spaces and a nonzero unit in the opened category, a realization `G₀` of the opened category over a star
algebra of matrices whose reference has dimension at most `oddTableK q` and whose realized probes of the lifts have
dimension at most `oddDimP q`, at most `2q` lifts, and the listed data at the realization of `Tc` given by `G₀` (the
realization of the ambient restricted to the natural category and to `Tc`, over the same reference) at a separated
family of simple units of `Tc`, whose chain words restricted to each unit of the family are within these bounds
(`LiftListedData`). -/
theorem oddSupplyAt_of_lift (x : OddInts) (dM gB : ℕ) (c : SheetCode) (w : PrimCert) (L : List ℝ)
    {ι : Type} [Fintype ι] [DecidableEq ι] {A : StarSubalgebra ℂ (Matrix ι ι ℂ)} {F₀ : RefFrobenius A}
    (G₀ : BimFunctor d F₀)
    (rows : ∀ Y : C, d.toComplexDagger.RowState Y) (fin : ∀ Y Y' : C, FiniteDimensional ℂ (Y ⟶ Y'))
    (hne : 𝟙 (𝟙_ C) ≠ 0) (mate : SelfMate (d := d) X)
    (hΞ : Fintype.card Ξ ≤ 2 * oddTableQ x.1 x.2.1)
    (hk : F₀.k ≤ oddTableK (oddTableQ x.1 x.2.1))
    (hp : ∀ y, Fintype.card (G₀.obj (S (side y)).probe.obj).bim.ι ≤ oddDimP (oddTableQ x.1 x.2.1))
    (hlist : LiftListedData B ru X hru fix hut law symm hn gram x dM gB c w L G₀ rows fin mate) :
    OddSupplyAt.{1, v} x dM gB c w L := by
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

end SymPlGH.Decision.Compile.Bal.Graded
