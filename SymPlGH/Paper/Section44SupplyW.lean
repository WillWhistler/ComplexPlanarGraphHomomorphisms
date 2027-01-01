module

public import SymPlGH.Paper.Section44PrintedListDataW

/-!
# The supply of the sorted odd branch at the stable length of Step 5 (Theorem 44.4)

The supply of the library (`OddSupplyAtP`, `LiftListedDataP`, `oddSupplyAt_of_liftP`,
`nativeOddSupplyAtP`) with the listed data at the stable length of Step 5 (`OddListDataPW`) and the
property `QPrinted` of the completed shapes: `OddSupplyAtPW`, `LiftListedDataPW`,
`oddSupplyAt_of_liftPW`, `nativeOddSupplyAtPW`.

* `QPrinted`, `VB1CutAt`: the printed rows and the clauses of (VB1) of the completed shapes that the construction of the
  listed data provides (row 17 and the rows on the grading part);
* `oddDimP_le_nP`: the dimension bound of the chains is `n_P`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open SymPlGH.Decision.Compile.Bal.Graded (GPart)

/-- The dimension bound `oddDimP (n⁴)` of the chains is `n_P`. -/
theorem oddDimP_le_nP {n : ℕ} (h : ℕ) (hn : 0 < n) : oddDimP (oddTableQ n h) ≤ SymPlGH.Paper.PrintedRows.nP n := by
  refine max_le ?_ le_rfl
  have hq : 1 ≤ oddTableQ n h := Nat.one_le_pow _ _ hn
  have hK1 : 1 ≤ oddTableK (oddTableQ n h) := Nat.one_le_pow _ _ (by omega)
  show oddTableK (oddTableQ n h) ≤ (oddTableK (oddTableQ n h) * oddTableQ n h) ^ 3
  exact (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_self_pow (by norm_num) _)

end SymPlGH.Decision.Compile.Bal.OddCol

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

open SymPlGH.Decision.Compile.Bal.OddCol (OddListDataPW QPrinted VB1CutAt oddDimP_le_nP)
open SymPlGH.Paper.PrintedRows (nP CatSharp)

/-- **The supply of the sorted odd branch at a code, at the stable length of Step 5**: as `OddSupplyAtP`, with a
reference of positive dimension, realized chains within `n_P`, and the listed data at the stable length
(`OddListDataPW`) with the property `QPrinted` of the completed shapes; as the library's statement
detector data with the conjugates of the detector ranges, a separated family `o` of simple units of `Tc` of at most
`k` corners, a realization `G` of `Tc` within the integers `x` (its reference of dimension at most `k`, every chain
word restricted to each `o_κ` as a whole of dimension at most `p^|w| k`), a grading part `g` of size at most `gB`, and
the data the branch lists on every skeleton of the alphabet of the sum of the corners — the orthogonal sums over the
corners of the letters and restricted remainders of the pair setups of the corners, in the symmetric ranges of the sum
of the units, realized by the restriction of `G` to them — with the checks of the branch and of the grading part at
`g` and the tests at `g`, when every chain restricted to each corner lies unitarily in a restricted remainder of that
corner. -/
def OddSupplyAtPW (x : OddInts) (δ : ℕ) (c : SheetCode) (w : PrimCert) (L : List ℝ) : Prop :=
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
    Fintype.card Od.Γ ≤ 2 * oddTableQ x.1 x.2.1 ∧ 0 < F.k ∧
    F.k ≤ oddTableK (oddTableQ x.1 x.2.1) ∧ Fintype.card ι ≤ oddTableK (oddTableQ x.1 x.2.1) ∧
    (∀ κ (w : List Od.Γ), Fintype.card (G.ranges.obj (cmpRange (o κ) (listObj (fun p => incl
      (tcDagger Od.Xs Od.gens) (Od.chainTc p).obj) w))).bim.ι ≤
        oddDimP (oddTableQ x.1 x.2.1) ^ w.length * oddTableK (oddTableQ x.1 x.2.1)) ∧
    (∀ p, Fintype.card (G.ranges.obj (incl (tcDagger Od.Xs Od.gens) (Od.chainTc p).obj)).bim.ι ≤ nP x.1) ∧
    OddListDataPW x.1 δ c w L rows fin Od sums Q o hs hsep G g
      (fun s => CatSharp s → QPrinted x.1 δ g s ∧ VB1CutAt x δ c w g s)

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
def LiftListedDataPW (x : OddInts) (δ : ℕ) (c : SheetCode) (w : PrimCert) (L : List ℝ)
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
        ∃ g : GPart,
          OddListDataPW x.1 δ c w L (aAmbient_rows (lobj X) rows) (aAmbient_finiteDimensional (lobj X) fin) (Od)
            (liftAmbient_sums B.real ru X hru fix hut law) (liftCentralDuals B.real ru X hru fix hut law symm mate)
            o hs hsep (tcRealization (Od) (aAmbientRealization G₀ (lobj X))) g
            (fun s => CatSharp s → QPrinted x.1 δ g s ∧ VB1CutAt x δ c w g s))

/-- **The supply of the sorted odd branch from the lift detectors and a realization of the opened category**: at the
detector data of the total-zero lifts, with the conjugates of their detector ranges (each lift projection its own
mate) and the orthogonal sums of the ambient, given row states, finite Hom spaces and a nonzero unit in the opened
category, a realization `G₀` of the opened category over a star algebra of matrices whose reference has dimension at
most `oddTableK q` and whose realized probes of the lifts have dimension at most `oddDimP q`, at most `2q` lifts, and
the listed data at the realization of `Tc` given by `G₀` (the realization of the ambient restricted to the natural
category and to `Tc`, over the same reference) at a separated family of simple units of `Tc`, whose chain words
restricted to each unit of the family are within these bounds (`LiftListedDataP Λ`). -/
theorem oddSupplyAt_of_liftPW (x : OddInts) (δ : ℕ) (c : SheetCode) (w : PrimCert) (L : List ℝ)
    {ι : Type} [Fintype ι] [DecidableEq ι] {A : StarSubalgebra ℂ (Matrix ι ι ℂ)} {F₀ : RefFrobenius A}
    (G₀ : BimFunctor d F₀)
    (rows : ∀ Y : C, d.toComplexDagger.RowState Y) (fin : ∀ Y Y' : C, FiniteDimensional ℂ (Y ⟶ Y'))
    (hne : 𝟙 (𝟙_ C) ≠ 0) (mate : SelfMate (d := d) X)
    (hΞ : Fintype.card Ξ ≤ 2 * oddTableQ x.1 x.2.1)
    (hk : F₀.k ≤ oddTableK (oddTableQ x.1 x.2.1)) (hk0 : 0 < F₀.k) (hx1 : 0 < x.1)
    (hp : ∀ y, Fintype.card (G₀.obj (S (side y)).probe.obj).bim.ι ≤ oddDimP (oddTableQ x.1 x.2.1))
    (hlist : LiftListedDataPW B ru X hru fix hut law symm hn gram x δ c w L G₀ rows fin mate) :
    OddSupplyAtPW.{1, v} x δ c w L := by
  obtain ⟨J, hJ, o, ho, hs, hsep, hcard, hlist'⟩ := hlist hne
  have hw : ∀ κ (w' : List (Od).Γ), Fintype.card ((tcRealization (Od) (aAmbientRealization G₀ (lobj X))).ranges.obj
      (cmpRange (o κ) (listObj (fun p => incl (tcDagger (Od).Xs (Od).gens) ((Od).chainTc p).obj) w'))).bim.ι ≤
        oddDimP (oddTableQ x.1 x.2.1) ^ w'.length * oddTableK (oddTableQ x.1 x.2.1) :=
    fun κ w' => (card_tcRealization_le (Od) (o κ) (aAmbientRealization G₀ (lobj X))
      (p := oddDimP (oddTableQ x.1 x.2.1)) (fun y => (card_aAmbientRealization_embedding G₀ (lobj X)
        (FreeMonoidalCategory.of (Sum.inr (Sum.inl (side y))))).trans_le (hp y)) w').trans
      (Nat.mul_le_mul_left _ hk)
  obtain ⟨g, hbr⟩ := hlist' hw
  have hch : ∀ p, Fintype.card ((tcRealization (Od) (aAmbientRealization G₀ (lobj X))).ranges.obj
      (incl (tcDagger (Od).Xs (Od).gens) ((Od).chainTc p).obj)).bim.ι ≤ nP x.1 := fun p =>
    (card_ranges_le _ _).trans ((card_aAmbientRealization_embedding G₀ (lobj X)
      (FreeMonoidalCategory.of (Sum.inr (Sum.inl (side p))))).trans_le ((hp p).trans (oddDimP_le_nP x.2.1 hx1)))
  exact ⟨AAmbient (lobj X), inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    aAmbientDagger d (lobj X), aAmbient_rows (lobj X) rows, aAmbient_finiteDimensional (lobj X) fin, Od,
    liftAmbient_sums B.real ru X hru fix hut law, liftCentralDuals B.real ru X hru fix hut law symm mate, J, hJ, o,
    ho, hs, hsep, A, inferInstance, inferInstance, inferInstance, F₀,
    tcRealization (Od) (aAmbientRealization G₀ (lobj X)), g, hΞ, hk0, hk, hcard, hw, hch, hbr⟩

end Lift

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


open SymPlGH.Decision.Compile.Bal.Graded (LiftListedDataPW OddSupplyAtPW oddSupplyAt_of_liftPW)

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
theorem nativeOddSupplyAtPW (x : SymPlGH.Decision.Compile.Bal.OddInts) (δ : ℕ) (c : SymPlGH.Decision.Run.SheetCode)
    (w : SymPlGH.Decision.Branch.PrimCert) (L : List ℝ)
    {ι : Type} [Fintype ι] [DecidableEq ι] {A : StarSubalgebra ℂ (Matrix ι ι ℂ)} {F₀ : RefFrobenius A}
    (G₀ : BimFunctor d F₀) (rows : ∀ Y : C, d.toComplexDagger.RowState Y)
    (fin : ∀ Y Y' : C, FiniteDimensional ℂ (Y ⟶ Y')) (hne : 𝟙 (𝟙_ C) ≠ 0) (mate : SelfMate (d := d) X)
    (hΞ : Fintype.card Ξ ≤ 2 * SymPlGH.Decision.Compile.Bal.oddTableQ x.1 x.2.1)
    (hk : F₀.k ≤ SymPlGH.Decision.Compile.Bal.oddTableK (SymPlGH.Decision.Compile.Bal.oddTableQ x.1 x.2.1))
    (hk0 : 0 < F₀.k) (hx1 : 0 < x.1)
    (hp : ∀ y, Fintype.card (G₀.obj (S (side y)).probe.obj).bim.ι ≤
      SymPlGH.Decision.Compile.Bal.oddDimP (SymPlGH.Decision.Compile.Bal.oddTableQ x.1 x.2.1))
    (hlist : LiftListedDataPW B.native (RuN) (XN) (HruN) (FixN) (HutN) (LawN) (SymmN) hn (GramN) x δ c w L
      (G₀.native act) (fun Y => NativeSpan.rowState (rows Y.obj)) (NativeSpan.finiteDimensional fin)
      (native_selfMate X mate)) :
    OddSupplyAtPW.{1, v} x δ c w L :=
  oddSupplyAt_of_liftPW B.native (RuN) (XN) (HruN) (FixN) (HutN) (LawN) (SymmN) hn (GramN) x δ c w L (G₀.native act)
    (fun Y => NativeSpan.rowState (rows Y.obj)) (NativeSpan.finiteDimensional fin) (NativeSpan.unit_ne_zero hne)
    (native_selfMate X mate) hΞ hk hk0 hx1 hp hlist

end Native

end SymPlGH.Evaluation.Odd.Detectors.Alpha
