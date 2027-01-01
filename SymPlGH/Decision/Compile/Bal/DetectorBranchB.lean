module

public import SymPlGH.Decision.Compile.Bal.DetectorBranch
public import SymPlGH.Decision.Bounded.Shapes
public import SymPlGH.Decision.Compile.Bal.SkelSupply
public import SymPlGH.Decision.Spaces.Pair.CornerRemainders
public import SymPlGH.Decision.Compile.Bal.SupplyShape

/-!
# Bounded completeness of a branch from detector ranges at a simple unit

Theorem 45.2 (a shape specifies the sizes, index sets, words, incidences and finite lists of a check. Use the bounds
below ... At FRT at least one passes by completeness), Sections 43 and 44, Theorems 43.9 and 44.4.

`PairShapeDataB pnorm bnd` is the bounded pair theorem (Theorem 43.9). From pair data with `n` self-dual
generators realized in bimodules of dimension at most `p`, all central letters realized in dimension at
most `p²` (each `Z_P` a summand of `P P`, Theorem 43.9), over a reference of dimension `k ≤ p`, it gives the
letters `D` and remainders `R` of the realized corner, and for every list `hs` of declared slots (sizes at
most `dG`, literal entries of size at most `litN`) and generators `Gs` of the whole category (words with at
most `dG` leaves), at most `cnt` of them together, a skeleton `s₀` with matrices `A₀` carrying the facts
`SkelFacts` — the letter table, the index bound `bnd (n, p, k, dG, cnt)`, the queries of the block tests and
the readings of the encoding blocks — such that every extension of `s₀` by appended slots and further
identities within `extraN` has size at most `pnorm (n, p, k, dG, cnt, litN, extraN)` and, completed by its
universal diagram lists, a model in which data read from the shape pass the listed checks and every listed
term reads a map of the realized category (`SkelModel`).

`PairShapeDataBo pnorm bnd` is its form at the corner of a unit projection `o` (Section 44): the pair data of the
generators are uncut in the ranges of the ambient, the central letters commute with `o`, the pair setup is that of
their restrictions, and the generators are restricted to `o` only as whole words, a restricted word of `w` realized
with at most `p^|w| k` coordinates and a restricted central letter with at most `p³`. Its alphabet is that of the
pair setup: the letters `D` and the restricted remainders `o R_{S,ε} o`.

`detector_shapeB`: the shape of bounded norm produced at one code from detector ranges at a simple unit,
valid and with true sentence at a family of environments, from the data a branch lists on the skeleton
(`SkelSupply`); `detector_shapeBo` the same from uncut pair data in `Tc`. `detector_branchCompleteB`: if a
branch supplies, at every code denoting a sheet of finite raw type, the data of `detector_branchComplete` with these
integers bounded by computable functions `params` of the code, then the branch is complete for the bounded
specification with size `pnorm ∘ params`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Pair SymPlGH.Tensor.Symmetry
open SymPlGH.Decision.Spaces.Fibres
open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Evaluation.Odd.Chains
open SymPlGH.Decision.Compile SymPlGH.Decision.Bounded SymPlGH.Algorithm.Language SymPlGH.Decision.Branch

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v

/-- **Bounded sharp shapes from pair data** (Sections 43 and 44; Theorem 45.2), with the size
bound `pnorm` of the extended skeleton and the index bound `bnd` of the skeleton. -/
def PairShapeDataB (pnorm : PairInts → ℕ) (bnd : SkelInts → ℕ) : Prop :=
  ∀ {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C)
    {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
    (G : BimFunctor d F) {Λ : Type} {Zl : Λ → C} (_ : PairSetup d Zl)
    {Γ : Type} [Fintype Γ] [LinearOrder Γ] (lt : Γ → Λ) (_ : HasOrthSums d) (Pc : Γ → C)
    (_ : PairData d Pc (fun p => Zl (lt p))) (_ : ∀ p, ExactPairing (Pc p) (Pc p))
    (_ : ScalarSimple (𝟙_ C)) (n p k : ℕ), Fintype.card Γ ≤ n → F.k ≤ k → k ≤ p →
    (∀ q, Fintype.card (G.obj (Pc q)).bim.ι ≤ p) →
    (∀ l : Λ, Fintype.card (G.obj (Zl l)).bim.ι ≤ p * p) →
    ∃ (D : Bool → TargetRanges d) (κ : Type) (_ : Fintype κ) (R : κ → TargetRanges d),
      (∀ q, ∃ (i : κ) (w : incl d (Pc q) ⟶ R i), IsUnitary (DaggerKaroubi.monoidalDagger d) w) ∧
      ∀ (dG cnt litN extraN : ℕ) (hs : List DSlot)
        (Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)),
        (∀ g ∈ Gs, (leaves g.1).length + (leaves g.2.1).length ≤ dG) → hs.length + Gs.length ≤ cnt →
        (∀ h ∈ hs, h.Within dG litN) →
        ∃ (s₀ : Shape) (A₀ : ℕ → FM),
          SkelFacts G.ranges R D id_zeroRangeOf (n, p, k, dG, cnt, litN, extraN) bnd hs Gs s₀ A₀ ∧
          ∀ (tl : List DSlot) (extra : List (List MTok × List MTok)), (∀ h ∈ tl, Boxed h.1 h.2.1 h.2.2.2) →
            tyNorm (.list Prog.slotT) (tl.map DSlot.entry) + tyNorm (.list Prog.extraT) extra ≤ extraN →
            tyNorm Prog.shapeT (s₀.extend tl extra) ≤ pnorm (n, p, k, dG, cnt, litN, extraN) ∧
            SkelModel G.ranges R D id_zeroRangeOf (s₀.extend tl extra).fillUniv (s₀.extendA A₀ tl)

/-- **A bounded shape from detector ranges at a simple unit of `Tc`** (Theorems 43.9 and 45.2; Sections 43 and 44):
from the detector ranges, their conjugates, a simple unit `o`, a
realization of the corner, self-dual generators with pair data on the corner, the integers `prm` bounding
the data, and the data a branch lists on every skeleton (`SkelSupply`: validity `valid`, the literals at every
environment `L` with `Env L`, the further identities and the linear tests `tests` at the bimodule readings),
there is a shape of norm at most `pnorm prm` whose completion is valid and whose sentence holds at every such
environment. -/
theorem detector_shapeB (pnorm : PairInts → ℕ) (bnd : SkelInts → ℕ) (hB : PairShapeDataB.{max u v, v} pnorm bnd)
    (prm : PairInts)
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C)
    (rows : ∀ X : C, d.toComplexDagger.RowState X) (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
    {Ξ : Type} (Xs : Ξ → DetectorPassage d) (gens : Set (NaturalCat Xs))
    (sums : ∀ (n : ℕ) (A : Fin n → C), ∃ (X : C) (O : OrthDecomp d X n A), ∀ j x, (Xs x).Natural (O.ι j))
    (R : DetectorRanges Xs gens) (Q : CentralDuals R.tcRangeCentralLetters)
    (o : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens))
    [Fact (UnitProj (tcDagger Xs gens) o)] (hs : SimpleUnit (tcDagger Xs gens) o)
    {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] (F : RefFrobenius K)
    (G : BimFunctor (Corner.dagger (d := tcDagger Xs gens) (o := o)) F)
    {Γ : Type} [Fintype Γ] [LinearOrder Γ] (lt : Γ → Ξ) (Pc : Γ → Corner (tcDagger Xs gens) o)
    (hPD : PairData (Corner.dagger (d := tcDagger Xs gens) (o := o)) Pc (fun p => cmp o (R.letter (lt p))))
    (selfDual : ∀ p, ExactPairing (Pc p) (Pc p))
    (hn : Fintype.card Γ ≤ prm.1) (hk : F.k ≤ prm.2.2.1) (hkp : prm.2.2.1 ≤ prm.2.1)
    (hp : ∀ q, Fintype.card (G.obj (Pc q)).bim.ι ≤ prm.2.1)
    (hz : ∀ x : Ξ, Fintype.card (G.obj (cmp o (R.letter x))).bim.ι ≤ prm.2.1 * prm.2.1)
    (valid : Shape → Bool) (tests : Shape → List TestSpec) (Env : List ℝ → Prop)
    (hbranch : ∀ (D : Bool → TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))) (κ : Type)
      (_ : Fintype κ) (Rm : κ → TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))),
      (∀ p, ∃ (i : κ) (w : incl (Corner.dagger (d := tcDagger Xs gens) (o := o)) (Pc p) ⟶ Rm i),
        IsUnitary (DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Xs gens) (o := o))) w) →
      SkelSupply G.ranges Rm D id_zeroRangeOf prm bnd valid tests Env) :
    ∃ s₀ : Shape, tyNorm Prog.shapeT s₀ ≤ pnorm prm ∧ valid s₀.fillUniv = true ∧
      ∀ L, Env L → (s₀.fillUniv.compileV (tests s₀.fillUniv)).Holds (envOf L) := by
  obtain ⟨D, κ, hκ, Rm, hP, hall⟩ := hB (C := Corner (tcDagger Xs gens) o) Corner.dagger G
    (detectorPairSetup R rows fin Q hs) lt (detector_hasOrthSums sums) Pc hPD selfDual
    (detector_scalarSimple hs) _ _ _ hn hk hkp hp hz
  exact shape_of_supply G pnorm bnd prm hκ hall valid tests Env (hbranch D κ hκ Rm hP)

/-- **Bounded completeness of a branch from detector ranges at a simple unit of `Tc`**
(Theorems 43.9 and 45.2; Sections 43 and 44): the hypothesis of
`detector_branchComplete`, with the number of generators, the bimodule and reference dimensions bounded
by the computable parameters `params c` of the code and the data listed on every skeleton within them
(`SkelSupply`), gives a certificate of size at most `pnorm (params c)`. -/
theorem detector_branchCompleteB {sps : Branch → BranchSpec} {spec : Branch → BoundedSpec} (b : Branch)
    (pnorm : PairInts → ℕ) (bnd : SkelInts → ℕ) (params : SheetCode → PairInts)
    (hsize : Computable fun c => pnorm (params c))
    (he : spec b = ofBranchSpec (sps b) (fun c => pnorm (params c)) hsize)
    (hB : PairShapeDataB.{max u v, v} pnorm bnd)
    (h : ∀ (c : SheetCode) (S : SymPlGH.Assembly.EdgeProblem) (L : List ℝ), branchOf c = b →
      Denotes c S → S.IsSheet → S.FRT → Described c S L →
      ∃ (C : Type u) (_ : Category.{v} C) (_ : MonoidalCategory C) (_ : Preadditive C)
        (_ : Linear ℂ C) (_ : MonoidalPreadditive C) (_ : MonoidalLinear ℂ C) (d : MonoidalDagger C)
        (_ : ∀ X : C, d.toComplexDagger.RowState X) (_ : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
        (Ξ : Type) (Xs : Ξ → DetectorPassage d) (gens : Set (NaturalCat Xs))
        (_ : ∀ (n : ℕ) (A : Fin n → C), ∃ (X : C) (O : OrthDecomp d X n A),
          ∀ j x, (Xs x).Natural (O.ι j))
        (R : DetectorRanges Xs gens) (_ : CentralDuals R.tcRangeCentralLetters)
        (o : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens))
        (_ : Fact (UnitProj (tcDagger Xs gens) o)) (_ : SimpleUnit (tcDagger Xs gens) o)
        (K : Type) (_ : Ring K) (_ : Algebra ℂ K) (_ : StarRing K) (F : RefFrobenius K)
        (G : BimFunctor (Corner.dagger (d := tcDagger Xs gens) (o := o)) F)
        (Γ : Type) (_ : Fintype Γ) (_ : LinearOrder Γ) (lt : Γ → Ξ)
        (Pc : Γ → Corner (tcDagger Xs gens) o)
        (_ : PairData (Corner.dagger (d := tcDagger Xs gens) (o := o)) Pc
          (fun p => cmp o (R.letter (lt p))))
        (_ : ∀ p, ExactPairing (Pc p) (Pc p)),
        Fintype.card Γ ≤ (params c).1 ∧ F.k ≤ (params c).2.2.1 ∧
        (params c).2.2.1 ≤ (params c).2.1 ∧
        (∀ q, Fintype.card (G.obj (Pc q)).bim.ι ≤ (params c).2.1) ∧
        (∀ x : Ξ, Fintype.card (G.obj (cmp o (R.letter x))).bim.ι ≤ (params c).2.1 * (params c).2.1) ∧
        ∀ (D : Bool → TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))) (κ : Type)
          (_ : Fintype κ) (Rm : κ → TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))),
          (∀ p, ∃ (i : κ) (w : incl (Corner.dagger (d := tcDagger Xs gens) (o := o)) (Pc p) ⟶ Rm i),
            IsUnitary (DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Xs gens) (o := o))) w) →
          SkelSupply G.ranges Rm D id_zeroRangeOf (params c) bnd ((sps b).valid c) ((sps b).tests c)
            (· = L)) :
    BranchCompleteB spec b := by
  refine branchCompleteB_of he fun c S L hb hd hS hF hL => ?_
  obtain ⟨C, _, _, _, _, _, _, d, rows, fin, Ξ, Xs, gens, sums, R, Q, o, ho, hs, K, _, _, _, F, G,
    Γ, _, _, lt, Pc, hPD, selfDual, hn, hk, hkp, hp, hz, hbranch⟩ := h c S L hb hd hS hF hL
  obtain ⟨s₀, hnorm, hv, hh⟩ := detector_shapeB pnorm bnd hB (params c) d rows fin Xs gens sums R Q o hs F G
    lt Pc hPD selfDual hn hk hkp hp hz ((sps b).valid c) ((sps b).tests c) (· = L) hbranch
  exact ⟨s₀, hnorm, hv, hh L rfl⟩

end SymPlGH.Decision.Compile.Bal
