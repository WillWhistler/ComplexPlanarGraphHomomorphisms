module

public import SymPlGH.Decision.Compile.Bal.DetectorBranchB
public import SymPlGH.Decision.Compile.Bal.SupplyShape
public import SymPlGH.Decision.Spaces.Pair.CentralSetup

/-!
# Bounded completeness of a branch from detector ranges at a central unit component

Theorems 43.9 and 45.2, Section 43
(restriction to simple unit components may be used to verify the sharpness identities, with the answers
reassembled before closure; the bounds are given directly over the full frame).

`PairShapeDataC pnorm bnd` is the bounded pair theorem without a scalar-simple unit: its hypotheses are those
of `PairShapeDataB` less the simplicity of the unit, the pair setup still giving that the central endomorphisms
of the unit are scalars. `detector_shapeC` and `detector_branchCompleteC` are `detector_shapeB` and
`detector_branchCompleteB` at a central unit component of `Tc` (`CentralUnit`) in place of a simple unit, with the
pair setup `detectorPairSetupC`; the shape comes from the bounded pair theorem and the listed data of the branch by
`shape_of_supply`. The data `detector_branchCompleteC` asks for at one code is `DetectorSupplyC`.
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

/-- **Bounded sharp shapes from pair data without a scalar-simple unit** (Theorems 43.9 and 45.2): the
conclusion of `PairShapeDataB` from its hypotheses less the simplicity of the unit. -/
def PairShapeDataC (pnorm : PairInts → ℕ) (bnd : SkelInts → ℕ) : Prop :=
  ∀ {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C)
    {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
    (G : BimFunctor d F) {Λ : Type} {Zl : Λ → C} (_ : PairSetup d Zl)
    {Γ : Type} [Fintype Γ] [LinearOrder Γ] (lt : Γ → Λ) (_ : HasOrthSums d) (Pc : Γ → C)
    (_ : PairData d Pc (fun p => Zl (lt p))) (_ : ∀ p, ExactPairing (Pc p) (Pc p))
    (n p k : ℕ), Fintype.card Γ ≤ n → F.k ≤ k → k ≤ p →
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

/-- **A bounded shape from detector ranges at a central unit component of `Tc`** (for Theorem 43.9):
`detector_shapeB` with a central unit component `o` in place of a simple unit and the
bounded pair theorem without a scalar-simple unit. -/
theorem detector_shapeC (pnorm : PairInts → ℕ) (bnd : SkelInts → ℕ) (hB : PairShapeDataC.{max u v, v} pnorm bnd)
    (prm : PairInts)
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C)
    (rows : ∀ X : C, d.toComplexDagger.RowState X) (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
    {Ξ : Type} (Xs : Ξ → DetectorPassage d) (gens : Set (NaturalCat Xs))
    (sums : ∀ (n : ℕ) (A : Fin n → C), ∃ (X : C) (O : OrthDecomp d X n A), ∀ j x, (Xs x).Natural (O.ι j))
    (R : DetectorRanges Xs gens) (Q : CentralDuals R.tcRangeCentralLetters)
    (o : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens))
    [Fact (UnitProj (tcDagger Xs gens) o)] (hc : CentralUnit (tcDagger Xs gens) o)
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
    (detectorPairSetupC R rows fin Q hc) lt (detector_hasOrthSums sums) Pc hPD selfDual _ _ _ hn hk hkp hp hz
  exact shape_of_supply G pnorm bnd prm hκ hall valid tests Env (hbranch D κ hκ Rm hP)

/-- **Detector data at a central unit component with the listed data of a branch at one code** (for
Theorem 43.9): an ambient with row states and finite Hom spaces, detector passages with
orthogonal sums natural for them, detector ranges with central duals, a central unit component `o` of `Tc`, a
realization `G` of its corner in bimodules over a reference Frobenius algebra, self-dual generators `Pc` with
pair data, all within the integers `prm`, and the listed data of the branch `b` at the code `c` and the literals
`L` at every unitary inclusion of the generators in remainders (`SkelSupply`). -/
def DetectorSupplyC (sps : Branch → BranchSpec) (b : Branch) (bnd : SkelInts → ℕ) (prm : PairInts)
    (c : SheetCode) (L : List ℝ) : Prop :=
  ∃ (C : Type u) (_ : Category.{v} C) (_ : MonoidalCategory C) (_ : Preadditive C)
    (_ : Linear ℂ C) (_ : MonoidalPreadditive C) (_ : MonoidalLinear ℂ C) (d : MonoidalDagger C)
    (_ : ∀ X : C, d.toComplexDagger.RowState X) (_ : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
    (Ξ : Type) (Xs : Ξ → DetectorPassage d) (gens : Set (NaturalCat Xs))
    (_ : ∀ (n : ℕ) (A : Fin n → C), ∃ (X : C) (O : OrthDecomp d X n A),
      ∀ j x, (Xs x).Natural (O.ι j))
    (R : DetectorRanges Xs gens) (_ : CentralDuals R.tcRangeCentralLetters)
    (o : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens))
    (_ : Fact (UnitProj (tcDagger Xs gens) o)) (_ : CentralUnit (tcDagger Xs gens) o)
    (K : Type) (_ : Ring K) (_ : Algebra ℂ K) (_ : StarRing K) (F : RefFrobenius K)
    (G : BimFunctor (Corner.dagger (d := tcDagger Xs gens) (o := o)) F)
    (Γ : Type) (_ : Fintype Γ) (_ : LinearOrder Γ) (lt : Γ → Ξ)
    (Pc : Γ → Corner (tcDagger Xs gens) o)
    (_ : PairData (Corner.dagger (d := tcDagger Xs gens) (o := o)) Pc
      (fun p => cmp o (R.letter (lt p))))
    (_ : ∀ p, ExactPairing (Pc p) (Pc p)),
    Fintype.card Γ ≤ prm.1 ∧ F.k ≤ prm.2.2.1 ∧ prm.2.2.1 ≤ prm.2.1 ∧
    (∀ q, Fintype.card (G.obj (Pc q)).bim.ι ≤ prm.2.1) ∧
    (∀ x : Ξ, Fintype.card (G.obj (cmp o (R.letter x))).bim.ι ≤ prm.2.1 * prm.2.1) ∧
    ∀ (D : Bool → TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))) (κ : Type)
      (_ : Fintype κ) (Rm : κ → TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))),
      (∀ p, ∃ (i : κ) (w : incl (Corner.dagger (d := tcDagger Xs gens) (o := o)) (Pc p) ⟶ Rm i),
        IsUnitary (DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Xs gens) (o := o))) w) →
      SkelSupply G.ranges Rm D id_zeroRangeOf prm bnd ((sps b).valid c) ((sps b).tests c) (· = L)

/-- **Bounded completeness of a branch from detector ranges at a central unit component of `Tc`**
(for Theorem 43.9): `detector_branchCompleteB` with a central unit component
in place of a simple unit and the bounded pair theorem without a scalar-simple unit. -/
theorem detector_branchCompleteC {sps : Branch → BranchSpec} {spec : Branch → BoundedSpec} (b : Branch)
    (pnorm : PairInts → ℕ) (bnd : SkelInts → ℕ) (params : SheetCode → PairInts)
    (hsize : Computable fun c => pnorm (params c))
    (he : spec b = ofBranchSpec (sps b) (fun c => pnorm (params c)) hsize)
    (hB : PairShapeDataC.{max u v, v} pnorm bnd)
    (h : ∀ (c : SheetCode) (S : SymPlGH.Assembly.EdgeProblem) (L : List ℝ), branchOf c = b →
      Denotes c S → S.IsSheet → S.FRT → Described c S L → DetectorSupplyC.{u, v} sps b bnd (params c) c L) :
    BranchCompleteB spec b := by
  refine branchCompleteB_of he fun c S L hb hd hS hF hL => ?_
  obtain ⟨C, _, _, _, _, _, _, d, rows, fin, Ξ, Xs, gens, sums, R, Q, o, ho, hc, K, _, _, _, F, G,
    Γ, _, _, lt, Pc, hPD, selfDual, hn, hk, hkp, hp, hz, hbranch⟩ := h c S L hb hd hS hF hL
  obtain ⟨s₀, hnorm, hv, hh⟩ := detector_shapeC pnorm bnd hB (params c) d rows fin Xs gens sums R Q o hc F G
    lt Pc hPD selfDual hn hk hkp hp hz ((sps b).valid c) ((sps b).tests c) (· = L) hbranch
  exact ⟨s₀, hnorm, hv, hh L rfl⟩

end SymPlGH.Decision.Compile.Bal
