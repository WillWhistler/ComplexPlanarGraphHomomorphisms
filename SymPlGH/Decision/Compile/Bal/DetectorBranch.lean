module

public import SymPlGH.Decision.Compile.Bal.PairBranch
public import SymPlGH.Decision.Spaces.Pair.DetectorSetup

/-!
# Completeness of a branch from detector ranges at a simple unit

Section 45, Lemma 43.6, Section 44 (every simple-unit corner
of `Tc` satisfies Lemma 43.6) and Theorem 43.9 (the pair criterion of Lemma 43.6 is applied with
the single self-dual `P = F(A)` and `Z_P = F(Z)`).

A branch whose sheets supply, at finite raw type, detectors of an ambient category with orthogonal
sums, faithful functionals and finite dimension, their ranges (`DetectorRanges`) with conjugates, a
simple unit `o` of the natural component `Tc`, and on the corner of `o` a realization in bimodules,
chains `P` with the pair data of Lemma 43.6 for the compressed detector ranges and self-duality, together with
the row data of the branch at every resulting shape, is complete (`detector_branchComplete`): the pair
setup, the orthogonal sums and the simple unit of the corner come from `detectorPairSetup`,
`detector_hasOrthSums`, `detector_scalarSimple`, and `pair_branchComplete` concludes.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Pair SymPlGH.Tensor.Symmetry
open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Evaluation.Odd.Chains
open SymPlGH.Decision.Compile

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v

variable (branchOf : SheetCode → Branch) (spec : Branch → BranchSpec)

/-- **Completeness of a branch from detector ranges at a simple unit of `Tc`** (Sections 44 and 45,
Lemma 43.6 and Theorem 43.9). -/
theorem detector_branchComplete (b : Branch)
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
        ∀ (D : Bool → TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))) (κ : Type)
          (_ : Fintype κ) (Rm : κ → TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))),
          (∀ p, ∃ (i : κ) (w : incl (Corner.dagger (d := tcDagger Xs gens) (o := o)) (Pc p) ⟶ Rm i),
            IsUnitary (DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Xs gens) (o := o))) w) →
          ∃ (consts Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl Rm D) X ⟶ real (gl Rm D) Y))
            (lit : ℕ → Option (List (List NumC))) (extra : List (List MTok × List MTok)),
            ∀ (s : Shape) (Am : ℕ → FM) (Mo : Model s Am) (Da : Mo.WData), Da.Matches →
              Mo.ListedChecksAt Da →
              s.dims = bimDims G.ranges Rm D (zeroRangeOf (Corner.dagger (d := tcDagger Xs gens) (o := o))) →
              s.kdim = F.k → s.nsym = 2 → s.extra = extra →
              (∀ n (hn : n < consts.length), s.litOf n = lit n ∧
                Am n = bimRead G.ranges id_zeroRangeOf consts[n].2.2) →
              (∀ k, consts.length ≤ k → s.litOf k = none) →
              (∀ g ∈ Gs, ∃ c ∈ s.catGens,
                c.1 = gcodes (bimE G.ranges Rm D (zeroRangeOf _)) g.1 ∧
                c.2.1 = gcodes (bimE G.ranges Rm D (zeroRangeOf _)) g.2.1 ∧
                Am c.2.2 = bimRead G.ranges id_zeroRangeOf g.2.2) →
              (spec b).valid c s = true ∧ s.Lits L Am ∧ s.Extra Am ∧
                Mo.ReplicaAt ((spec b).tests c s)) :
    BranchComplete branchOf spec b := by
  refine pair_branchComplete branchOf spec b fun c S L hb hd hS hF hL => ?_
  obtain ⟨C, _, _, _, _, _, _, d, rows, fin, Ξ, Xs, gens, sums, R, Q, o, ho, hs, K, _, _, _, F, G,
    Γ, _, _, lt, Pc, hPD, selfDual, hbranch⟩ := h c S L hb hd hS hF hL
  exact ⟨Corner (tcDagger Xs gens) o, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, Corner.dagger, K, inferInstance, inferInstance, inferInstance, F, G, Ξ,
    fun x => cmp o (R.letter x), detectorPairSetup R rows fin Q hs, Γ, inferInstance, inferInstance, lt,
    detector_hasOrthSums sums, Pc, hPD, selfDual, detector_scalarSimple hs, hbranch⟩

end SymPlGH.Decision.Compile.Bal
