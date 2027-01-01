module

public import SymPlGH.Decision.Compile.Bal.CornerShape
public import SymPlGH.Decision.Compile.Bal.PosSearch

/-!
# Completeness of a branch from pair data with simple unit

Theorem 45.2 (at finite type at least one shape passes, by completeness) and Lemma 43.6;
for the odd cyclic branch Theorem 44.4 (every simple-unit corner of `Tc` satisfies
Lemma 43.6, so the answers are sharp and pass the linear test of Theorem 41.3. This proves completeness). If at every
code of a branch denoting a sheet of finite raw type the branch supplies pair data in a category
with scalar-simple unit realized in bimodules over a reference, and every shape read from the
resulting sharp data (`pair_shapeData`) with suitable constant maps, generators, literal entries and
identities is valid for the code, satisfies its literal tests, its identities and the checks of the
symmetry, and passes the linear tests of the code in the model of the shape, then the branch is complete
(`pair_branchComplete`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Evaluation.Odd.Chains
open SymPlGH.Decision.Compile

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

variable (branchOf : SheetCode → Branch) (spec : Branch → BranchSpec)

/-- **Completeness of a branch from pair data with simple unit** (Theorem 45.2,
Lemma 43.6 and Theorem 44.4). -/
theorem pair_branchComplete (b : Branch)
    (h : ∀ (c : SheetCode) (S : SymPlGH.Assembly.EdgeProblem) (L : List ℝ), branchOf c = b →
      Denotes c S → S.IsSheet → S.FRT → Described c S L →
      ∃ (C : Type u) (_ : Category.{v} C) (_ : MonoidalCategory C) (_ : Preadditive C)
        (_ : Linear ℂ C) (_ : MonoidalPreadditive C) (_ : MonoidalLinear ℂ C) (d : MonoidalDagger C)
        (K : Type) (_ : Ring K) (_ : Algebra ℂ K) (_ : StarRing K) (F : RefFrobenius K)
        (G : BimFunctor d F) (Λ : Type) (Zl : Λ → C) (_ : PairSetup d Zl) (Γ : Type) (_ : Fintype Γ)
        (_ : LinearOrder Γ) (lt : Γ → Λ) (_ : HasOrthSums d) (Pc : Γ → C)
        (_ : PairData d Pc (fun p => Zl (lt p))) (_ : ∀ p, ExactPairing (Pc p) (Pc p))
        (_ : ScalarSimple (𝟙_ C)),
        ∀ (D : Bool → TargetRanges d) (κ : Type) (_ : Fintype κ) (R : κ → TargetRanges d),
          (∀ p, ∃ (i : κ) (w : incl d (Pc p) ⟶ R i),
            IsUnitary (DaggerKaroubi.monoidalDagger d) w) →
          ∃ (consts Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y))
            (lit : ℕ → Option (List (List NumC))) (extra : List (List MTok × List MTok)),
            ∀ (s : Shape) (Am : ℕ → FM) (Mo : Model s Am) (Da : Mo.WData), Da.Matches →
              Mo.ListedChecksAt Da → s.dims = bimDims G.ranges R D (zeroRangeOf d) → s.kdim = F.k →
              s.nsym = 2 → s.extra = extra →
              (∀ n (hn : n < consts.length), s.litOf n = lit n ∧
                Am n = bimRead G.ranges id_zeroRangeOf consts[n].2.2) →
              (∀ k, consts.length ≤ k → s.litOf k = none) →
              (∀ g ∈ Gs, ∃ c ∈ s.catGens,
                c.1 = gcodes (bimE G.ranges R D (zeroRangeOf d)) g.1 ∧
                c.2.1 = gcodes (bimE G.ranges R D (zeroRangeOf d)) g.2.1 ∧
                Am c.2.2 = bimRead G.ranges id_zeroRangeOf g.2.2) →
              (spec b).valid c s = true ∧ s.Lits L Am ∧ s.Extra Am ∧
                Mo.ReplicaAt ((spec b).tests c s)) :
    BranchComplete branchOf spec b := by
  intro c S L hb hd hS hF hL
  obtain ⟨C, _, _, _, _, _, _, d, K, _, _, _, F, G, Λ, Zl, U, Γ, _, _, lt, sums, Pc, hPD, selfDual,
    hunit, hbranch⟩ := h c S L hb hd hS hF hL
  obtain ⟨D, κ, hκ, R, hP, hall⟩ := pair_shapeData G U lt sums Pc hPD selfDual hunit
  obtain ⟨consts, Gs, lit, extra, hLE⟩ := hbranch D κ hκ R hP
  obtain ⟨s, Am, hbx, ha, ⟨Mo, Da, hD, hc⟩, hdims, hk, hn2, hx, hn, hl, hG, -, hsym⟩ := hall consts Gs lit extra
  obtain ⟨hv, hLits, hExtra, hr⟩ := hLE s Am Mo Da hD hc hdims hk hn2 hx hn hl hG
  exact ⟨s, hv, Shape.compileV_of_listed s _ L hbx hLits hExtra ha hsym Mo hD hc hr⟩

end SymPlGH.Decision.Compile.Bal
