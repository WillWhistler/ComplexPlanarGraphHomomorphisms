module

public import SymPlGH.Decision.Bounded.DetArith
public import SymPlGH.Decision.Loops.Cut.OddBounds
public import SymPlGH.Decision.Compile.Bal.OddCol.MemLeaves
public import SymPlGH.Decision.Bounded.SumGenAll
public import SymPlGH.Decision.Bounded.PairSumT
public import SymPlGH.Decision.Compile.Bal.OddCol.SumTab

/-!
# Bounded expressions at the sum of the corners of the detector setups (Section 44)

Section 44 (the pair theorem used over the resulting sum of corners) with Lemma 43.8, Lemmas 43.1 and 43.2
and Theorem 44.4, at the alphabet of the sum of the corners of the pair setups of the detector ranges at a
separated family of simple units of `T_c` (`detR`, `detD`). `exists_detGenAll` gives a list of generators with at most
`mg` leaves each, in which every map between words of at most `d₀` leaves in all has an expression of size at most
`E₀`, where `d₀` is at least `oddD0 k ℓ a mg`, `oddD0W k ℓ a mg` and `dF`. The number of generators, `mg`, `d₀` and
`E₀` are bounded by the computable functions `detGsN`, `detMg`, `detD0`, `detE0` of `(n, p, k, ℓ, a, dF)`
(`detBounds_computable`).

The word-length function `detDF k ℓ a dF` (the larger of the fixed bound `dF` of the prescribed pairs and of the
membership lengths `oddD0W k ℓ a`, `oddD0 k ℓ a`) and the offset `c = detC n k` of the leaves are fixed first. The
bounded sharp data at the sum are taken at the length function `sumGl (n + k) (detDF k ℓ a dF) c`, which gives the
stable length `m`. The generators of the sharp data at `m` have at most `mg = m + c` leaves, and
`d₀ = detDF k ℓ a dF mg`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Loops SymPlGH.Decision.Loops.Cut
open SymPlGH.Decision.Compile.Bal.Graded SymPlGH.Evaluation.Odd.Chains SymPlGH.Tensor.Symmetry

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

/-- The word length of the memberships grows with the leaves of the generators. -/
theorem oddD0W_mono (k ℓ a : ℕ) {t t' : ℕ} (h : t ≤ t') : oddD0W k ℓ a t ≤ oddD0W k ℓ a t' := by
  unfold oddD0W
  exact max_le_max le_rfl (max_le_max (Nat.mul_le_mul_left _ h) le_rfl)

/-- The bound `detDF` is monotone in its last argument. -/
theorem detDF_mono {k ℓ a dF t t' : ℕ} (h : t ≤ t') : detDF k ℓ a dF t ≤ detDF k ℓ a dF t' := by
  unfold detDF
  exact max_le_max le_rfl (max_le_max (oddD0W_mono k ℓ a h) (oddD0_mono h))

/-- The word length of the memberships is at least the leaves of the generators. -/
theorem le_detDF (k ℓ a dF t : ℕ) : t ≤ detDF k ℓ a dF t := by
  have hW : 1 ≤ Loops.Cut.oddW k ℓ a := by unfold Loops.Cut.oddW; omega
  have h1 : t ≤ Loops.Cut.oddW k ℓ a * t := Nat.le_mul_of_pos_left _ hW
  have h2 : Loops.Cut.oddW k ℓ a * t ≤ oddD0W k ℓ a t :=
    (le_max_left _ _).trans (le_max_right _ _)
  exact h1.trans (h2.trans ((le_max_left _ _).trans (le_max_right _ _)))

/-- The letters of a word are at most its leaves. -/
theorem wlen_le_wleaves {α : Type} (W : Word α) : Fibres.wlen W ≤ wleaves W := by
  rw [← nlv_eq_wleaves, nlv_eq_length_leaves, ← wlen_leaves]
  exact List.length_filter_le _ _

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} (Od : OddDetectorData d)
  (rows : ∀ X : C, d.toComplexDagger.RowState X) (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
  (Q : CentralDuals Od.R.tcRangeCentralLetters)
  (sums : ∀ (n : ℕ) (A : Fin n → C), ∃ (X : C) (O : OrthDecomp d X n A), ∀ j x, (Od.Xs x).Natural (O.ι j))
  (Us : UnitSplit (naturalDagger Od.Xs))
  {ι : Type} [Fintype ι] (a : ι → Fin Us.m) [∀ c, Fact (UnitProj (naturalDagger Od.Xs) (Us.o (a c)))]
  (hs : ∀ c, SimpleUnit (tcDagger Od.Xs Od.gens) (tcUnit (Us.o (a c))))
  (hsep : CornerSep fun c => tcUnit (gens := Od.gens) (Us.o (a c)))

/-- **Every map of bounded length at the sum of the corners of the detector setups has a bounded expression in a
listed family of generators** (Section 43; Theorems 43.9 and 44.4). The word length of the memberships at
generators of at most `t` leaves, `detDF k ℓ a dF t`, the larger of the fixed bound `dF` of the prescribed pairs and of
the membership lengths `oddD0W`, `oddD0`, and the offset `c` of the leaves are fixed first. The bounded sharp data at
the sum (`Bounded.exists_sumGenAll`, through `exists_sumSharp` and `genAll_sharpData_units`) then give a stable length
`m`, generators of at most `mg = m + c` leaves and `d₀ = detDF k ℓ a dF mg`. The number of generators, `mg`, `d₀` and
the expression size `E₀` are bounded by the computable functions `detGsN`, `detMg`, `detD0` and `detE0` of the chain
count `n`, the realized sizes `p` and `k`, the cutoff `ℓ`, the chain length `a` and `dF`, and the generators are those
of the bounded sharp data at the sum within `mg` (`SumSharpCov`). -/
theorem exists_detGenAll {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G₀ : BimFunctor d F)
    {n p k : ℕ} (hn : Fintype.card Od.Γ ≤ n) (hkF : F.k ≤ k) (hι : Fintype.card ι ≤ k) (hkp : k ≤ p)
    (hw : ∀ c (w : List Od.Γ), Fintype.card ((tcRealization Od G₀).ranges.obj
      (cmpRange (tcUnit (Us.o (a c))) (listObj (fun q => incl (tcDagger Od.Xs Od.gens) (Od.chainTc q).obj) w))).bim.ι ≤
        p ^ w.length * k)
    (ℓ a' dF : ℕ) :
    ∃ (Gs : List (Σ X Y : Word (Bool ⊕ (Finset Od.Γ × Bool)),
        real (gl (detR Od rows fin Q sums Us a hs hsep) (detD Od rows fin Q sums Us a hs hsep)) X ⟶
          real (gl (detR Od rows fin Q sums Us a hs hsep) (detD Od rows fin Q sums Us a hs hsep)) Y))
      (E₀ d₀ mg : ℕ),
      GenAll (DaggerKaroubi.monoidalDagger (symDagger (tcDagger Od.Xs Od.gens) (oSum fun c => tcUnit (Us.o (a c)))))
        (detR Od rows fin Q sums Us a hs hsep) (detD Od rows fin Q sums Us a hs hsep) (listedGens Gs) E₀ d₀ ∧
      (∀ g ∈ Gs, wleaves g.1 + wleaves g.2.1 ≤ mg) ∧ oddD0 k ℓ a' mg ≤ d₀ ∧ oddD0W k ℓ a' mg ≤ d₀ ∧ dF ≤ d₀ ∧
      Gs.length ≤ detGsN n p k ℓ a' dF ∧ mg ≤ detMg n p k ℓ a' dF ∧ d₀ ≤ detD0 n p k ℓ a' dF ∧
        E₀ ≤ detE0 n p k ℓ a' dF ∧
      (haveI : Fact (UnitProj (tcDagger Od.Xs Od.gens) (oSum fun c => tcUnit (gens := Od.gens) (Us.o (a c)))) :=
          ⟨unitProj_oSum (fun _ => Fact.out) fun _ _ hne => hsep.orth hne⟩;
        SumSharpCov (tcDagger Od.Xs Od.gens) (fun c => tcUnit (gens := Od.gens) (Us.o (a c))) hsep
          (tc_finiteDimensional fin) (tc_hasOrthSums sums) (detU Od rows fin Q Us a hs) id (tcChain Od) n p k mg Gs) := by
  classical
  have : Fact (UnitProj (tcDagger Od.Xs Od.gens) (oSum fun c => tcUnit (gens := Od.gens) (Us.o (a c)))) :=
    ⟨unitProj_oSum (fun c => Fact.out) fun _ _ hne => hsep.orth hne⟩
  have hZ : ∀ c x, lact (unitK (tcDagger Od.Xs Od.gens) (tcUnit (gens := Od.gens) (Us.o (a c)))) (Od.R.letter x) =
      ract (unitK (tcDagger Od.Xs Od.gens) (tcUnit (gens := Od.gens) (Us.o (a c)))) (Od.R.letter x) :=
    fun c x => Od.letter_lact x
  have hc : Bounded.pE (n + k) + 4 ≤ detC n k := by unfold detC detE; omega
  -- the generators at the sum (Lemmas 43.1, 43.2 and 43.8), the word length and the offset fixed first
  obtain ⟨m, Gs, hm, hall, hlv, hlen, hAt⟩ := Bounded.exists_sumGenAll (tcDagger Od.Xs Od.gens)
    (fun c => tcUnit (gens := Od.gens) (Us.o (a c))) hsep (tcRowState rows) (tc_finiteDimensional fin)
    (tc_hasOrthSums sums) ((tcRealization Od G₀).ranges.restrictFull
      (SymRange (tcDagger Od.Xs Od.gens) (oSum fun c => tcUnit (gens := Od.gens) (Us.o (a c))))) hZ
    (detU Od rows fin Q Us a hs) id (tcChain Od) Od.pair
    (fun q => (frobeniusConjugate (Od.chainTc q)).exactPairing) hn hkF hι hw
    (fun c => Od.letter_card_leE (tcRealization Od G₀) (hw c) hkp) (detDF k ℓ a' dF) hc
  -- `mg = m + c`, `d₀ = oddD0 k ℓ a mg`, and the bounds over the stable lengths `m ≤ detM`
  refine ⟨Gs, detE0At n p k ℓ a' dF m, detDF k ℓ a' dF (m + detC n k), m + detC n k, ?_, hlv,
    (le_max_right _ _).trans (le_max_right _ _), (le_max_left _ _).trans (le_max_right _ _), le_max_left _ _, ?_,
    Nat.add_le_add_right hm _, detDF_mono (Nat.add_le_add_right hm _), Bounded.le_maxEnum .nat _ hm,
    ⟨m, _, Nat.le_add_right _ _, hAt, fun g hg => ?_⟩⟩
  · rw [listedGens_eq_mem]
    exact hall
  · refine hlen.trans ?_
    have h1 : 1 ≤ Bounded.pP0 (n + k) (k * (p ^ 3 + 1)) k := le_max_left _ _
    have h2 : 2 ^ (m + 1) * Bounded.pP0 (n + k) (k * (p ^ 3 + 1)) k ^ m ≤
        2 ^ (detM n p k ℓ a' dF + 1) * Bounded.pP0 (n + k) (k * (p ^ 3 + 1)) k ^ detM n p k ℓ a' dF :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right hm 1)) (Nat.pow_le_pow_right h1 hm)
    have h3 := Nat.mul_le_mul_left (k * k + 1) h2
    unfold detGsN
    omega
  · have h1 := hlv g hg
    have h2 := wlen_le_wleaves g.1
    have h3 := wlen_le_wleaves g.2.1
    have h4 := le_detDF k ℓ a' dF (m + detC n k)
    have h5 : Bounded.pE (n + k) * (Fibres.wlen g.1 + Fibres.wlen g.2.1) ≤
        (Bounded.pE (n + k) + 2) * detDF k ℓ a' dF (m + detC n k) :=
      Nat.mul_le_mul (Nat.le_add_right _ _) (by omega)
    unfold Bounded.sumGl
    omega

end SymPlGH.Decision.Compile.Bal.OddCol
