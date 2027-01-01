module

public import SymPlGH.Paper.Section44ShapeTargets
public import SymPlGH.Paper.Section44SummedDecomp
public import SymPlGH.Paper.Section44CornerDims
public import SymPlGH.Paper.Section44StablePrinted
public import SymPlGH.Paper.Section44GenAllWires
public import SymPlGH.Paper.Section44SkelRows
public import SymPlGH.Paper.OddMomentSharp.E.CoreCount
public import SymPlGH.Decision.Bounded.SumGenAll

/-!
# Step 5 at the sum of the corners, at the printed numbers (Theorem 44.4)

At the sum of the corners, with the summed comparisons (Section44SummedDecomp) and the dimensions
of the alphabet of the sum bounded by the printed numbers (Section44CornerDims):

* the letters of the sum have dimension at most `ν_num + n_Z + n_Z²`, the remainders and their duals
  at most `n_P^{2n′} n_Z` (`card_sumLetter_le_dEx`, `card_sumRem_le_dRem`), and the products of two
  of them sum to at most `n′_rk` (`sum_card_le_nRk`);
* the stable index for the function `G` of row 25 is at most `printedIdx n ℓ`, and at its length
  `m = len_ia` the generators of the sharp data express every map between words of at most
  `max {l_fix, l_cj (m + 2 n_cmp + 6)}` leaves (`exists_sumGenAll_printed`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.PrintedRows

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Spaces.Fibres
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Tensor.Symmetry
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Bounded SymPlGH.Algorithm.Language
open SymPlGH.Paper.OddMomentSharp

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

/-! ### The printed numbers -/

theorem nPrime_pos {n : ℕ} (hn : 0 < n) : 1 ≤ nPrime n := Nat.one_le_iff_ne_zero.2 (by unfold nPrime; positivity)

theorem nuNum_pos (n : ℕ) : 1 ≤ nuNum n := by
  unfold nuNum
  rcases Nat.eq_zero_or_pos (nPrime n) with h | h
  · rw [h]; simp
  · exact Nat.one_le_iff_ne_zero.2 (by positivity)

theorem nuNum_le_nP {n : ℕ} (hn : 0 < n) : nuNum n ≤ nP n := by
  have h1 := nPrime_pos hn
  have h2 := nuNum_pos n
  unfold nP
  calc nuNum n ≤ nuNum n * nPrime n := Nat.le_mul_of_pos_right _ (by omega)
    _ ≤ (nuNum n * nPrime n) ^ 3 := Nat.le_self_pow (by norm_num) _

theorem nP_pos {n : ℕ} (hn : 0 < n) : 1 ≤ nP n := (nuNum_pos n).trans (nuNum_le_nP hn)

theorem nuNum_le_pow {n : ℕ} (hn : 0 < n) : nuNum n ≤ nP n ^ (2 * nPrime n) :=
  (nuNum_le_nP hn).trans (Nat.le_self_pow (by have := nPrime_pos hn; omega) _)

/-- The letters: `g Z + g² Z² ≤ ν_num + n_Z + n_Z²` at `g ≤ 2 n′`, `Z = n_P²`. -/
theorem letterBound_le_dEx {n g : ℕ} (hg : g ≤ 2 * nPrime n) :
    g * nP n ^ 2 + g ^ 2 * (nP n ^ 2) ^ 2 ≤ dEx n := by
  unfold dEx nZ
  have h1 : g * nP n ^ 2 ≤ 4 * nPrime n * nP n ^ 2 := Nat.mul_le_mul_right _ (by omega)
  have h2 : g ^ 2 * (nP n ^ 2) ^ 2 ≤ (4 * nPrime n * nP n ^ 2) ^ 2 := by
    rw [show (4 * nPrime n * nP n ^ 2) ^ 2 = (4 * nPrime n) ^ 2 * (nP n ^ 2) ^ 2 by ring]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)
  omega

/-- The remainders: `max ν ((1 + g n_P²) n_P^{2n′}) ≤ (1 + 2n′ n_P²) n_P^{2n′}`. -/
theorem remBound_le {n g : ℕ} (hn : 0 < n) (hg : g ≤ 2 * nPrime n) :
    max (nuNum n) ((1 + g * nP n ^ 2) * nP n ^ (2 * nPrime n)) ≤
      (1 + 2 * nPrime n * nP n ^ 2) * nP n ^ (2 * nPrime n) := by
  refine max_le ((nuNum_le_pow hn).trans (Nat.le_mul_of_pos_left _ (by omega))) ?_
  exact Nat.mul_le_mul_right _ (by have := Nat.mul_le_mul_right (nP n ^ 2) hg; omega)

theorem remBound_le_dRem {n : ℕ} (hn : 0 < n) :
    (1 + 2 * nPrime n * nP n ^ 2) * nP n ^ (2 * nPrime n) ≤ dRem n := by
  have h1 := nPrime_pos hn
  have h2 : 1 ≤ nP n ^ 2 := Nat.one_le_pow _ _ (nP_pos hn)
  have h3 : 1 ≤ 2 * nPrime n * nP n ^ 2 := by nlinarith
  unfold dRem nZ
  calc (1 + 2 * nPrime n * nP n ^ 2) * nP n ^ (2 * nPrime n)
      ≤ (2 * (2 * nPrime n * nP n ^ 2)) * nP n ^ (2 * nPrime n) := Nat.mul_le_mul_right _ (by omega)
    _ = nP n ^ (2 * nPrime n) * (4 * nPrime n * nP n ^ 2) := by ring

/-- The count `n′_rk`: `(A + 1)(1 + b) W ≤ A (2b) W` at `A = 2^{2n′+1} ≥ 8`, `b = 2n′ n_P² ≥ 2`. -/
theorem remCount_le {n A : ℕ} (hn : 0 < n) (hA : A ≤ nRem n) :
    (A + 1) * ((1 + 2 * nPrime n * nP n ^ 2) * nP n ^ (2 * nPrime n)) ≤ nRem n * dRem n := by
  have h1 := nPrime_pos hn
  have h2 : 1 ≤ nP n ^ 2 := Nat.one_le_pow _ _ (nP_pos hn)
  have hb : 2 ≤ 2 * nPrime n * nP n ^ 2 := by nlinarith
  have hR : 8 ≤ nRem n := by
    unfold nRem
    calc 8 = 2 ^ 3 := rfl
      _ ≤ 2 ^ (2 * nPrime n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  set b := 2 * nPrime n * nP n ^ 2 with hbdef
  set W := nP n ^ (2 * nPrime n)
  have hdR : dRem n = (2 * b) * W := by
    unfold dRem nZ; rw [hbdef]; ring
  rw [hdR]
  have key : (A + 1) * (1 + b) ≤ nRem n * (2 * b) := by
    have : (nRem n + 1) * (1 + b) ≤ nRem n * (2 * b) := by nlinarith
    exact (Nat.mul_le_mul_right _ (by omega)).trans this
  calc (A + 1) * ((1 + b) * W) = ((A + 1) * (1 + b)) * W := by ring
    _ ≤ (nRem n * (2 * b)) * W := Nat.mul_le_mul_right _ key
    _ = nRem n * (2 * b * W) := by ring

theorem wleaves_canonL_le_max {α : Type} : ∀ l : List α, wleaves (canonL l) ≤ max 1 l.length
  | [] => by simp [canonL, wleaves]
  | [_] => by simp [canonL, wleaves]
  | a :: b :: l => by
    have := wleaves_canonL_le_max (b :: l)
    simp only [canonL, wleaves, List.length_cons] at this ⊢
    omega

/-! ### The sum of the corners -/

universe u v

section Sum

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {ι : Type} [Fintype ι] {o : ι → (𝟙_ C ⟶ 𝟙_ C)} [∀ κ, Fact (UnitProj d (o κ))] (hsep : CornerSep o)
  (sums : HasOrthSums d) {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  (G : BimFunctor (symDagger d (oSum o)) F) {Λ : Type} {Zl : Λ → TargetRanges d}
  (U : ∀ κ, PairSetup (Corner.dagger (d := d) (o := o κ)) (fun l => cmp (o κ) (Zl l)))
  {Γ : Type} [Fintype Γ] [LinearOrder Γ] (lt : Γ → Λ) (Pc : Γ → TargetRanges d)
  (selfDual : ∀ p, ExactPairing (Pc p) (Pc p))

/-- The dimension of the letters, the remainders and their duals at the sum, at the printed
numbers. -/
structure SumDims (n : ℕ) : Prop where
  letterLe : ∀ b, Fintype.card (G.ranges.obj (sumLetter hsep sums U lt b)).bim.ι ≤ dEx n
  remLe : ∀ i, Fintype.card (G.ranges.obj (rem (sumRem hsep sums U lt Pc) i)).bim.ι ≤
    (1 + 2 * nPrime n * nP n ^ 2) * nP n ^ (2 * nPrime n)
  dualLe : ∀ i, Fintype.card (G.ranges.obj (sumDualRem hsep sums U lt Pc selfDual i)).bim.ι ≤
    (1 + 2 * nPrime n * nP n ^ 2) * nP n ^ (2 * nPrime n)

/-- **The dimensions of the alphabet of the sum at the printed numbers** (Theorem 44.4, Step 1):
from central letters of total dimension at most `n_P²` and chain words of at most `2n′` letters of
total dimension at most `n_P^{2n′}` over the corners. -/
theorem sumDims_of {n : ℕ} (hn : 0 < n) (hΓ : Fintype.card Γ ≤ 2 * nPrime n) (hk : F.k ≤ nuNum n)
    (hzS : ∀ b a, ∑ κ, cornerLetterDim hsep G κ (Zl := Zl) (letterIdx κ (U κ) b a) ≤ nP n ^ 2)
    (hwS : ∀ w : List Γ, w.length ≤ Fintype.card Γ → ∑ κ, wc hsep G Pc κ w ≤ nP n ^ (2 * nPrime n)) :
    SumDims hsep sums G U lt Pc selfDual n where
  letterLe b := (card_sumLetter_le_sum hsep G sums U lt b (hzS b)).trans (letterBound_le_dEx hΓ)
  remLe i := ((card_sumRem_le_sum hsep G sums U lt Pc (fun a => by simpa [letterIdx] using hzS true a) hwS i).trans
    (max_le_max hk le_rfl)).trans ((remBound_le hn le_rfl).trans' (max_le_max le_rfl
      (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hΓ) 1))))
  dualLe i := ((card_sumDualRem_le_sum hsep G sums U lt Pc selfDual (hzS false) hwS i).trans
    (max_le_max hk le_rfl)).trans ((remBound_le hn le_rfl).trans' (max_le_max le_rfl
      (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hΓ) 1))))

theorem SumDims.rem_le_dRem {n : ℕ} (hn : 0 < n) (h : SumDims hsep sums G U lt Pc selfDual n) (i) :
    Fintype.card (G.ranges.obj (rem (sumRem hsep sums U lt Pc) i)).bim.ι ≤ dRem n :=
  (h.remLe i).trans (remBound_le_dRem hn)

theorem SumDims.dual_le_dRem {n : ℕ} (hn : 0 < n) (h : SumDims hsep sums G U lt Pc selfDual n) (i) :
    Fintype.card (G.ranges.obj (sumDualRem hsep sums U lt Pc selfDual i)).bim.ι ≤ dRem n :=
  (h.dualLe i).trans (remBound_le_dRem hn)

/-- **The products of the duals of the remainders and the remainders sum to at most `n′_rk`**
(44.rk-var). -/
theorem SumDims.sum_card_le_nRk {n : ℕ} (hn : 0 < n) (hΓ : Fintype.card Γ ≤ 2 * nPrime n)
    (h : SumDims hsep sums G U lt Pc selfDual n) :
    ∑ t : Option (Finset Γ × Bool) × Option (Finset Γ × Bool),
      Fintype.card (G.ranges.obj (sumDualRem hsep sums U lt Pc selfDual t.1 ⊗ rem (sumRem hsep sums U lt Pc) t.2)).bim.ι
        ≤ nRk n := by
  set Dm := (1 + 2 * nPrime n * nP n ^ 2) * nP n ^ (2 * nPrime n)
  have hA : Fintype.card (Finset Γ × Bool) ≤ nRem n := by
    rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_bool]
    unfold nRem
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hΓ)
  calc ∑ t : Option (Finset Γ × Bool) × Option (Finset Γ × Bool),
        Fintype.card (G.ranges.obj (sumDualRem hsep sums U lt Pc selfDual t.1 ⊗ rem (sumRem hsep sums U lt Pc) t.2)).bim.ι
      ≤ ∑ _t : Option (Finset Γ × Bool) × Option (Finset Γ × Bool), Dm * Dm :=
        Finset.sum_le_sum fun t _ => (card_tensor_obj_le G.ranges _ _).trans (Nat.mul_le_mul (h.dualLe t.1) (h.remLe t.2))
    _ = ((Fintype.card (Finset Γ × Bool) + 1) * Dm) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_option, smul_eq_mul]; ring
    _ ≤ (nRem n * dRem n) ^ 2 := Nat.pow_le_pow_left (remCount_le hn hA) 2

end Sum

section GenAll

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {ι : Type} [Fintype ι] {o : ι → (𝟙_ C ⟶ 𝟙_ C)} [∀ κ, Fact (UnitProj d (o κ))] (hsep : CornerSep o)
  [Fact (UnitProj d (oSum o))]
  (rows : ∀ X : C, d.toComplexDagger.RowState X) (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
  (sums : HasOrthSums d) {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  (G : BimFunctor (symDagger d (oSum o)) F) {Λ : Type} {Zl : Λ → TargetRanges d}
  (hZ : ∀ κ l, lact (unitK d (o κ)) (Zl l) = ract (unitK d (o κ)) (Zl l))
  (U : ∀ κ, PairSetup (Corner.dagger (d := d) (o := o κ)) (fun l => cmp (o κ) (Zl l)))
  {Γ : Type} [Fintype Γ] [LinearOrder Γ] (lt : Γ → Λ) (Pc : Γ → TargetRanges d)
  (hPD : PairData (DaggerKaroubi.monoidalDagger d) Pc (fun p => Zl (lt p)))
  (selfDual : ∀ p, ExactPairing (Pc p) (Pc p))

include rows hZ hPD in
/-- **Step 5 at the sum of the corners at the printed numbers** (Theorem 44.4, Step 5; Lemmas
43.1, 43.stable-gives and 44.stable): the stable index for the function `G` of row 25 is at
most `printedIdx n ℓ`, and at its length `m` a listed family of at most `genCountP n m` generators of
at most `m + 2 n_cmp + 6` leaves expresses every map between words of at most `memWires n ℓ m` leaves
within `genSizeP n ℓ m`; the family is that of the sharp data at the stable index (`SharpCover`). -/
theorem exists_sumGenAll_printed (n ℓ : ℕ) (hn : 0 < n) (hΓ : Fintype.card Γ ≤ 2 * nPrime n)
    (hk0 : 0 < F.k) (hk : F.k ≤ nuNum n)
    (hzS : ∀ b a, ∑ κ, cornerLetterDim hsep G κ (Zl := Zl) (letterIdx κ (U κ) b a) ≤ nP n ^ 2)
    (hwS : ∀ w : List Γ, w.length ≤ Fintype.card Γ → ∑ κ, wc hsep G Pc κ w ≤ nP n ^ (2 * nPrime n)) :
    ∃ ia, ia ≤ printedIdx n ℓ ∧
      StableIndexAt (DaggerKaroubi.monoidalDagger (symDagger d (oSum o)))
        (range_finiteDimensional (symDagger d (oSum o)).toComplexDagger (sym_finiteDimensional fin))
        (sumDualRem hsep sums U lt Pc selfDual) (sumRem hsep sums U lt Pc)
        (sumLetterPair hsep sums U lt).r (sumLetterPair hsep sums U lt).s (gFun n ℓ) ia ∧
      ∃ (Gs : List (Σ X Y : Word (Bool ⊕ (Finset Γ × Bool)),
          real (gl (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt)) X ⟶
            real (gl (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt)) Y)) (E₀ : ℕ),
        GenAll (DaggerKaroubi.monoidalDagger (symDagger d (oSum o))) (sumRem hsep sums U lt Pc)
          (sumLetter hsep sums U lt)
          (fun X Y => {f | (⟨X, Y, f⟩ : Σ X Y : Word (Bool ⊕ (Finset Γ × Bool)),
            real (gl (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt)) X ⟶
              real (gl (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt)) Y) ∈ Gs})
          E₀ (memWires n ℓ (lenSeq n ℓ ia)) ∧
        (∀ g ∈ Gs, wleaves g.1 + wleaves g.2.1 ≤ lenSeq n ℓ ia + 2 * nCmp n + 6) ∧
        Gs.length ≤ genCountP n (lenSeq n ℓ ia) ∧ E₀ ≤ genSizeP n ℓ (lenSeq n ℓ ia) ∧
        SharpCover hsep fin sums G U lt Pc selfDual n ℓ ia Gs := by
  classical
  set fin' := range_finiteDimensional (symDagger d (oSum o)).toComplexDagger (sym_finiteDimensional fin)
  have rows' : ∀ X : TargetRanges (symDagger d (oSum o)),
      (DaggerKaroubi.monoidalDagger (symDagger d (oSum o))).toComplexDagger.RowState X :=
    fun X => rangeRowState X (Pair.symRowState rows X.obj.X)
  -- the summed comparisons and the dimensions (Steps 1 and 2)
  obtain ⟨E, hEi, hEn, hEw, hE2⟩ := exists_summedDecomp hsep sums U lt Pc hZ hPD
  have hdims := sumDims_of hsep sums G U lt Pc selfDual hn hΓ hk hzS hwS
  have hϱ := SumDims.sum_card_le_nRk hsep sums G U lt Pc selfDual hn hΓ hdims
  have hnc : Fintype.card Γ + 2 ≤ nCmp n := by unfold nCmp; omega
  have hEl : ∀ i l, ∀ x ∈ E.normal.blocks i l, wlen x.2.1 ≤ nCmp n := fun i l x hx => by
    obtain ⟨y, hy, -, e⟩ := Decompositions.wlen_normal hx
    rw [e]; exact (hEw i l y hy).trans hnc
  have hElv : ∀ i l, ∀ x ∈ E.normal.blocks i l, wleaves x.2.1 ≤ nCmp n := fun i l x hx => by
    obtain ⟨y, hy, e, -⟩ := Decompositions.wlen_normal hx
    rw [e]
    refine (wleaves_canonL_le_max _).trans (max_le (by unfold nCmp; omega) ?_)
    rw [length_wlistL]; exact (hEw i l y hy).trans hnc
  have hBk : ∀ i l, (E.normal.blocks i l).length ≤ cmpTermsP n := fun i l => by
    rw [Decompositions.length_normal]
    exact (hEn i l).trans (Nat.pow_le_pow_right (by norm_num) hΓ)
  -- the stable index (Lemma 43.8)
  obtain ⟨ia, hia, hst⟩ := exists_stableIndex_printed G.ranges rows' fin' (sumLetters hsep sums U lt)
    (sumLetter_conjugateCups hsep sums U lt) (sumLetterPair_exchanged hsep sums U lt)
    (sumDualRem hsep sums U lt Pc selfDual) (sumPairW hsep sums U lt) n ℓ hk hdims.letterLe hϱ
  refine ⟨ia, hia, hst, ?_⟩
  set m := lenSeq n ℓ ia with hm
  have hGl : ∀ m', 2 * m' + 2 * nCmp n + 4 ≤ gFun n ℓ m' := fun m' => by unfold gFun; omega
  -- the bounded sharp data at the stable index
  obtain ⟨bs, hbs, hbn, hcan, hbw, hA, hsg, hH⟩ := exists_boundedSharpData_of_stable_range rows' fin'
    (sumLetters hsep sums U lt) (sumDualRem hsep sums U lt Pc selfDual) (sumPairRem hsep sums U lt Pc selfDual)
    dualD (sumPairW hsep sums U lt) wlen_dualD
    (fun i j => EndMatRep.ofBimFunctor G.ranges (sumDualRem hsep sums U lt Pc selfDual i ⊗ rem (sumRem hsep sums U lt Pc) j))
    (fun i j => EndMatRep.ofBimFunctor_id G.ranges _) E.normal (Decompositions.normal_isometric hEi) hEl
    (gFun n ℓ) hGl hst
  -- every map of bounded length (Lemma 43.7, in wires)
  have hK : ∀ w : Word Bool, 0 < wlen w →
      Module.finrank ℂ (𝟙_ (TargetRanges (symDagger d (oSum o))) ⟶ real (sumLetter hsep sums U lt) w) ≤
        dEx n ^ wlen w := fun w hw =>
    (finrank_states_le_card G.ranges _ w hw).trans
      (Nat.pow_le_pow_left (max_le (hdims.letterLe false) (hdims.letterLe true)) _)
  have hdm : ∀ b, Fintype.card (G.ranges.obj (sumLetter hsep sums U lt b)).bim.ι ≤
      max (nuNum n) (max (dEx n) (dRem n)) := fun b => (hdims.letterLe b).trans
    ((le_max_left _ _).trans (le_max_right _ _))
  have hrm : ∀ i, Fintype.card (G.ranges.obj (rem (sumRem hsep sums U lt Pc) i)).bim.ι ≤
      max (nuNum n) (max (dEx n) (dRem n)) := fun i => (SumDims.rem_le_dRem hsep sums G U lt Pc selfDual hn hdims i).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have hN := finrank_normal_le G.ranges (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt)
    (L₀ := nCmp n * memWires n ℓ m) hdm hk hrm
  have hH' : ∀ i U' j V, Fibres.wlen U' + Fibres.wlen V ≤ nCmp n * memWires n ℓ m →
      H (stSpaces (d := DaggerKaroubi.monoidalDagger (symDagger d (oSum o))) fin'
        (sumLetterPair hsep sums U lt).r (sumLetterPair hsep sums U lt).s m) bs i U' j V = ⊤ :=
    fun i U' j V h => hH i U' j V (h.trans (show nCmp n * memWires n ℓ m ≤ gFun n ℓ m by unfold gFun memWires; omega))
  have hcan' : ∀ i j (x : bs.idx i j), ∃ l : List Bool, bs.word x = canonL l ∧ l.length ≤ m := hcan
  have hall := genAll_sharpData_units_wires (Z := sumLetters hsep sums U lt) rows' fin'
    (sumLetter_conjugateCups hsep sums U lt) (sumLetterPair_exchanged hsep sums U lt) hK
    (lκ := Finset.univ.toList) (fun l => Finset.mem_toList.2 (Finset.mem_univ l)) (fun _ _ x => mem_lidxOf bs hbs x)
    hcan' hA hBk hElv hEl (by unfold nCmp; omega) (d₀ := memWires n ℓ m) hH' hN
  refine ⟨sharpList (centralPassages (sumRem hsep sums U lt Pc) (sumLetters hsep sums U lt)) E.normal bs
    (stGens fin' (sumLetterPair hsep sums U lt).r (sumLetterPair hsep sums U lt).s m) [true, false]
    Finset.univ.toList (lidxOf bs hbs), _, hall, ?_, ?_, le_rfl,
    ⟨E, bs, hbs, hEi, hEn, hEw, hE2,
      fun i j => (hbn i j).trans ((EndMatRep.ofBimFunctor G.ranges _).rangeDim_le_card _), hcan, hbw, hA, hsg, hH, rfl⟩⟩
  -- the leaves of the generators
  · intro g hg
    have hbw' : ∀ i j (x : bs.idx i j), wleaves (bs.word x) ≤ m + 1 := fun i j x => by
      obtain ⟨l, e, hl⟩ := hcan i j x
      have h' : m = sharpSeq (gFun n ℓ) ia := rfl
      rw [e]; exact (wleaves_canonL_le l).trans (by omega)
    refine (sharpList_leaves hElv hbw' (stGens_leaves _ _ _ m) g hg).trans
      (max_le (by omega) (max_le (by omega) (max_le (by omega) (by omega))))
  -- the number of generators
  · have hl : (Finset.univ : Finset (Finset Γ × Bool)).toList.length ≤ nRem n := by
      rw [Finset.length_toList, Finset.card_univ, Fintype.card_prod, Fintype.card_finset, Fintype.card_bool]
      unfold nRem
      rw [pow_succ]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hΓ)
    have hNb : ∀ i j, (lidxOf bs hbs i j).length ≤ dRem n ^ 2 := fun i j => by
      rw [length_lidxOf]
      refine (hbn i j).trans (((EndMatRep.ofBimFunctor G.ranges _).rangeDim_le_card _).trans ?_)
      rw [EndMatRep.card_ofBimFunctor, pow_two]
      exact (card_tensor_obj_le G.ranges _ _).trans (Nat.mul_le_mul (SumDims.dual_le_dRem hsep sums G U lt Pc selfDual hn hdims i)
        (SumDims.rem_le_dRem hsep sums G U lt Pc selfDual hn hdims j))
    have hst := length_statesList_le_pow G.ranges fin' (D := sumLetter hsep sums U lt) hk0 hdims.letterLe m
    refine (length_sharpList_le _ E.normal bs _ [true, false] Finset.univ.toList (lidxOf bs hbs) hBk hNb).trans ?_
    have hs : (stGens fin' (sumLetterPair hsep sums U lt).r (sumLetterPair hsep sums U lt).s m).length ≤
        symCountP n m := by
      simp only [stGens, List.length_append, cupsList, List.length_cons, List.length_nil]
      unfold symCountP
      have := Nat.mul_le_mul_right (∑ j ∈ Finset.range (m + 1), (2 * dEx n) ^ j) hk
      omega
    set L := (Finset.univ : Finset (Finset Γ × Bool)).toList.length
    have h1 : (L + 1) * (L * cmpTermsP n) ≤ (nRem n + 1) * (nRem n * cmpTermsP n) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ hl)
    have h2 : (L + 1) * ((L + 1) * dRem n ^ 2) ≤ (nRem n + 1) * ((nRem n + 1) * dRem n ^ 2) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
    have h3 : 2 * L ≤ 2 * nRem n := by omega
    unfold genCountP
    simp only [List.length_cons, List.length_nil]
    omega

end GenAll

end SymPlGH.Paper.PrintedRows
