module

public import SymPlGH.Decision.Bounded.PairSum
public import SymPlGH.Decision.Bounded.DetArith

/-!
# The bounded sharp data at a sum of corners (Section 44)

Lemma 43.8 (the bound on the generators in the presence of wrapping) with Section 44 (the pair theorem used
over the resulting sum of corners), at the alphabet of the sum of the corners of a separated family of unit projections:
the central letters `sumLetters`, their exchanged cups, the remainders `sumRem`, their duals `sumDualRem`, and the
normal forms of the orthogonal sums over the corners of the decompositions of the corners.

The stable interval of Lemma 43.8 is taken once for the whole sum: the readings are the jointly faithful ordinary
readings of the corners of the simple units of the unit (`exists_jointRead`, at most `k² + 1` of them), so the
polynomials of Lemma 43.8 live in `2 (k² + 1) p₀²` real coordinates and the tree height is computed there. The
length function `sumGl n D c` covers `2m + 2e + 4` and the total symmetric suffix length `2 + (e + 2) D (m + c)` of
the memberships, `e = pE n`, for any word-length function `D`; the stable length is at most `sumM n p k D c`
(`sumGl`, `sumA` and `sumM` are integers of `DetArith`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Bounded

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Fibres
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Algorithm.Language SymPlGH.Tensor.Symmetry
open SymPlGH.Decision.Spaces.Pair.PairSetup (blockBound)

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v

/-! ### The integers -/

/-- The bound `sumGl` dominates `2m + 2 pE n + 4`. -/
theorem le_sumGl (n : ℕ) (D : ℕ → ℕ) (c m : ℕ) : 2 * m + 2 * pE n + 4 ≤ sumGl n D c m := by
  unfold sumGl; omega

/-! ### The sharp data -/

/-- **The bounded sharp data at a sum of corners** (Lemma 43.8 and Section 44): at the alphabet of
the sum, decompositions
of the products of the remainders with the letters into normal words with at most `blockBound (n + k)` blocks on
words of at most `pE (n + k) + 1` leaves, a stable length `m ≤ sumM`, maps `b` on canonical words of at most `m`
letters with at most `pNb` of them for each pair of remainders, the append checks, all maps in the spaces of
Lemma 43.2 at total symmetric suffix length at most `sumGl (n + k) D c m`, the cups and states in their symmetric
spaces, and normal words of the blocks of at most `pE (n + k)` letters. -/
theorem exists_sumSharp {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C)
    {ι : Type} [Fintype ι] (o : ι → (𝟙_ C ⟶ 𝟙_ C)) [∀ κ, Fact (UnitProj d (o κ))] (hsep : CornerSep o)
    [Fact (UnitProj d (oSum o))] (rows : ∀ X : C, d.toComplexDagger.RowState X)
    (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
    (sums : HasOrthSums d)
    {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor (symDagger d (oSum o)) F)
    {Λ : Type} {Zl : Λ → TargetRanges d}
    (hZ : ∀ κ l, lact (unitK d (o κ)) (Zl l) = ract (unitK d (o κ)) (Zl l))
    (U : ∀ κ, PairSetup (Corner.dagger (d := d) (o := o κ)) (fun l => cmp (o κ) (Zl l)))
    {Γ : Type} [Fintype Γ] [LinearOrder Γ] (lt : Γ → Λ)
    (Pc : Γ → TargetRanges d) (hPD : PairData (DaggerKaroubi.monoidalDagger d) Pc (fun p => Zl (lt p)))
    (selfDual : ∀ p, ExactPairing (Pc p) (Pc p)) {n p k : ℕ}
    (hn : Fintype.card Γ ≤ n) (hk : F.k ≤ k) (hι : Fintype.card ι ≤ k)
    (hw : ∀ κ (w : List Γ), Fintype.card (G.obj (cornerS o hsep κ (cmp (o κ) (listObj Pc w)))).bim.ι ≤
      p ^ w.length * k)
    (hz : ∀ κ l, Fintype.card (G.obj (cornerS o hsep κ (cmp (o κ) (Zl l)))).bim.ι ≤ p ^ 3)
    (D : ℕ → ℕ) (c : ℕ) :
    ∃ (E : Decompositions (Finset Γ × Bool) Bool (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt))
      (m : ℕ) (bs : RemainderMaps (Finset Γ × Bool) Bool (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt)),
      E.Isometric (DaggerKaroubi.monoidalDagger (symDagger d (oSum o))) ∧
      (∀ i l, (E.blocks i l).length ≤ blockBound (n + k)) ∧
      (∀ i l, ∀ x ∈ E.blocks i l, nlv x.2.1 ≤ pE (n + k) + 1) ∧
      m ≤ sumM (n + k) (k * (p ^ 3 + 1)) k D c ∧
      (∀ i j, Finite (bs.idx i j)) ∧
      (∀ i j, Nat.card (bs.idx i j) ≤ pNb (n + k) (k * (p ^ 3 + 1)) k) ∧
      (∀ i j (x : bs.idx i j), ∃ l : List Bool, bs.word x = canonL l ∧ l.length ≤ m) ∧
      AppendChecks (stSpaces (d := DaggerKaroubi.monoidalDagger (symDagger d (oSum o)))
          (range_finiteDimensional (symDagger d (oSum o)).toComplexDagger (sym_finiteDimensional fin))
          (sumLetterPair hsep sums U lt).r (sumLetterPair hsep sums U lt).s m) bs
        (centralPassages (sumRem hsep sums U lt Pc) (sumLetters hsep sums U lt)) E
        (listGens (stGens (range_finiteDimensional (symDagger d (oSum o)).toComplexDagger (sym_finiteDimensional fin))
          (sumLetterPair hsep sums U lt).r (sumLetterPair hsep sums U lt).s m)) ∧
      (∀ i U' j V, Fibres.wlen U' + Fibres.wlen V ≤ sumGl (n + k) D c m →
        H (stSpaces (d := DaggerKaroubi.monoidalDagger (symDagger d (oSum o)))
          (range_finiteDimensional (symDagger d (oSum o)).toComplexDagger (sym_finiteDimensional fin))
          (sumLetterPair hsep sums U lt).r (sumLetterPair hsep sums U lt).s m) bs i U' j V = ⊤) ∧
      (∀ g ∈ stGens (range_finiteDimensional (symDagger d (oSum o)).toComplexDagger (sym_finiteDimensional fin))
          (sumLetterPair hsep sums U lt).r (sumLetterPair hsep sums U lt).s m,
        g.2.2 ∈ (stSpaces (d := DaggerKaroubi.monoidalDagger (symDagger d (oSum o)))
          (range_finiteDimensional (symDagger d (oSum o)).toComplexDagger (sym_finiteDimensional fin))
          (sumLetterPair hsep sums U lt).r (sumLetterPair hsep sums U lt).s m).S g.1 g.2.1) ∧
      ∀ i l, ∀ x ∈ E.blocks i l, Fibres.wlen x.2.1 ≤ pE (n + k) := by
  classical
  -- the decompositions of the corners (Section 44)
  have hE := fun κ => (U κ).exists_decompositionsLO lt (corner_has_orth_sums sums) Pc (hZ κ) hPD
  choose E hEi hEw hEn using hE
  have hEw' : ∀ κ i l, ∀ x ∈ (E κ).blocks i l, wlen x.2.1 ≤ 2 * (n + k) + 2 :=
    fun κ i l x hx => (hEw κ i l x hx).trans (by omega)
  have hEn' : ∀ i l, ((sumBlockDecomp hsep sums U lt Pc E).blocks i l).length ≤ blockBound (n + k) := fun i l =>
    (sumBlockDecomp_length E (fun κ i l => hEn κ i l) i l).trans ((Nat.mul_le_mul hι (blockBound_mono hn)).trans
      (mul_blockBound_le n k))
  set E₀ := sumBlockDecomp hsep sums U lt Pc E with hE₀
  have hE₀i := sumBlockDecomp_isometric (hsep := hsep) (sums := sums) (U := U) (lt := lt) (Pc := Pc) hEi
  have hE₀w := sumBlockDecomp_wlen (hsep := hsep) (sums := sums) (U := U) (lt := lt) (Pc := Pc) hEw'
  -- the sizes at the sum (Theorem 43.9)
  set fin' := range_finiteDimensional (symDagger d (oSum o)).toComplexDagger (sym_finiteDimensional fin)
  have rows' : ∀ X : TargetRanges (symDagger d (oSum o)),
      (DaggerKaroubi.monoidalDagger (symDagger d (oSum o))).toComplexDagger.RowState X :=
    fun X => rangeRowState X (symRowState rows X.obj.X)
  have hD := card_sumLetter_le hsep G sums U lt hn hι hz
  have hR := card_sumRem_le hsep G sums U lt Pc hn hk hι hw hz
  have hdR := card_sumDualRem_le hsep G sums U lt Pc selfDual hn hk hι hw hz
  have hunitk : Fintype.card (G.ranges.obj (𝟙_ (TargetRanges (symDagger d (oSum o))))).bim.ι ≤ k :=
    (card_unit_ranges G).le.trans hk
  -- the jointly faithful ordinary readings (Lemma 43.1)
  obtain ⟨J, hJ⟩ := exists_jointRead (sumLetters hsep sums U lt) rows' fin' (sumLetter_conjugateCups hsep sums U lt)
    (sumLetterPair_exchanged hsep sums U lt) (p := pP0 (n + k) (k * (p ^ 3 + 1)) k)
    (finrank_states_le_pos G.ranges (sumLetter hsep sums U lt) hD hunitk)
  have hJk : J.a ≤ k * k + 1 := hJ.trans ((finrank_unit_le G.ranges hunitk).trans (Nat.le_succ _))
  -- the decomposition blocks
  have hEl : ∀ i l, ∀ x ∈ E₀.normal.blocks i l, wlen x.2.1 ≤ pE (n + k) := fun i l x hx => by
    obtain ⟨y, hy, -, e⟩ := Decompositions.wlen_normal hx
    rw [e]; have := hE₀w i l y hy; unfold pE; omega
  have hEw : ∀ i l, ∀ x ∈ E₀.normal.blocks i l, nlv x.2.1 + 1 ≤ pE (n + k) + 2 := fun i l x hx => by
    obtain ⟨y, hy, e, -⟩ := Decompositions.wlen_normal hx
    rw [e]; have := nlv_canonL (wlistL y.2.1); rw [length_wlistL] at this
    have := hE₀w i l y hy; unfold pE; omega
  have hEn : ∀ i l, (E₀.normal.blocks i l).length ≤ blockBound (n + k) := fun i l => by
    rw [Decompositions.length_normal]; exact hEn' i l
  -- the bounded sharp data (Lemma 43.8)
  obtain ⟨a, ha, bs, hbs, hbn, hcan, -, hA, hsg, hH⟩ :=
    exists_boundedSharpData_card SymPlGH.Tensor.Symmetry.fixedTensorsStatement rows' fin'
      (sumLetters hsep sums U lt) J
      (K := 2 * (k * k + 1) * pP0 (n + k) (k * (p ^ 3 + 1)) k * pP0 (n + k) (k * (p ^ 3 + 1)) k) (units_mul_le hJk)
      (sumDualRem hsep sums U lt Pc selfDual) (sumPairRem hsep sums U lt Pc selfDual) dualD
      (sumPairW hsep sums U lt) wlen_dualD E₀.normal (Decompositions.normal_isometric hE₀i) hEl
      (sumGl (n + k) D c) (le_sumGl (n + k) D c)
  -- the bounds on the index and the length
  have hEnd : ∀ i j, Module.finrank ℂ (sumDualRem hsep sums U lt Pc selfDual i ⊗ rem (sumRem hsep sums U lt Pc) j ⟶
      sumDualRem hsep sums U lt Pc selfDual i ⊗ rem (sumRem hsep sums U lt Pc) j) ≤
        pNb (n + k) (k * (p ^ 3 + 1)) k := fun i j => by
    have h1 := card_tensor_obj_le G.ranges (sumDualRem hsep sums U lt Pc selfDual i) (rem (sumRem hsep sums U lt Pc) j)
    have h2 : Fintype.card (G.ranges.obj (sumDualRem hsep sums U lt Pc selfDual i ⊗
        rem (sumRem hsep sums U lt Pc) j)).bim.ι ≤ pRm (n + k) (k * (p ^ 3 + 1)) k * pRm (n + k) (k * (p ^ 3 + 1)) k :=
      h1.trans (Nat.mul_le_mul (hdR i) (hR j))
    refine (finrank_hom_le G.ranges _ _).trans ?_
    unfold pNb; rw [pow_two]; exact Nat.mul_le_mul h2 h2
  have hrQ : (∑ t : Option (Finset Γ × Bool) × Option (Finset Γ × Bool),
      Module.finrank ℂ (sumDualRem hsep sums U lt Pc selfDual t.1 ⊗ rem (sumRem hsep sums U lt Pc) t.2 ⟶
        sumDualRem hsep sums U lt Pc selfDual t.1 ⊗ rem (sumRem hsep sums U lt Pc) t.2)) ≤
          pRQ (n + k) (k * (p ^ 3 + 1)) k := by
    refine (Finset.sum_le_card_nsmul _ _ (pNb (n + k) (k * (p ^ 3 + 1)) k) fun t _ => hEnd t.1 t.2).trans ?_
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_option, smul_eq_mul]
    have hcard : Fintype.card (Finset Γ × Bool) + 2 ≤ pNl (n + k) := by
      rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_bool]
      unfold pNl
      have : 2 ^ Fintype.card Γ ≤ 2 ^ (n + k) := Nat.pow_le_pow_right (by omega) (by omega)
      rw [pow_succ]; omega
    unfold pRQ
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
  have ha' : a ≤ sumA (n + k) (k * (p ^ 3 + 1)) k D c := ha.trans (Nat.add_le_add hrQ (treeHeight_mono fun j =>
    sharpSeq_mono _ (by omega)))
  refine ⟨E₀.normal, sharpSeq (sumGl (n + k) D c) a, bs, Decompositions.normal_isometric hE₀i, hEn,
    fun i l x hx => by have := hEw i l x hx; omega, sharpSeq_mono _ ha', hbs,
    fun i j => (hbn i j).trans (hEnd i j), hcan, hA, hH, hsg, hEl⟩

end SymPlGH.Decision.Bounded
