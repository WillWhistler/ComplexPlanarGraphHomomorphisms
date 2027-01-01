module

public import SymPlGH.Decision.Bounded.SumGenAll

/-!
# The generators at a sum of corners carry the comparisons of one corner

The comparisons of the remainders of one corner have words of at most `2|Γ| + 2` letters
(`PairSetup.exists_decompositionsLO`), and the orthogonal sum over the corners keeps the words of the blocks
(`sumBlockDecomp_wlen`): only the number of blocks grows with the number `k` of corners. So the blocks of the sharp data
at the sum have words of at most `pE n + 1` leaves, for at most `n` chains, with no dependence on `k`.

* `exists_sumSharp_short`: the bounded sharp data at a sum of corners, with blocks on words of at most `pE n + 1`
  leaves and every other bound unchanged;
* `exists_sumGenAll_short`: **bounded expressions of all maps of bounded length at a sum of corners**, for any offset
  `c ≥ pE n + 4`: the generators have at most `m + c` leaves each, with the expression size, the stable length and the
  number of generators bounded as before. At `c = 2n + 6` and `n = 2n'` this is `m + 4n' + 6 ≤ m + 2 n_cmp + 6`
  with `n_cmp = 2n' + 2`, the generators of the conjugation row of Step 5 of the proof of Theorem 44.4.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Bounded

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Fibres
open SymPlGH.Decision.Spaces.Graded SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Compile
open SymPlGH.Decision.Compile.Bal SymPlGH.Tensor.Symmetry SymPlGH.Algorithm.Language
open SymPlGH.Decision.Spaces.Pair.PairSetup (blockBound)

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v

theorem pE_le_pE_add (n k : ℕ) : pE n ≤ pE (n + k) := by unfold pE; omega

/-- **The bounded sharp data at a sum of corners, with the comparisons of one corner**: `exists_sumSharp`, where the
blocks of the decompositions have words of at most `pE n + 1` leaves for at most `n` chains, whatever the number `k`
of corners; the number of blocks, the stable length, the maps `b`, the append checks and the spaces (2) are those of
`exists_sumSharp`. -/

theorem exists_sumSharp_short {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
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
      (∀ i l, ∀ x ∈ E.blocks i l, nlv x.2.1 ≤ pE n + 1) ∧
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
  have hEw' : ∀ κ i l, ∀ x ∈ (E κ).blocks i l, wlen x.2.1 ≤ 2 * n + 2 :=
    fun κ i l x hx => (hEw κ i l x hx).trans (by omega)
  have hEn' : ∀ i l, ((sumBlockDecomp hsep sums U lt Pc E).blocks i l).length ≤ blockBound (n + k) := fun i l =>
    (sumBlockDecomp_length E (fun κ i l => hEn κ i l) i l).trans ((Nat.mul_le_mul hι (blockBound_mono hn)).trans
      (mul_blockBound_le n k))
  set E₀ := sumBlockDecomp hsep sums U lt Pc E with hE₀
  have hE₀i := sumBlockDecomp_isometric (hsep := hsep) (sums := sums) (U := U) (lt := lt) (Pc := Pc) hEi
  have hE₀w := sumBlockDecomp_wlen (hsep := hsep) (sums := sums) (U := U) (lt := lt) (Pc := Pc) hEw'
  -- the sizes at the sum (Lemma 43.6)
  set fin' := range_finiteDimensional (symDagger d (oSum o)).toComplexDagger (sym_finiteDimensional fin)
  have rows' : ∀ X : TargetRanges (symDagger d (oSum o)),
      (DaggerKaroubi.monoidalDagger (symDagger d (oSum o))).toComplexDagger.RowState X :=
    fun X => rangeRowState X (symRowState rows X.obj.X)
  have hD := card_sumLetter_le hsep G sums U lt hn hι hz
  have hR := card_sumRem_le hsep G sums U lt Pc hn hk hι hw hz
  have hdR := card_sumDualRem_le hsep G sums U lt Pc selfDual hn hk hι hw hz
  have hunitk : Fintype.card (G.ranges.obj (𝟙_ (TargetRanges (symDagger d (oSum o))))).bim.ι ≤ k :=
    (card_unit_ranges G).le.trans hk
  -- the jointly faithful ordinary readings (Lemma 43.8)
  obtain ⟨J, hJ⟩ := exists_jointRead (sumLetters hsep sums U lt) rows' fin' (sumLetter_conjugateCups hsep sums U lt)
    (sumLetterPair_exchanged hsep sums U lt) (p := pP0 (n + k) (k * (p ^ 3 + 1)) k)
    (finrank_states_le_pos G.ranges (sumLetter hsep sums U lt) hD hunitk)
  have hJk : J.a ≤ k * k + 1 := hJ.trans ((finrank_unit_le G.ranges hunitk).trans (Nat.le_succ _))
  -- the decomposition blocks
  have hEl : ∀ i l, ∀ x ∈ E₀.normal.blocks i l, wlen x.2.1 ≤ pE n := fun i l x hx => by
    obtain ⟨y, hy, -, e⟩ := Decompositions.wlen_normal hx
    rw [e]; have := hE₀w i l y hy; unfold pE; omega
  have hEw : ∀ i l, ∀ x ∈ E₀.normal.blocks i l, nlv x.2.1 + 1 ≤ pE n + 2 := fun i l x hx => by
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
      (sumPairW hsep sums U lt) wlen_dualD E₀.normal (Decompositions.normal_isometric hE₀i)
      (fun i l x hx => (hEl i l x hx).trans (pE_le_pE_add n k))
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
    fun i j => (hbn i j).trans (hEnd i j), hcan, hA, hH, hsg,
    fun i l x hx => (hEl i l x hx).trans (pE_le_pE_add n k)⟩


/-- **Every map of bounded length at a sum of corners has a bounded expression in a listed family of generators,
whose generators carry the comparisons of one corner**: `exists_sumGenAll` for any offset `c ≥ pE n + 4`, with at most
`n` chains, whatever the number `k` of corners. The generators have at most `m + c` leaves each: the blocks at most
`pE n + 4`, the maps `b` and the states at most `m + 3`, the passages and the cups at most `4`. The stable length, the
expression size and the number of generators are bounded as in `exists_sumGenAll`. -/
theorem exists_sumGenAll_short {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C)
    {ι : Type} [Fintype ι] (o : ι → (𝟙_ C ⟶ 𝟙_ C)) [∀ κ, Fact (UnitProj d (o κ))] (hsep : CornerSep o)
    [Fact (UnitProj d (oSum o))] (rows : ∀ X : C, d.toComplexDagger.RowState X)
    (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)) (sums : HasOrthSums d)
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
    (D : ℕ → ℕ) {c : ℕ} (hc : pE n + 4 ≤ c) :
    ∃ (m : ℕ) (Gs : List (Σ X Y : Word (Bool ⊕ (Finset Γ × Bool)),
        real (gl (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt)) X ⟶
          real (gl (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt)) Y)),
      m ≤ sumM (n + k) (k * (p ^ 3 + 1)) k D c ∧
      GenAll (DaggerKaroubi.monoidalDagger (symDagger d (oSum o))) (sumRem hsep sums U lt Pc)
        (sumLetter hsep sums U lt)
        (fun X Y => {f | (⟨X, Y, f⟩ : Σ X Y : Word (Bool ⊕ (Finset Γ × Bool)),
          real (gl (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt)) X ⟶
            real (gl (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt)) Y) ∈ Gs})
        (sharpBound (blockBound (n + k)) (pE (n + k) + 1) (D (m + c))
          (pairN k (max (pDl (n + k) (k * (p ^ 3 + 1))) (pRm (n + k) (k * (p ^ 3 + 1)) k))
            (2 + (pE (n + k) + 1 + 1) * D (m + c)))
          (symEsU (pP0 (n + k) (k * (p ^ 3 + 1)) k) m (3 + (pE (n + k) + 1 + 1) * D (m + c) + (m + 1))))
        (D (m + c)) ∧
      (∀ g ∈ Gs, wleaves g.1 + wleaves g.2.1 ≤ m + c) ∧
      Gs.length ≤ 6 + 2 * pNl n + pNl n * (pNl n * blockBound (n + k)) +
        pNl n * (pNl n * pNb (n + k) (k * (p ^ 3 + 1)) k) +
        (k * k + 1) * (2 ^ (m + 1) * pP0 (n + k) (k * (p ^ 3 + 1)) k ^ m) ∧
      SumSharpAt d o hsep fin sums U lt Pc n p k m (sumGl (n + k) D c m) Gs := by
  classical
  -- the bounded sharp data at the sum (Lemma 43.8), at the length function fixed before `m`
  obtain ⟨E, m, bs, hEi, hEn, hEl, hm, hfin, hbn, hcan, hA, hH, hsg, hEw⟩ :=
    exists_sumSharp_short d o hsep rows fin sums G hZ U lt Pc hPD selfDual hn hk hι hw hz D c
  have hEs : ∀ i l, ∀ x ∈ E.blocks i l, wleaves x.2.1 ≤ pE n + 1 := fun i l x hx => by
    rw [← nlv_eq_wleaves]; exact hEl i l x hx
  have hEl' : ∀ i l, ∀ x ∈ E.blocks i l, wleaves x.2.1 ≤ pE (n + k) + 1 := fun i l x hx =>
    (hEs i l x hx).trans (Nat.add_le_add_right (pE_le_pE_add n k) 1)
  have hbw : ∀ i j (x : bs.idx i j), wleaves (bs.word x) ≤ m + 1 := fun i j x => by
    obtain ⟨l, e, hl⟩ := hcan i j x
    rw [e]; exact (wleaves_canonL_le l).trans (by omega)
  -- the sizes at the sum (Lemma 43.6)
  have rows' : ∀ X : TargetRanges (symDagger d (oSum o)),
      (DaggerKaroubi.monoidalDagger (symDagger d (oSum o))).toComplexDagger.RowState X :=
    fun X => rangeRowState X (symRowState rows X.obj.X)
  have hD := card_sumLetter_le hsep G sums U lt hn hι hz
  have hR := card_sumRem_le hsep G sums U lt Pc hn hk hι hw hz
  have hunitk : Fintype.card (G.ranges.obj (𝟙_ (TargetRanges (symDagger d (oSum o))))).bim.ι ≤ k :=
    (card_unit_ranges G).le.trans hk
  have hc' : ∀ a, Fintype.card (G.ranges.obj (sumLetter hsep sums U lt a)).bim.ι ≤
      max k (max (pDl (n + k) (k * (p ^ 3 + 1))) (pRm (n + k) (k * (p ^ 3 + 1)) k)) :=
    fun a => (hD a).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hR' : ∀ i, Fintype.card (G.ranges.obj (rem (sumRem hsep sums U lt Pc) i)).bim.ι ≤
      max k (max (pDl (n + k) (k * (p ^ 3 + 1))) (pRm (n + k) (k * (p ^ 3 + 1)) k)) :=
    fun i => (hR i).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hN := finrank_normal_le G.ranges (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt)
    (L₀ := 2 + (pE (n + k) + 1 + 1) * D (m + c)) hc' hk hR'
  -- every map of bounded length (Lemma 43.7)
  have hall := genAll_sharpData_units (Z := sumLetters hsep sums U lt) rows'
    (range_finiteDimensional (symDagger d (oSum o)).toComplexDagger (sym_finiteDimensional fin))
    (sumLetter_conjugateCups hsep sums U lt) (sumLetterPair_exchanged hsep sums U lt)
    (p₀ := pP0 (n + k) (k * (p ^ 3 + 1)) k)
    (finrank_states_le_pos G.ranges (sumLetter hsep sums U lt) hD hunitk)
    (lκ := Finset.univ.toList) (fun l => Finset.mem_toList.2 (Finset.mem_univ l))
    (fun _ _ x => mem_lidxOf bs hfin x) hcan hA hEn hEl' (d₀ := D (m + c))
    (fun i U' j V h => hH i U' j V (h.trans (two_add_le_sumGl (n + k) D c m)))
    (N := pairN k (max (pDl (n + k) (k * (p ^ 3 + 1))) (pRm (n + k) (k * (p ^ 3 + 1)) k))
      (2 + (pE (n + k) + 1 + 1) * D (m + c))) hN
  refine ⟨m, sharpList (centralPassages (sumRem hsep sums U lt Pc) (sumLetters hsep sums U lt)) E bs
    (stGens (range_finiteDimensional (symDagger d (oSum o)).toComplexDagger (sym_finiteDimensional fin))
      (sumLetterPair hsep sums U lt).r (sumLetterPair hsep sums U lt).s m) [true, false] Finset.univ.toList
    (lidxOf bs hfin), hm, hall, ?_, ?_,
    ⟨E, bs, hfin, hEn, hEw,
      fun i l x hx => (hEl i l x hx).trans (Nat.add_le_add_right (pE_le_pE_add n k) 1),
      hbn, hcan, hA, hsg, hH, rfl⟩⟩
  -- the leaves of the generators (Lemma 43.7: passages `4`, blocks `e + 3`, maps `b` `m + 3`, states `m + 3`)
  · intro g hg
    refine (sharpList_leaves hEs hbw (stGens_leaves _ _ _ m) g hg).trans
      (max_le (by omega) (max_le (by omega) (max_le (by omega) (by omega))))
  -- the number of generators
  · have hl : (Finset.univ : Finset (Finset Γ × Bool)).toList.length + 2 ≤ pNl n := by
      rw [Finset.length_toList, Finset.card_univ, Fintype.card_prod, Fintype.card_finset, Fintype.card_bool]
      unfold pNl
      have : 2 ^ Fintype.card Γ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
      rw [pow_succ]; omega
    have hst := length_statesList_le
      (range_finiteDimensional (symDagger d (oSum o)).toComplexDagger (sym_finiteDimensional fin))
      (D := sumLetter hsep sums U lt) (q := k * k + 1) (p₀ := pP0 (n + k) (k * (p ^ 3 + 1)) k) (le_max_left _ _)
      (fun V => finrank_states_le_units G.ranges (sumLetter hsep sums U lt) hD hunitk V) m
    refine (length_sharpList_le _ E bs _ [true, false] Finset.univ.toList (lidxOf bs hfin) hEn
      (Nb := pNb (n + k) (k * (p ^ 3 + 1)) k) fun i j => (length_lidxOf bs hfin i j).le.trans (hbn i j)).trans ?_
    set L := (Finset.univ : Finset (Finset Γ × Bool)).toList.length with hL
    have h1 : (L + 1) * (L * blockBound (n + k)) ≤ pNl n * (pNl n * blockBound (n + k)) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
    have h2 : (L + 1) * ((L + 1) * pNb (n + k) (k * (p ^ 3 + 1)) k) ≤
        pNl n * (pNl n * pNb (n + k) (k * (p ^ 3 + 1)) k) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
    simp only [stGens, List.length_append, cupsList, List.length_cons, List.length_nil]
    omega

end SymPlGH.Decision.Bounded
