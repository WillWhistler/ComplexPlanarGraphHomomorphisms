module

public import SymPlGH.Paper.Section44SumGenAll
public import SymPlGH.Paper.OddMomentShapesPair
public import SymPlGH.Paper.Section44ShapeTargets
public import SymPlGH.Paper.Section44WithinVB1CutHeader

/-!
# The shape of the sum of the corners within the printed rows (Theorem 44.4, Steps 1, 2 and 5)

At the sum of the corners, with the summed comparisons, the sharp data at a stable index
`ia ≤ printedIdx n ℓ` for the function `G` of row 25, and generators of the whole category of at
most `memWires n ℓ (len_ia)` wires, the skeleton of the bounded shape is within the printed rows on
the plain calculus (`shape_core_printed`): rows 13a (`ν_num`), 15 (`2^{2n′+1}` remainders of
dimension at most `n_P^{2n′} n_Z`), 16 (the exchangeable wire of dimension at most
`ν_num + n_Z + n_Z²`, comparisons on at most `n_cmp` exchangeable wires), (VB3) (`2^{2n′}` standard
strings), 26 (at most `n′_rk` listed maps; the strings of the listed maps and further tensors of
length at most `len_{n_rk + β}`) and (VB4). These rows only read the letters, the remainders, the
comparisons, the listed maps and the further tensors, so they hold at every completion
(`PrintedRowsS.extend_fillUniv`).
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

/-- **The printed rows on the plain calculus hold at every completion** of a shape. -/
theorem PrintedRowsS.extend_fillUniv {n ℓ : ℕ} {s : Shape} (h : PrintedRowsS n ℓ s) (tl : List DSlot)
    (extra : List (List MTok × List MTok)) : PrintedRowsS n ℓ (s.extend tl extra).fillUniv where
  kdim_le := h.kdim_le
  nrem_le := h.nrem_le
  remDim_le := h.remDim_le
  nsym_le := h.nsym_le
  exDim_le := h.exDim_le
  cmp_le := h.cmp_le
  cmpTerms_le := h.cmpTerms_le
  listed_le := h.listed_le
  listedLen_le := h.listedLen_le
  furtherLen_le := h.furtherLen_le
  further_le := h.further_le

universe u v

section Dims

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
  {κ : Type} [Fintype κ] (R : κ → C) (D : Bool → C) (z : C)

theorem bimDims_getD_letter (b : Bool) :
    (bimDims G R D z).getD (if b then 1 else 0) 0 = Fintype.card (G.obj (D b)).bim.ι := by
  have hg : (if b then 1 else 0) < 2 + Fintype.card κ := by split <;> omega
  have e : (bimDims G R D z).getD (if b then 1 else 0) 0 =
      Fintype.card (G.obj (numW R D z (if b then 1 else 0))).bim.ι := by
    simp [bimDims, List.getD_eq_getElem?_getD, hg]
  rw [e]
  cases b <;> rfl

end Dims

/-- The generators of the symmetric spaces are maps between canonical words. -/
theorem canon_stGens {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : Bool → C}
    (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)) {r : 𝟙_ C ⟶ D false ⊗ D true}
    {s : 𝟙_ C ⟶ D true ⊗ D false} {m : ℕ} {g : Σ U V : Word Bool, real D U ⟶ real D V}
    (hg : g ∈ stGens fin r s m) : (∃ l, g.1 = canonL l) ∧ ∃ l, g.2.1 = canonL l := by
  rcases List.mem_append.1 hg with hg | hg
  · simp only [cupsList, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact ⟨⟨[], rfl⟩, ⟨[false, true], rfl⟩⟩
    · exact ⟨⟨[], rfl⟩, ⟨[true, false], rfl⟩⟩
  · simp only [statesList, List.mem_flatMap, List.mem_ofFn] at hg
    obtain ⟨l, -, i, rfl⟩ := hg
    exact ⟨⟨[], rfl⟩, ⟨l, rfl⟩⟩

theorem wlen_sum_stGens_le {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : Bool → C}
    (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)) {r : 𝟙_ C ⟶ D false ⊗ D true}
    {s : 𝟙_ C ⟶ D true ⊗ D false} {m : ℕ} {g : Σ U V : Word Bool, real D U ⟶ real D V}
    (hg : g ∈ stGens fin r s m) : wlen g.1 + wlen g.2.1 ≤ max 2 m := by
  rcases List.mem_append.1 hg with hg | hg
  · simp only [cupsList, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> exact le_max_of_le_left (by simp [Fibres.wlen])
  · simp only [statesList, List.mem_flatMap, List.mem_ofFn] at hg
    obtain ⟨l, hl, i, rfl⟩ := hg
    simp only [Fibres.wlen, zero_add]
    rw [wlen_canonL]
    exact (length_le_of_mem_boolLists m hl).trans (le_max_right _ _)

/-- The queries `allQ` have no lists of coefficients. -/
theorem allQ_nil {N D : ℕ} {e : List ℕ × List ℕ × List (List ℕ)} (he : e ∈ allQ N D) : e.2.2 = [] := by
  unfold allQ at he
  obtain ⟨U, -, he⟩ := List.mem_flatMap.1 he
  obtain ⟨V, -, rfl⟩ := List.mem_map.1 he
  rfl

/-- **The plain wires `l_fix` and `l_cj` are below the length of row 26**: both are at most `G(6)` (row 25), and
`len_1 = 2 (G(6) + 6)`. -/
theorem lFix_lCj_le_lenListed (n ℓ : ℕ) : max (lFix n ℓ) (lCj n ℓ) ≤ lenListed n ℓ := by
  have h1 : 1 ≤ nRk n + treeBeta n ℓ := by have := one_le_treeBeta n ℓ; omega
  have h2 : lenSeq n ℓ 1 ≤ lenListed n ℓ := sharpSeq_mono (gFun n ℓ) h1
  have h3 : lenSeq n ℓ 1 = 2 * (gFun n ℓ 6 + 6) := rfl
  have hc : 1 ≤ nCmp n := by unfold nCmp; omega
  set M := max (lFix n ℓ) (lCj n ℓ * (6 + 2 * nCmp n + 6)) with hM
  have hg : gFun n ℓ 6 = 4 * (6 + nCmp n + 1) + nCmp n * M + 2 * 6 := rfl
  have hM1 : M ≤ nCmp n * M := Nat.le_mul_of_pos_left M hc
  have hj : lCj n ℓ ≤ lCj n ℓ * (6 + 2 * nCmp n + 6) := Nat.le_mul_of_pos_right _ (by omega)
  have hF : lFix n ℓ ≤ M := le_max_left _ _
  have hJ : lCj n ℓ * (6 + 2 * nCmp n + 6) ≤ M := le_max_right _ _
  exact max_le (by omega) (by omega)

/-- **The memberships of length row 22 are within the queries of the printed skeleton**: the membership length
`max {l_fix, l_cj (len_{n_rk + β} + 2 n_cmp + 6)}` and the skeleton bound `B₀` satisfy `dM + B₀ + 1 ≤ hLeaves B₀`. -/
theorem memWires_add_le_hLeaves (n ℓ dG cnt : ℕ) :
    memWires n ℓ (lenListed n ℓ) + skelB0P n ℓ dG cnt + 1 ≤ hLeaves (skelB0P n ℓ dG cnt) := by
  have hB : lenListed n ℓ + 2 * nCmp n + 6 ≤ skelB0P n ℓ dG cnt := by
    unfold skelB0P leavesP
    omega
  have hm := lFix_lCj_le_lenListed n ℓ
  have hF : lFix n ℓ ≤ lenListed n ℓ := (le_max_left _ _).trans hm
  have hJ : lCj n ℓ ≤ lenListed n ℓ := (le_max_right _ _).trans hm
  set B := skelB0P n ℓ dG cnt
  have hL : lenListed n ℓ ≤ B := by omega
  have h1 : memWires n ℓ (lenListed n ℓ) ≤ B * B := by
    unfold memWires
    refine max_le ?_ (Nat.mul_le_mul (hJ.trans hL) hB)
    exact (hF.trans hL).trans (Nat.le_mul_self B)
  unfold hLeaves
  nlinarith

section Core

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

/-- **The skeleton of the sum of the corners within the printed rows on the plain calculus**
(Theorem 44.4, Steps 1, 2 and 5): at a stable index `ia ≤ printedIdx n ℓ` for `gFun n ℓ`, declared
slots and generators of the whole category of at most `memWires n ℓ (len_ia)` wires within the
integers `prm`, a skeleton with its facts at the index bound `pairBndPrinted n ℓ`, within
`PrintedRowsS n ℓ`, whose extensions within the budget have size at most `pairNormPrinted n ℓ prm` and
a model in the realized category. -/
theorem shape_core_printed (n ℓ : ℕ) (hn : 0 < n) (hΓ : Fintype.card Γ ≤ 2 * nPrime n)
    (hk0 : 0 < F.k) (hk : F.k ≤ nuNum n)
    (hzS : ∀ b a, ∑ κ, cornerLetterDim hsep G κ (Zl := Zl) (letterIdx κ (U κ) b a) ≤ nP n ^ 2)
    (hwS : ∀ w : List Γ, w.length ≤ Fintype.card Γ → ∑ κ, wc hsep G Pc κ w ≤ nP n ^ (2 * nPrime n))
    {ia : ℕ} (hia : ia ≤ printedIdx n ℓ)
    (prm : PairInts) (hs : List DSlot)
    (Gs : List (Σ X Y : Word (Bool ⊕ (Finset Γ × Bool)),
      real (gl (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt)) X ⟶
        real (gl (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt)) Y))
    (hcov : SharpCover hsep fin sums G U lt Pc selfDual n ℓ ia Gs)
    (hGw : ∀ g ∈ Gs, Fibres.wlen g.1 + Fibres.wlen g.2.1 ≤ memWires n ℓ (lenSeq n ℓ ia))
    (hcw : ∀ g ∈ Gs, (leaves g.1).length + (leaves g.2.1).length ≤ prm.2.2.2.1)
    (hcnt : hs.length + Gs.length ≤ prm.2.2.2.2.1) (hhs : ∀ h ∈ hs, h.Within prm.2.2.2.1 prm.2.2.2.2.2.1) :
    ∃ (s₀ : Shape) (A₀ : ℕ → FM),
      SkelFacts G.ranges (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt) id_zeroRangeOf prm
        (pairBndPrinted n ℓ) hs Gs s₀ A₀ ∧ PrintedRowsS n ℓ s₀ ∧ SkelTables s₀ ∧ CatSharp s₀ ∧
      QueriesUpTo s₀ (memWires n ℓ (lenListed n ℓ)) ∧ SkelCover s₀ A₀ ∧
      (∃ D, s₀.queries = allQ 2 D) ∧ (∀ e ∈ s₀.queries, e.2.2 = []) ∧
      ∀ (tl : List DSlot) (extra : List (List MTok × List MTok)), (∀ h ∈ tl, Boxed h.1 h.2.1 h.2.2.2) →
        tyNorm (.list Prog.slotT) (tl.map DSlot.entry) + tyNorm (.list Prog.extraT) extra ≤ prm.2.2.2.2.2.2 →
        tyNorm Prog.shapeT (s₀.extend tl extra) ≤ pairNormPrinted n ℓ prm ∧
        SkelModel G.ranges (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt) id_zeroRangeOf
          (s₀.extend tl extra).fillUniv (s₀.extendA A₀ tl) := by
  classical
  set fin' := range_finiteDimensional (symDagger d (oSum o)).toComplexDagger (sym_finiteDimensional fin)
  -- the summed comparisons and the sharp data of the generators (Steps 2 and 5)
  obtain ⟨E, bs, hbs, -, hEn, hEw, hE2, hNb', hcan, hbw, hA, hsg, hH, hGs⟩ := hcov
  -- the dimensions (Step 1)
  have hdims := sumDims_of hsep sums G U lt Pc selfDual hn hΓ hk hzS hwS
  have hϱ := SumDims.sum_card_le_nRk hsep sums G U lt Pc selfDual hn hΓ hdims
  have hnc : Fintype.card Γ + 2 ≤ nCmp n := by unfold nCmp; omega
  have hEl : ∀ i l, ∀ x ∈ E.normal.blocks i l, wlen x.2.1 ≤ nCmp n := fun i l x hx => by
    obtain ⟨y, hy, -, e⟩ := Decompositions.wlen_normal hx
    rw [e]; exact (hEw i l y hy).trans hnc
  have hBk : ∀ i l, (E.normal.blocks i l).length ≤ cmpTermsP n := fun i l => by
    rw [Decompositions.length_normal]
    exact (hEn i l).trans (Nat.pow_le_pow_right (by norm_num) hΓ)
  have hEc : CmpCount E.normal (nCmp n) := fun i l => by
    obtain ⟨k₁, k₂, hk⟩ := hE2 i l
    refine ⟨k₁, k₂, fun x hx => ⟨?_, hEl i l x hx⟩⟩
    obtain ⟨y, hy, e1, -⟩ := Decompositions.mem_normal hx
    rw [e1]; exact hk y hy
  set m := lenSeq n ℓ ia with hm
  have hmL : m ≤ lenListed n ℓ := lenSeq_le_lenListed hia
  have hm6 : 6 ≤ m := sharpSeq_mono (gFun n ℓ) (Nat.zero_le ia)
  have hNb : ∀ i j, Nat.card (bs.idx i j) ≤ nRk n := fun i j =>
    (hNb' i j).trans ((Finset.single_le_sum (f := fun t : Option (Finset Γ × Bool) × Option (Finset Γ × Bool) =>
      Fintype.card (G.ranges.obj (sumDualRem hsep sums U lt Pc selfDual t.1 ⊗ rem (sumRem hsep sums U lt Pc) t.2)).bim.ι)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (i, j))).trans hϱ)
  -- the numbers of the skeleton
  have hzc : Fintype.card (G.ranges.obj (zeroRangeOf (symDagger d (oSum o)))).bim.ι ≤
      nuNum n :=
    (card_ranges_le G (zeroRangeOf _)).trans ((card_unit_obj G).le.trans (by
      change Fintype.card (Fin F.k) ≤ _; rw [Fintype.card_fin]; exact hk))
  have hP1 := nP_pos hn
  have hdE : dEx n ≤ dimP n := by unfold dimP; omega
  have hdR : dRem n ≤ dimP n := by unfold dimP; omega
  have hdk : nuNum n ≤ dimP n := by unfold dimP; omega
  have hdimsB : ∀ x ∈ bimDims G.ranges (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt) (zeroRangeOf _), x ≤ dimP n :=
    bimDims_le G.ranges (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt) (zeroRangeOf _) (fun b => (hdims.letterLe b).trans hdE)
      (fun l => (SumDims.rem_le_dRem hsep sums G U lt Pc selfDual hn hdims (some l)).trans hdR) (hzc.trans hdk)
  have hDm := dimU_le (bimA G.ranges (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt) (zeroRangeOf _)) (bim_hcard G.ranges id_zeroRangeOf) (hk.trans hdk) hdimsB
  have hcardκ : Fintype.card (Finset Γ × Bool) ≤ nRem n := by
    rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_bool]
    unfold nRem
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hΓ)
  have hdl : (bimDims G.ranges (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt) (zeroRangeOf _)).length ≤ pNl (2 * nPrime n) := by
    simp only [bimDims, List.length_map, List.length_range]
    unfold pNl nRem at *
    omega
  have hsgl : (stGens fin' (sumLetterPair hsep sums U lt).r (sumLetterPair hsep sums U lt).s m).length ≤
      symCountP n (lenListed n ℓ) := by
    have h1 := length_statesList_le_pow G.ranges fin' (D := sumLetter hsep sums U lt) hk0 hdims.letterLe m
    have h2 : F.k * ∑ j ∈ Finset.range (m + 1), (2 * dEx n) ^ j ≤
        nuNum n * ∑ j ∈ Finset.range (lenListed n ℓ + 1), (2 * dEx n) ^ j :=
      Nat.mul_le_mul hk (Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (Nat.succ_le_succ hmL)))
    simp only [stGens, List.length_append, cupsList, List.length_cons, List.length_nil]
    unfold symCountP
    omega
  have hbsw : ∀ i j (x : bs.idx i j), nlv (bs.word x) + 1 ≤ leavesP n ℓ prm.2.2.2.1 := fun i j x => by
    obtain ⟨l, e, hl⟩ := hcan i j x
    have h' : m = sharpSeq (gFun n ℓ) ia := rfl
    rw [e]; have := nlv_canonL l; unfold leavesP; omega
  have hEw' : ∀ i l, ∀ x ∈ E.normal.blocks i l, nlv x.2.1 + 1 ≤ leavesP n ℓ prm.2.2.2.1 := fun i l x hx => by
    obtain ⟨y, hy, e, -⟩ := Decompositions.wlen_normal hx
    rw [e]; have := nlv_canonL (wlistL y.2.1); rw [length_wlistL] at this
    have := hEw i l y hy; unfold leavesP; omega
  have hsgw : ∀ g ∈ stGens fin' (sumLetterPair hsep sums U lt).r (sumLetterPair hsep sums U lt).s m,
      nlv g.1 ≤ leavesP n ℓ prm.2.2.2.1 ∧ nlv g.2.1 ≤ leavesP n ℓ prm.2.2.2.1 := fun g hg => by
    have := nlv_stGens fin' hg; unfold leavesP; omega
  have hcw' : ∀ g ∈ declConsts (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt) hs ++ Gs,
      nlv g.1 + 1 ≤ leavesP n ℓ prm.2.2.2.1 ∧ nlv g.2.1 + 1 ≤ leavesP n ℓ prm.2.2.2.1 := fun g hg => by
    rcases List.mem_append.1 hg with hg | hg
    · obtain ⟨h1, h2⟩ := nlv_declConsts (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt) hs g hg
      unfold leavesP; omega
    · have := hcw g hg
      rw [← nlv_eq_length_leaves, ← nlv_eq_length_leaves] at this; unfold leavesP; omega
  have hcl : (declConsts (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt) hs).length + Gs.length ≤ prm.2.2.2.2.1 := by
    rw [length_declConsts]; exact hcnt
  have hs1 : ((bimDims G.ranges (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt) (zeroRangeOf _)).length + 1) *
      (((bimDims G.ranges (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt) (zeroRangeOf _)).length + 1) * nRk n) ≤
      (pNl (2 * nPrime n) + 1) * ((pNl (2 * nPrime n) + 1) * nRk n) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
  have hs2 : (bimDims G.ranges (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt) (zeroRangeOf _)).length *
      ((bimDims G.ranges (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt) (zeroRangeOf _)).length * cmpTermsP n) ≤
      pNl (2 * nPrime n) * (pNl (2 * nPrime n) * cmpTermsP n) := Nat.mul_le_mul hdl (Nat.mul_le_mul_right _ hdl)
  have hs3 : ((bimDims G.ranges (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt) (zeroRangeOf _)).length + 1) * F.k ≤
      (pNl (2 * nPrime n) + 1) * nuNum n := Nat.mul_le_mul (by omega) hk
  have hW := balSkel_withinB (bimDims G.ranges (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt) (zeroRangeOf _)) (bimE G.ranges (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt) (zeroRangeOf _))
    (bimA G.ranges (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt) (zeroRangeOf _)) (bim_hcard G.ranges id_zeroRangeOf) (bimΦ G.ranges (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt) (zeroRangeOf _))
    (sumLetters hsep sums U lt) bs hbs E.normal
    (stGens fin' (sumLetterPair hsep sums U lt).r (sumLetterPair hsep sums U lt).s m)
    (declConsts (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt) hs) Gs (fun _ => none) []
    (Dm := dimP n) (Lw := leavesP n ℓ prm.2.2.2.1) (Nb := nRk n) (Ne := cmpTermsP n)
    (B := skelB0P n ℓ prm.2.2.2.1 prm.2.2.2.2.1)
    hDm (by unfold dimP; omega) (by unfold leavesP; omega) hNb hbsw hBk hEw' hsgw hcw'
    (by unfold skelB0P; omega) (by unfold skelB0P slotsP; omega) (by unfold skelB0P; omega)
    (by unfold skelB0P; omega) (by unfold skelB0P; omega) (by unfold skelB0P; omega)
    (fun x hx => (hdimsB x hx).trans (by unfold skelB0P; omega))
  have hG : ∀ g ∈ Gs, nCmp n * (Fibres.wlen g.1 + Fibres.wlen g.2.1) ≤ gFun n ℓ m := fun g hg => by
    have h1 := Nat.mul_le_mul_left (nCmp n) (hGw g hg)
    have h2 : nCmp n * memWires n ℓ m ≤ gFun n ℓ m := by unfold gFun memWires; omega
    exact h1.trans h2
  have hdB : prm.2.2.2.1 ≤ skelB0P n ℓ prm.2.2.2.1 prm.2.2.2.2.1 := by unfold skelB0P leavesP; omega
  obtain ⟨s₀, A₀, hF, hST, hCS, hqa, hQ, hC, hrowsLen, hsyl, hcount, hrows, hbmw, hsyw, hM⟩ := bim_declFacts_rows G.ranges (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt)
    id_zeroRangeOf (sumLetters hsep sums U lt) bs hbs E.normal
    (stGens fin' (sumLetterPair hsep sums U lt).r (sumLetterPair hsep sums U lt).s m) hs Gs rfl
    (sumLetter_conjugateCups hsep sums U lt) (sumLetterPair_exchanged hsep sums U lt)
    (stSpaces (d := DaggerKaroubi.monoidalDagger (symDagger d (oSum o))) fin'
      (sumLetterPair hsep sums U lt).r (sumLetterPair hsep sums U lt).s m) hA hsg (nCmp n) (gFun n ℓ m)
    (by unfold nCmp; omega) hEl hH hG prm (pairBndPrinted n ℓ) hW hhs hdB le_rfl (nCmp n) hEc (cmpTermsP n) hBk
    (fun g hg => canon_stGens fin' hg) (fun i j x => let ⟨l, e, _⟩ := hcan i j x; ⟨l, e⟩)
    (fun i l x hx => let ⟨_, _, e, _⟩ := Decompositions.wlen_normal hx; ⟨_, e⟩)
  refine ⟨s₀, A₀, hF, ?_, hST, hCS hGs, hQ _ (memWires_add_le_hLeaves n ℓ prm.2.2.2.1 prm.2.2.2.2.1), hC fun g hg => by rw [hGs]; exact hg,
    ⟨_, hqa⟩, fun e he => by rw [hqa] at he; exact allQ_nil he,
    fun tl extra htl hb => hM tl extra htl hb⟩
  -- the printed rows on the plain calculus
  have hdim0 : ∀ b, Fintype.card (G.ranges.obj ((sumLetter hsep sums U lt) b)).bim.ι ≤ exDimOf s₀ := by
    intro b
    have e : s₀.dim (if b then 1 else 0) = Fintype.card (G.ranges.obj ((sumLetter hsep sums U lt) b)).bim.ι := by
      rw [Shape.dim, hF.dims]; exact bimDims_getD_letter G.ranges (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt) _ b
    rw [← e]
    unfold exDimOf
    rw [hF.nsym]
    cases b
    · show s₀.dim 0 ≤ max (s₀.dim 0) (max (s₀.dim 1) 0); exact le_max_left _ _
    · show s₀.dim 1 ≤ max (s₀.dim 0) (max (s₀.dim 1) 0); exact le_max_of_le_right (le_max_left _ _)
  exact
    { kdim_le := by rw [hF.kdim]; exact hk
      nrem_le := by
        show s₀.dims.length - s₀.nsym ≤ _
        rw [hF.dims, hF.nsym, length_bimDims]; exact hcardκ
      remDim_le := fun l _ => by
        rw [Shape.dim, hF.dims, hF.nsym]
        exact (bimDims_getD_le G.ranges (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt) _ (a := dEx n) (b := dRem n) hdims.letterLe
          (fun l => SumDims.rem_le_dRem hsep sums G U lt Pc selfDual hn hdims (some l)) (2 + l)).2 (by omega)
      nsym_le := by rw [hF.nsym]
      exDim_le := fun i hi => by
        rw [hF.nsym] at hi
        rw [Shape.dim, hF.dims]
        exact (bimDims_getD_le G.ranges (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt) _ (a := dEx n) (b := dRem n) hdims.letterLe
          (fun l => SumDims.rem_le_dRem hsep sums G U lt Pc selfDual hn hdims (some l)) i).1 hi
      cmp_le := fun Rw hRw row hrow t ht => by
        obtain ⟨k₁, k₂, hk'⟩ := hrows Rw hRw row hrow
        exact (hk' t ht).2
      cmpTerms_le := fun Rw hRw row hrow => hrowsLen Rw hRw row hrow
      listed_le := by
        rw [hcount]
        exact (Finset.sum_le_sum fun t _ => hNb' t.1 t.2).trans hϱ
      listedLen_le := fun b hb => by
        obtain ⟨i, j, x, e⟩ := hbmw b hb
        show tokLen b.2.2.1 ≤ _
        rw [e]; exact (hbw i j x).trans hmL
      furtherLen_le := fun g hg => by
        obtain ⟨h, hh, e1, e2⟩ := hsyw g hg
        show tokLen g.1 + tokLen g.2.1 ≤ _
        rw [e1, e2]
        exact (wlen_sum_stGens_le fin' hh).trans ((max_le (by omega) le_rfl).trans hmL)
      further_le := by
        rw [List.length_drop, hsyl, hF.kdim]
        simp only [stGens, List.length_append, cupsList, List.length_cons, List.length_nil]
        have h1 := length_statesList_le_pow G.ranges fin' (D := sumLetter hsep sums U lt) hk0 hdim0 m
        refine (le_of_eq (by omega)).trans (h1.trans (Nat.mul_le_mul_left _
          (Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (Nat.succ_le_succ hmL))))) }

end Core

/-! ### The chains in the restricted remainders -/

section Incl

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {o : 𝟙_ C ⟶ 𝟙_ C} [Fact (UnitProj d o)] {Λ : Type} {Zl : Λ → TargetRanges d}
  (U : PairSetup (Corner.dagger (d := d) (o := o)) (fun l => cmp o (Zl l)))
  {Γ : Type} [Fintype Γ] [LinearOrder Γ] (lt : Γ → Λ) (sums : HasOrthSums (Corner.dagger (d := d) (o := o)))
  (Pc : Γ → TargetRanges d)

/-- **A chain restricted to a corner is unitarily the restricted remainder of `{q}`.** -/
theorem exists_chain_remObjO (q : Γ) :
    ∃ (i : Finset Γ × Bool) (w : incl (Corner.dagger (d := d) (o := o)) (cmp o (Pc q)) ⟶ U.remObjO lt sums Pc i),
      IsUnitary (DaggerKaroubi.monoidalDagger (Corner.dagger (d := d) (o := o))) w :=
  ⟨({q}, false),
    (λ_ _).inv ≫ _ ◁ (fullMap (A := incl (Corner.dagger (d := d) (o := o)) (cmp o (Pc q)))
      (B := PairSetup.cword o Pc [q]) rfl rfl (cmpMap o (ρ_ (Pc q)).inv) ≫
        eqToHom (congrArg (PairSetup.cword o Pc) (Finset.sort_singleton _ q).symm)),
    LetterPassages.isUnitary_comp (LetterPassages.isUnitary_leftUnitor_inv _)
      (LetterPassages.isUnitary_whiskerLeft _ (LetterPassages.isUnitary_comp
        (fullMap_unitary rfl rfl (cmpMap_unitary (LetterPassages.isUnitary_rightUnitor_inv _)))
        (isUnitary_eqToHom _)))⟩

end Incl

/-! ### The shape of the sorted odd certificate -/

open SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Compile.Bal.OddCol SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Loops.Cut SymPlGH.Decision.Branch SymPlGH.Decision.Run SymPlGH.Decision.RealTest

/-- **Theorem 44.4 (shapes), the plain calculus within the printed rows** (Steps 1, 2 and 5): from
listed data at the stable length of Step 5, a valid shape of size at most `pairNormPrinted n ℓ`, with
the property of the listed data and a true completed sentence, whose completion is within
`PrintedRowsS n ℓ`. -/
theorem oddShapeSumPrinted : OddShapeSumPrinted.{u, v} := by
  intro C _ _ _ _ _ _ d rows fin Od sums Q ι _ o _ hs hsep K _ _ _ F G n ℓ prm Qs rv tests gp t L hn hΓ hk0 hk _ hP
    hbranch
  classical
  have : Fact (UnitProj (tcDagger Od.Xs Od.gens) (oSum o)) :=
    ⟨unitProj_oSum (fun _ => Fact.out) fun _ _ hne => hsep.orth hne⟩
  have hZ : ∀ κ x, lact (unitK (tcDagger Od.Xs Od.gens) (o κ)) (Od.R.letter x) =
      ract (unitK (tcDagger Od.Xs Od.gens) (o κ)) (Od.R.letter x) := fun κ x => Od.letter_lact x
  -- the central letters and the chain words of the sum (Step 1)
  have hL : ∀ x, Fintype.card (G.ranges.obj (Od.R.letter x)).bim.ι ≤ nP n ^ 2 := fun x => by
    refine (card_le_of_isometry G.ranges (Od.ι x) (Od.iso x)).trans ?_
    refine (card_tensor_obj_le G.ranges _ _).trans ?_
    rw [pow_two]
    exact Nat.mul_le_mul (hP x) (hP x)
  have hzS : ∀ (b : Bool) x, ∑ κ, Fintype.card (G.ranges.obj
      (cmpRange (o κ) (Od.R.letter (if b then x else Q.conj x)))).bim.ι ≤ nP n ^ 2 := fun b x =>
    (sum_card_cmpRange_le hsep G.ranges _).trans (hL _)
  have hwS : ∀ w : List Od.Γ, w.length ≤ Fintype.card Od.Γ → ∑ κ, Fintype.card (G.ranges.obj
      (cmpRange (o κ) (listObj (fun p => incl (tcDagger Od.Xs Od.gens) (Od.chainTc p).obj) w))).bim.ι ≤
        nP n ^ (2 * nPrime n) := fun w hw => by
    refine (sum_card_cmpRange_le hsep G.ranges _).trans
      ((card_listObj_le G.ranges (fun p => incl (tcDagger Od.Xs Od.gens) (Od.chainTc p).obj) hP w).trans
        (max_le ?_ ?_))
    · exact hk.trans (nuNum_le_pow hn)
    · exact Nat.pow_le_pow_right (nP_pos hn) (hw.trans hΓ)
  -- the listed data at the stable length
  obtain ⟨ia, hia, -, hd, Gs, hcov, hGw, hcw, hcnt, hhs, hsk⟩ := hbranch fun κ p =>
    exists_chain_remObjO (detectorPairSetup Od.R rows fin Q (hs κ)) id (detector_hasOrthSums sums)
      (fun p => incl (tcDagger Od.Xs Od.gens) (Od.chainTc p).obj) p
  -- the skeleton within the printed rows
  obtain ⟨s₀, A₀, hF, hPR, hST, hCS, hQ, hC, hqa, hqn, hM⟩ := shape_core_printed hsep (tc_finiteDimensional fin)
    (tc_hasOrthSums sums) (G.ranges.restrictFull (SymRange (tcDagger Od.Xs Od.gens) (oSum o)))
    (fun κ => detectorPairSetup Od.R rows fin Q (hs κ)) id
    (fun p => incl (tcDagger Od.Xs Od.gens) (Od.chainTc p).obj)
    (fun p => (frobeniusConjugate (Od.chainTc p)).exactPairing) n ℓ hn hΓ hk0 hk (fun b x => hzS b x) hwS hia
    (prm ia) hd Gs hcov hGw hcw hcnt hhs
  obtain ⟨tl, extra, hbt, hsz, hv, hLits, hExtra, hR, hTab, hQs, vs, hWD, hvs⟩ := hsk s₀ A₀ hF hC hQ
  have hCSe : CatSharp (s₀.extend tl extra) := by
    unfold CatSharp at hCS ⊢
    rw [catGens_extend, sharpItems_extend]
    exact hCS
  obtain ⟨hnorm, hbx, ha, hsym, Mo, Da, hD, hch, hT⟩ := hM tl extra hbt hsz
  have hrep := replicaAt_of_repSem _ _ _ id_zeroRangeOf Mo hT hR
  refine ⟨s₀.extend tl extra, ia, hia, hnorm, hv, fun Lz hl' hz => ?_, hQs hCSe, hPR.extend_fillUniv tl extra, s₀, tl,
    extra, rfl, hST, hCS, hF.nsym, hqa, hqn, s₀.extendA A₀ tl,
    ⟨hbx, hLits, hExtra, ha, hsym, ⟨Mo, Da, hD, hch, hrep⟩, hTab⟩, vs, hWD, fun v hv' => ⟨(hvs v hv').1, ?_⟩⟩
  · exact Shape.compileVT_of_listed _ _ _ _ hbx (hLits _ ⟨Lz, hl', hz, rfl⟩) hExtra ha hsym Mo hD hch hrep hTab
  · obtain ⟨h, hh, hle⟩ := (hvs v hv').2
    exact ⟨h.entry, by rw [Shape.mats_extend]; exact List.mem_append_right _ (List.mem_map_of_mem hh), hle⟩

end SymPlGH.Paper.PrintedRows
