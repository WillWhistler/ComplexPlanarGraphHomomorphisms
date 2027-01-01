module

public import SymPlGH.Paper.Section15StepsStringPassagesProofGlueSlide
public import SymPlGH.Paper.Section15StepsStringPassagesProofColumnGlueTests
public import SymPlGH.Paper.Section15StepsStringPassagesProofColumnFine
public import SymPlGH.Paper.Section15StepsStringPassagesProofColumnConcat
/-!
# Section 15.11, Lemma 15.38 (7f) on the other side: the fine tests slide through the concatenations (35c)

The two sides exchanged (Lemma 15.39): the fine tests `K₁`, `K₂` on `𝒩 ⊗ S 𝒥' S'` for mirror strings are sums of
products of Hermitian matrices commuting with the entries of the passages, so they slide through the two
concatenations `C` to the fine tests of the source of `Θ_{S,S'}`, built from the actions of the fine classes of columns
on the last and first letters.

* `listConcat_slideColumn`: `(1 ⊗ (T ⊗ T')) ε = ε ((1 ⊗ T) ⊗ (1 ⊗ T'))` for the lists `listL k`;
* `glueFine1_slideColumn`, `glueFine2_slideColumn`, `glueFine_slideColumn`: `K₁ K₂ C = C K₁' K₂'` with
  `K₁' = gluingFine1Column`, `K₂' = gluingFine2Column`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

namespace Corner

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ)

set_option quotPrecheck false
local notation "OF" => outerCodeFamily _ _ M.hL M.hR
local notation "NN" => (outerCodeFamily _ _ M.hL M.hR).Tup (listL k)

/-- **The right action commutes with a test commuting with the passages**: for a Hermitian `T` on `X`
commuting with every entry of the passages of the codes through `X`, `(1 ⊗ T) r(η) = r(η) (1 ⊗ T)`. -/
theorem adjRight_comm_testColumn {X : Type} [Fintype X] [DecidableEq X] (Pc : (OF).Carrier X) (T : Matrix X X ℂ)
    (hTh : Tᴴ = T) (hT : BlockCommAll Pc false T) (η : NN → ℂ) :
    ((1 : Matrix NN NN ℂ) ⊗ₖ T) * adjRight (OF) (listL k) Pc η = adjRight (OF) (listL k) Pc η * ((1 : Matrix NN NN ℂ) ⊗ₖ T) := by
  set fP := (OF).framePassage Pc (listL k) with hfP
  have hnat : fP * ((1 : Matrix NN NN ℂ) ⊗ₖ T) = (T ⊗ₖ (1 : Matrix NN NN ℂ)) * fP :=
    (matrixCarrierNaturality_iff_block fP fP T).mpr fun a c =>
      cableBlocks_commute (OF) (listL k) Pc T (fun i x y => hT x y) a c
  have hadj : fPᴴ * (T ⊗ₖ (1 : Matrix NN NN ℂ)) = ((1 : Matrix NN NN ℂ) ⊗ₖ T) * fPᴴ := by
    have e := congrArg conjTranspose hnat
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one,
      hTh] at e
    exact e.symm
  have hmid : (T ⊗ₖ (1 : Matrix NN NN ℂ)) * ((1 : Matrix X X ℂ) ⊗ₖ listRight (OF) (listL k) η) =
      ((1 : Matrix X X ℂ) ⊗ₖ listRight (OF) (listL k) η) * (T ⊗ₖ (1 : Matrix NN NN ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  rw [adjRight_eq_conj]
  calc ((1 : Matrix NN NN ℂ) ⊗ₖ T) * (fPᴴ * ((1 : Matrix X X ℂ) ⊗ₖ listRight (OF) (listL k) η) * fP)
      = (((1 : Matrix NN NN ℂ) ⊗ₖ T) * fPᴴ) * ((1 : Matrix X X ℂ) ⊗ₖ listRight (OF) (listL k) η) * fP := by
        simp only [Matrix.mul_assoc]
    _ = fPᴴ * ((T ⊗ₖ (1 : Matrix NN NN ℂ)) * ((1 : Matrix X X ℂ) ⊗ₖ listRight (OF) (listL k) η)) * fP := by
        rw [← hadj]; simp only [Matrix.mul_assoc]
    _ = fPᴴ * ((1 : Matrix X X ℂ) ⊗ₖ listRight (OF) (listL k) η) * (fP * ((1 : Matrix NN NN ℂ) ⊗ₖ T)) := by
        rw [hmid, hnat]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc, hfP]

/-- **The concatenation carries a test commuting with the passages**: for a Hermitian `T` on `X`
commuting with every entry of the passages of the codes through `X`, and any `T'` on `Y`,
`(1 ⊗ (T ⊗ T')) ε = ε ((1 ⊗ T) ⊗ (1 ⊗ T'))`. -/
theorem listConcat_slideColumn {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (Pc : (OF).Carrier X) (T : Matrix X X ℂ) (T' : Matrix Y Y ℂ) (hTh : Tᴴ = T)
    (hT : BlockCommAll Pc false T) :
    ((1 : Matrix NN NN ℂ) ⊗ₖ (T ⊗ₖ T')) * listConcatC M k Pc (Y := Y) =
      listConcatC M k Pc (Y := Y) * (((1 : Matrix NN NN ℂ) ⊗ₖ T) ⊗ₖ ((1 : Matrix NN NN ℂ) ⊗ₖ T')) := by
  rw [listConcat_eq_concatGenColumn, concatGen_eq_submatrix]
  ext ⟨t0, x0, y0⟩ ⟨⟨t1, x1⟩, ⟨t2, y2⟩⟩
  have e := congrFun (congrFun (adjRight_comm_testColumn M k Pc T hTh hT (Pi.single t2 1)) (t0, x0)) (t1, x1)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.submatrix_apply, concatSplitGen, genSplit, Equiv.prodAssoc_symm_apply, id_eq, Matrix.of_apply] at e ⊢
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at e ⊢
  refine (Eq.trans ?_ (congrArg (fun z => z * T' y0 y2) e)).trans ?_
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x' _ => ?_
    split_ifs <;> ring
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [Finset.sum_eq_single t2, Finset.sum_eq_single y0]
    · simp only [if_true]
      split_ifs <;> ring
    all_goals first
      | (intro c _ hc; simp [hc, Ne.symm hc]; done)
      | (simp; done)

variable (S₀ : List Bool) (b b' : Bool) (S₁ : List Bool)

local notation "XX" => strType q (S₀ ++ [b])
local notation "YY" => strType q (b' :: S₁)
local notation "JJ" => Fin q × Fin q

/-- The indicator of a fine class of columns at the first letter of `S'`. -/
def firstRowIndColumn (φ : pair.leftSupport) : Matrix YY YY ℂ :=
  Matrix.diagonal fun v : YY => if (charts.left.row v.1).2 = φ then 1 else 0

theorem rowBlk_lastLetterActionColumn (φ : pair.leftSupport) :
    rowBlk (lastLetterActionC M k S₀ b) φ = (1 : Matrix NN NN ℂ) ⊗ₖ lastRowIndColumn (charts := charts) S₀ b φ := by
  ext ⟨t, z⟩ ⟨t', z'⟩
  have key : z = z' ↔ (strAppendEquiv S₀ [b] z).1 = (strAppendEquiv S₀ [b] z').1 ∧
      (strAppendEquiv S₀ [b] z).2.1 = (strAppendEquiv S₀ [b] z').2.1 := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩
      exact (strAppendEquiv S₀ [b]).injective (Prod.ext h1 (Prod.ext h2 rfl))
  simp only [rowBlk, lastLetterActionC, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, lastRowIndColumn,
    legColAction, Matrix.diagonal_apply, strLast]
  by_cases ht : t = t'
  · by_cases hz : z = z'
    · subst hz; simp [ht]
    · by_cases h1 : (strAppendEquiv S₀ [b] z).1 = (strAppendEquiv S₀ [b] z').1
      · have h2 : (strAppendEquiv S₀ [b] z).2.1 ≠ (strAppendEquiv S₀ [b] z').2.1 :=
          fun h => hz (key.mpr ⟨h1, h⟩)
        simp [ht, hz, h1, h2]
      · simp [ht, hz, h1]
  · simp [ht]

theorem colBlk_transferFirstActionColumn (φ : pair.leftSupport) :
    (colBlk (transferFirstActionC M k) φ)ᴴ =
      (1 : Matrix NN NN ℂ) ⊗ₖ (legColAction (charts := charts) φ ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) := by
  ext ⟨t, a1, a2⟩ ⟨t', a1', a2'⟩
  simp only [colBlk, transferFirstActionC, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, legColAction, Matrix.diagonal_apply]
  by_cases ht : t = t' <;> by_cases h1 : a1 = a1' <;> by_cases h2 : a2 = a2' <;> simp [ht, h1, h2, eq_comm]

theorem rowBlk_transferLastActionColumn (φ : pair.leftSupport) :
    rowBlk (transferLastActionC M k) φ =
      (1 : Matrix NN NN ℂ) ⊗ₖ ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ legColAction (charts := charts) φ) := by
  ext ⟨t, a1, a2⟩ ⟨t', a1', a2'⟩
  simp only [rowBlk, transferLastActionC, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    legColAction, Matrix.diagonal_apply]
  by_cases ht : t = t' <;> by_cases h1 : a1 = a1' <;> by_cases h2 : a2 = a2' <;> simp [ht, h1, h2]

theorem firstRowInd_eqColumn (φ : pair.leftSupport) :
    firstRowIndColumn (charts := charts) b' S₁ φ =
      legColAction (charts := charts) φ ⊗ₖ (1 : Matrix (strType q S₁) (strType q S₁) ℂ) := by
  ext ⟨y, v⟩ ⟨y', v'⟩
  change (if ((y, v) : Fin q × strType q S₁) = (y', v') then
      (if (charts.left.row y).2 = φ then (1 : ℂ) else 0) else 0) = _
  simp only [legColAction, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply, Prod.mk.injEq]
  by_cases h1 : y = y' <;> by_cases h2 : v = v' <;> simp [h1, h2]

theorem colBlk_firstLetterActionColumn (φ : pair.leftSupport) :
    (colBlk (firstLetterActionC M k b' S₁) φ)ᴴ = (1 : Matrix NN NN ℂ) ⊗ₖ firstRowIndColumn (charts := charts) b' S₁ φ := by
  rw [firstRowInd_eqColumn]
  ext ⟨t, y, v⟩ ⟨t', y', v'⟩
  change star ((if t' = t then (1 : ℂ) else 0) * legColAction (charts := charts) φ y' y * (if v' = v then 1 else 0)) =
    (1 : Matrix NN NN ℂ) t t' * ((legColAction (charts := charts) φ ⊗ₖ
      (1 : Matrix (strType q S₁) (strType q S₁) ℂ)) (y, v) (y', v'))
  simp only [legColAction, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply]
  by_cases ht : t = t' <;> by_cases h1 : y = y' <;> by_cases h2 : v = v' <;> simp [ht, h1, h2, eq_comm]

theorem diag_ind_hermColumn {Z : Type} [DecidableEq Z] (f : Z → Prop) [DecidablePred f] :
    (Matrix.diagonal fun z => if f z then (1 : ℂ) else 0)ᴴ = Matrix.diagonal fun z => if f z then (1 : ℂ) else 0 := by
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext z
  simp only [Pi.star_apply]
  split_ifs <;> simp

theorem legColAction_hermColumn (φ : pair.leftSupport) :
    (legColAction (charts := charts) φ)ᴴ = legColAction (charts := charts) φ :=
  diag_ind_hermColumn _

theorem lastRowInd_hermColumn (φ : pair.leftSupport) :
    (lastRowIndColumn (charts := charts) S₀ b φ)ᴴ = lastRowIndColumn (charts := charts) S₀ b φ :=
  diag_ind_hermColumn _

/-- **The fine test at the first junction slides through the concatenations**: `K₁ C = C K₁'`. -/
theorem glueFine1_slideColumn :
    glueFine1Column M k S₀ b b' S₁ * glueConcatColumn M k S₀ b b' S₁ = glueConcatColumn M k S₀ b b' S₁ * gluingFine1Column M k S₀ b b' S₁ := by
  have hAL : ∀ φ : pair.leftSupport, BlockCommAll M.AR false (legColAction (charts := charts) φ) :=
    fun φ a c => legColAction_comm_AR M a c φ
  have hstep : ∀ φ : pair.leftSupport,
      ((1 : Matrix NN NN ℂ) ⊗ₖ ((lastRowIndColumn (charts := charts) S₀ b φ ⊗ₖ
        (legColAction (charts := charts) φ ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))) ⊗ₖ (1 : Matrix YY YY ℂ))) *
          glueConcatColumn M k S₀ b b' S₁ =
        glueConcatColumn M k S₀ b b' S₁ * ((rowBlk (lastLetterActionC M k S₀ b) φ ⊗ₖ
          (colBlk (transferFirstActionC M k) φ)ᴴ) ⊗ₖ (1 : Matrix (NN × YY) (NN × YY) ℂ)) := by
    intro φ
    have hT : BlockCommAll (glueCarrierXJColumn M S₀ b) false
        (lastRowIndColumn (charts := charts) S₀ b φ ⊗ₖ (legColAction (charts := charts) φ ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))) :=
      (lastRowInd_blockCommColumn M b φ S₀).tensor ((hAL φ).tensor (BlockCommAll.one M.AR false))
    have hTh : (lastRowIndColumn (charts := charts) S₀ b φ ⊗ₖ
        (legColAction (charts := charts) φ ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)))ᴴ =
        lastRowIndColumn (charts := charts) S₀ b φ ⊗ₖ (legColAction (charts := charts) φ ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) := by
      rw [conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one, lastRowInd_hermColumn, legColAction_hermColumn]
    have h2 := listConcat_slideColumn M k (glueCarrierXJColumn M S₀ b) _ (1 : Matrix YY YY ℂ) hTh hT
    have h1 := listConcat_slideColumn M k ((mirrorKindCharts M).strCarrier (S₀ ++ [b])) (lastRowIndColumn (charts := charts) S₀ b φ)
      (legColAction (charts := charts) φ ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) (lastRowInd_hermColumn S₀ b φ)
      (lastRowInd_blockCommColumn M b φ S₀)
    rw [glueConcatColumn, rowBlk_lastLetterActionColumn, colBlk_transferFirstActionColumn, ← Matrix.mul_assoc, h2, Matrix.mul_assoc,
      ← mul_kronecker_mul, h1, Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_assoc, ← mul_kronecker_mul,
      Matrix.one_mul]
  rw [glueFine1Column, fine1_eq_sum_classesColumn, kronecker_sum_right, Matrix.sum_mul, gluingFine1Column, kronecker_sum_left_gen,
    Matrix.mul_sum]
  exact Finset.sum_congr rfl fun φ _ => hstep φ

/-- **The fine test at the second junction slides through the concatenations**: `K₂ C = C K₂'`. -/
theorem glueFine2_slideColumn :
    glueFine2Column M k S₀ b b' S₁ * glueConcatColumn M k S₀ b b' S₁ = glueConcatColumn M k S₀ b b' S₁ * gluingFine2Column M k S₀ b b' S₁ := by
  have hAL : ∀ φ : pair.leftSupport, BlockCommAll M.AR false (legColAction (charts := charts) φ) :=
    fun φ a c => legColAction_comm_AR M a c φ
  have hstep : ∀ φ : pair.leftSupport,
      ((1 : Matrix NN NN ℂ) ⊗ₖ (transferLastRowIndColumn (charts := charts) S₀ b φ ⊗ₖ firstRowIndColumn (charts := charts) b' S₁ φ)) *
          glueConcatColumn M k S₀ b b' S₁ =
        glueConcatColumn M k S₀ b b' S₁ * (((1 : Matrix (NN × XX) (NN × XX) ℂ) ⊗ₖ rowBlk (transferLastActionC M k) φ) ⊗ₖ
          (colBlk (firstLetterActionC M k b' S₁) φ)ᴴ) := by
    intro φ
    have hT : BlockCommAll (glueCarrierXJColumn M S₀ b) false
        ((1 : Matrix XX XX ℂ) ⊗ₖ ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ legColAction (charts := charts) φ)) :=
      (BlockCommAll.one _ false).tensor ((BlockCommAll.one M.AR false).tensor (hAL φ))
    have hTh : ((1 : Matrix XX XX ℂ) ⊗ₖ ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ legColAction (charts := charts) φ))ᴴ =
        (1 : Matrix XX XX ℂ) ⊗ₖ ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ legColAction (charts := charts) φ) := by
      rw [conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one, conjTranspose_one, legColAction_hermColumn]
    have h2 := listConcat_slideColumn M k (glueCarrierXJColumn M S₀ b) _ (firstRowIndColumn (charts := charts) b' S₁ φ) hTh hT
    have h1 := listConcat_slideColumn M k ((mirrorKindCharts M).strCarrier (S₀ ++ [b])) (1 : Matrix XX XX ℂ)
      ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ legColAction (charts := charts) φ) conjTranspose_one
      (BlockCommAll.one _ false)
    rw [glueConcatColumn, rowBlk_transferLastActionColumn, colBlk_firstLetterActionColumn, transferLastRowInd_eqColumn, ← Matrix.mul_assoc,
      h2, Matrix.mul_assoc, ← mul_kronecker_mul, h1, Matrix.one_kronecker_one, Matrix.mul_one, Matrix.mul_assoc,
      ← mul_kronecker_mul, Matrix.one_mul]
  rw [glueFine2Column, fine2_eq_sum_classesColumn, kronecker_sum_right, Matrix.sum_mul, gluingFine2Column, Matrix.mul_sum]
  exact Finset.sum_congr rfl fun φ _ => hstep φ

/-- **The fine tests slide through the concatenations** (35c): `K₁ K₂ C = C K₁' K₂'`. -/
theorem glueFine_slideColumn :
    glueFine1Column M k S₀ b b' S₁ * glueFine2Column M k S₀ b b' S₁ * glueConcatColumn M k S₀ b b' S₁ =
      glueConcatColumn M k S₀ b b' S₁ * gluingFine1Column M k S₀ b b' S₁ * gluingFine2Column M k S₀ b b' S₁ := by
  rw [Matrix.mul_assoc, glueFine2_slideColumn, ← Matrix.mul_assoc, glueFine1_slideColumn]

end Corner

end SymPlGH.Paper.Section15Steps
