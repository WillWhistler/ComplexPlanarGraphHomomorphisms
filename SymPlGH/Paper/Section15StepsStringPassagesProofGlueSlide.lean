module

public import SymPlGH.Paper.Section15StepsStringPassagesProofGlueTests
public import SymPlGH.Paper.Section15StepsStringPassagesProofFine

/-!
# Section 15.11, Lemma 15.38 (7f): the fine tests slide through the concatenations (35c)

A Hermitian `T` on `X` commuting with every entry of the passages of the codes through `X` commutes with
the cable of the list through `X`, so the concatenation `ε` of `𝒩 ⊗ X` and `𝒩 ⊗ Y` carries `1 ⊗ T ⊗ T'`
to `(1 ⊗ T) ⊗ (1 ⊗ T')` (`listConcat_slide`). The fine tests `K₁`, `K₂` on `𝒩 ⊗ S 𝒥 S'` are sums of such
products, so they slide through the two concatenations `C` to the fine tests of the source of `Θ_{S,S'}`,
built from the actions of the fine classes on the last and first letters (`glueFine_slide`).

* `listConcat_slide`: `(1 ⊗ (T ⊗ T')) ε = ε ((1 ⊗ T) ⊗ (1 ⊗ T'))`.
* `glueFine1_slide`, `glueFine2_slide`, `glueFine_slide`: `K₁ K₂ C = C K₁' K₂'` with `K₁' = gluingFine1`,
  `K₂' = gluingFine2`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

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
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ)

set_option quotPrecheck false
local notation "OF" => outerCodeFamily _ _ M.hL M.hR
local notation "NN" => (outerCodeFamily _ _ M.hL M.hR).Tup (listR k)

/-- **The right action commutes with a test commuting with the passages**: for a Hermitian `T` on `X`
commuting with every entry of the passages of the codes through `X`, `(1 ⊗ T) r(η) = r(η) (1 ⊗ T)`. -/
theorem adjRight_comm_test {X : Type} [Fintype X] [DecidableEq X] (Pc : (OF).Carrier X) (T : Matrix X X ℂ)
    (hTh : Tᴴ = T) (hT : BlockCommAll Pc true T) (η : NN → ℂ) :
    ((1 : Matrix NN NN ℂ) ⊗ₖ T) * adjRight (OF) (listR k) Pc η = adjRight (OF) (listR k) Pc η * ((1 : Matrix NN NN ℂ) ⊗ₖ T) := by
  set fP := (OF).framePassage Pc (listR k) with hfP
  have hnat : fP * ((1 : Matrix NN NN ℂ) ⊗ₖ T) = (T ⊗ₖ (1 : Matrix NN NN ℂ)) * fP :=
    (matrixCarrierNaturality_iff_block fP fP T).mpr fun a c =>
      cableBlocks_commute (OF) (listR k) Pc T (fun i x y => hT x y) a c
  have hadj : fPᴴ * (T ⊗ₖ (1 : Matrix NN NN ℂ)) = ((1 : Matrix NN NN ℂ) ⊗ₖ T) * fPᴴ := by
    have e := congrArg conjTranspose hnat
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one,
      hTh] at e
    exact e.symm
  have hmid : (T ⊗ₖ (1 : Matrix NN NN ℂ)) * ((1 : Matrix X X ℂ) ⊗ₖ listRight (OF) (listR k) η) =
      ((1 : Matrix X X ℂ) ⊗ₖ listRight (OF) (listR k) η) * (T ⊗ₖ (1 : Matrix NN NN ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  rw [adjRight_eq_conj]
  calc ((1 : Matrix NN NN ℂ) ⊗ₖ T) * (fPᴴ * ((1 : Matrix X X ℂ) ⊗ₖ listRight (OF) (listR k) η) * fP)
      = (((1 : Matrix NN NN ℂ) ⊗ₖ T) * fPᴴ) * ((1 : Matrix X X ℂ) ⊗ₖ listRight (OF) (listR k) η) * fP := by
        simp only [Matrix.mul_assoc]
    _ = fPᴴ * ((T ⊗ₖ (1 : Matrix NN NN ℂ)) * ((1 : Matrix X X ℂ) ⊗ₖ listRight (OF) (listR k) η)) * fP := by
        rw [← hadj]; simp only [Matrix.mul_assoc]
    _ = fPᴴ * ((1 : Matrix X X ℂ) ⊗ₖ listRight (OF) (listR k) η) * (fP * ((1 : Matrix NN NN ℂ) ⊗ₖ T)) := by
        rw [hmid, hnat]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc, hfP]

/-- **The concatenation carries a test commuting with the passages**: for a Hermitian `T` on `X`
commuting with every entry of the passages of the codes through `X`, and any `T'` on `Y`,
`(1 ⊗ (T ⊗ T')) ε = ε ((1 ⊗ T) ⊗ (1 ⊗ T'))`. -/
theorem listConcat_slide {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (Pc : (OF).Carrier X) (T : Matrix X X ℂ) (T' : Matrix Y Y ℂ) (hTh : Tᴴ = T)
    (hT : BlockCommAll Pc true T) :
    ((1 : Matrix NN NN ℂ) ⊗ₖ (T ⊗ₖ T')) * listConcat M k Pc (Y := Y) =
      listConcat M k Pc (Y := Y) * (((1 : Matrix NN NN ℂ) ⊗ₖ T) ⊗ₖ ((1 : Matrix NN NN ℂ) ⊗ₖ T')) := by
  rw [listConcat_eq_concatGen, concatGen_eq_submatrix]
  ext ⟨t0, x0, y0⟩ ⟨⟨t1, x1⟩, ⟨t2, y2⟩⟩
  have e := congrFun (congrFun (adjRight_comm_test M k Pc T hTh hT (Pi.single t2 1)) (t0, x0)) (t1, x1)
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

/-- The indicator of a fine class of rows at the first letter of `S'`. -/
def firstRowInd (φ : pair.rightSupport) : Matrix YY YY ℂ :=
  Matrix.diagonal fun v : YY => if (charts.right.row v.1).2 = φ then 1 else 0

theorem rowBlk_lastLetterAction (φ : pair.rightSupport) :
    rowBlk (lastLetterAction M k S₀ b) φ = (1 : Matrix NN NN ℂ) ⊗ₖ lastRowInd (charts := charts) S₀ b φ := by
  ext ⟨t, z⟩ ⟨t', z'⟩
  have key : z = z' ↔ (strAppendEquiv S₀ [b] z).1 = (strAppendEquiv S₀ [b] z').1 ∧
      (strAppendEquiv S₀ [b] z).2.1 = (strAppendEquiv S₀ [b] z').2.1 := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩
      exact (strAppendEquiv S₀ [b]).injective (Prod.ext h1 (Prod.ext h2 rfl))
  simp only [rowBlk, lastLetterAction, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, lastRowInd,
    legRowAction, Matrix.diagonal_apply, strLast]
  by_cases ht : t = t'
  · by_cases hz : z = z'
    · subst hz; simp [ht]
    · by_cases h1 : (strAppendEquiv S₀ [b] z).1 = (strAppendEquiv S₀ [b] z').1
      · have h2 : (strAppendEquiv S₀ [b] z).2.1 ≠ (strAppendEquiv S₀ [b] z').2.1 :=
          fun h => hz (key.mpr ⟨h1, h⟩)
        simp [ht, hz, h1, h2]
      · simp [ht, hz, h1]
  · simp [ht]

theorem colBlk_transferFirstAction (φ : pair.rightSupport) :
    (colBlk (transferFirstAction M k) φ)ᴴ =
      (1 : Matrix NN NN ℂ) ⊗ₖ (legRowAction (charts := charts) φ ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) := by
  ext ⟨t, a1, a2⟩ ⟨t', a1', a2'⟩
  simp only [colBlk, transferFirstAction, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, legRowAction, Matrix.diagonal_apply]
  by_cases ht : t = t' <;> by_cases h1 : a1 = a1' <;> by_cases h2 : a2 = a2' <;> simp [ht, h1, h2, eq_comm]

theorem rowBlk_transferLastAction (φ : pair.rightSupport) :
    rowBlk (transferLastAction M k) φ =
      (1 : Matrix NN NN ℂ) ⊗ₖ ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ legRowAction (charts := charts) φ) := by
  ext ⟨t, a1, a2⟩ ⟨t', a1', a2'⟩
  simp only [rowBlk, transferLastAction, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    legRowAction, Matrix.diagonal_apply]
  by_cases ht : t = t' <;> by_cases h1 : a1 = a1' <;> by_cases h2 : a2 = a2' <;> simp [ht, h1, h2]

theorem firstRowInd_eq (φ : pair.rightSupport) :
    firstRowInd (charts := charts) b' S₁ φ =
      legRowAction (charts := charts) φ ⊗ₖ (1 : Matrix (strType q S₁) (strType q S₁) ℂ) := by
  ext ⟨y, v⟩ ⟨y', v'⟩
  change (if ((y, v) : Fin q × strType q S₁) = (y', v') then
      (if (charts.right.row y).2 = φ then (1 : ℂ) else 0) else 0) = _
  simp only [legRowAction, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply, Prod.mk.injEq]
  by_cases h1 : y = y' <;> by_cases h2 : v = v' <;> simp [h1, h2]

theorem colBlk_firstLetterAction (φ : pair.rightSupport) :
    (colBlk (firstLetterAction M k b' S₁) φ)ᴴ = (1 : Matrix NN NN ℂ) ⊗ₖ firstRowInd (charts := charts) b' S₁ φ := by
  rw [firstRowInd_eq]
  ext ⟨t, y, v⟩ ⟨t', y', v'⟩
  change star ((if t' = t then (1 : ℂ) else 0) * legRowAction (charts := charts) φ y' y * (if v' = v then 1 else 0)) =
    (1 : Matrix NN NN ℂ) t t' * ((legRowAction (charts := charts) φ ⊗ₖ
      (1 : Matrix (strType q S₁) (strType q S₁) ℂ)) (y, v) (y', v'))
  simp only [legRowAction, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply]
  by_cases ht : t = t' <;> by_cases h1 : y = y' <;> by_cases h2 : v = v' <;> simp [ht, h1, h2, eq_comm]

theorem diag_ind_herm {Z : Type} [DecidableEq Z] (f : Z → Prop) [DecidablePred f] :
    (Matrix.diagonal fun z => if f z then (1 : ℂ) else 0)ᴴ = Matrix.diagonal fun z => if f z then (1 : ℂ) else 0 := by
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext z
  simp only [Pi.star_apply]
  split_ifs <;> simp

theorem legRowAction_herm (φ : pair.rightSupport) :
    (legRowAction (charts := charts) φ)ᴴ = legRowAction (charts := charts) φ :=
  diag_ind_herm _

theorem lastRowInd_herm (φ : pair.rightSupport) :
    (lastRowInd (charts := charts) S₀ b φ)ᴴ = lastRowInd (charts := charts) S₀ b φ :=
  diag_ind_herm _

/-- **The fine test at the first junction slides through the concatenations**: `K₁ C = C K₁'`. -/
theorem glueFine1_slide :
    glueFine1 M k S₀ b b' S₁ * glueConcat M k S₀ b b' S₁ = glueConcat M k S₀ b b' S₁ * gluingFine1 M k S₀ b b' S₁ := by
  have hAL : ∀ φ : pair.rightSupport, BlockCommAll M.AL true (legRowAction (charts := charts) φ) :=
    fun φ a c => legRowAction_comm_AL M a c φ
  have hstep : ∀ φ : pair.rightSupport,
      ((1 : Matrix NN NN ℂ) ⊗ₖ ((lastRowInd (charts := charts) S₀ b φ ⊗ₖ
        (legRowAction (charts := charts) φ ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))) ⊗ₖ (1 : Matrix YY YY ℂ))) *
          glueConcat M k S₀ b b' S₁ =
        glueConcat M k S₀ b b' S₁ * ((rowBlk (lastLetterAction M k S₀ b) φ ⊗ₖ
          (colBlk (transferFirstAction M k) φ)ᴴ) ⊗ₖ (1 : Matrix (NN × YY) (NN × YY) ℂ)) := by
    intro φ
    have hT : BlockCommAll (glueCarrierXJ M S₀ b) true
        (lastRowInd (charts := charts) S₀ b φ ⊗ₖ (legRowAction (charts := charts) φ ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))) :=
      (lastRowInd_blockComm M b φ S₀).tensor ((hAL φ).tensor (BlockCommAll.one M.AL true))
    have hTh : (lastRowInd (charts := charts) S₀ b φ ⊗ₖ
        (legRowAction (charts := charts) φ ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)))ᴴ =
        lastRowInd (charts := charts) S₀ b φ ⊗ₖ (legRowAction (charts := charts) φ ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) := by
      rw [conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one, lastRowInd_herm, legRowAction_herm]
    have h2 := listConcat_slide M k (glueCarrierXJ M S₀ b) _ (1 : Matrix YY YY ℂ) hTh hT
    have h1 := listConcat_slide M k ((shoreKindCharts M).strCarrier (S₀ ++ [b])) (lastRowInd (charts := charts) S₀ b φ)
      (legRowAction (charts := charts) φ ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) (lastRowInd_herm S₀ b φ)
      (lastRowInd_blockComm M b φ S₀)
    rw [glueConcat, rowBlk_lastLetterAction, colBlk_transferFirstAction, ← Matrix.mul_assoc, h2, Matrix.mul_assoc,
      ← mul_kronecker_mul, h1, Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_assoc, ← mul_kronecker_mul,
      Matrix.one_mul]
  rw [glueFine1, fine1_eq_sum_classes, kronecker_sum_right, Matrix.sum_mul, gluingFine1, kronecker_sum_left_gen,
    Matrix.mul_sum]
  exact Finset.sum_congr rfl fun φ _ => hstep φ

/-- **The fine test at the second junction slides through the concatenations**: `K₂ C = C K₂'`. -/
theorem glueFine2_slide :
    glueFine2 M k S₀ b b' S₁ * glueConcat M k S₀ b b' S₁ = glueConcat M k S₀ b b' S₁ * gluingFine2 M k S₀ b b' S₁ := by
  have hAL : ∀ φ : pair.rightSupport, BlockCommAll M.AL true (legRowAction (charts := charts) φ) :=
    fun φ a c => legRowAction_comm_AL M a c φ
  have hstep : ∀ φ : pair.rightSupport,
      ((1 : Matrix NN NN ℂ) ⊗ₖ (transferLastRowInd (charts := charts) S₀ b φ ⊗ₖ firstRowInd (charts := charts) b' S₁ φ)) *
          glueConcat M k S₀ b b' S₁ =
        glueConcat M k S₀ b b' S₁ * (((1 : Matrix (NN × XX) (NN × XX) ℂ) ⊗ₖ rowBlk (transferLastAction M k) φ) ⊗ₖ
          (colBlk (firstLetterAction M k b' S₁) φ)ᴴ) := by
    intro φ
    have hT : BlockCommAll (glueCarrierXJ M S₀ b) true
        ((1 : Matrix XX XX ℂ) ⊗ₖ ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ legRowAction (charts := charts) φ)) :=
      (BlockCommAll.one _ true).tensor ((BlockCommAll.one M.AL true).tensor (hAL φ))
    have hTh : ((1 : Matrix XX XX ℂ) ⊗ₖ ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ legRowAction (charts := charts) φ))ᴴ =
        (1 : Matrix XX XX ℂ) ⊗ₖ ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ legRowAction (charts := charts) φ) := by
      rw [conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one, conjTranspose_one, legRowAction_herm]
    have h2 := listConcat_slide M k (glueCarrierXJ M S₀ b) _ (firstRowInd (charts := charts) b' S₁ φ) hTh hT
    have h1 := listConcat_slide M k ((shoreKindCharts M).strCarrier (S₀ ++ [b])) (1 : Matrix XX XX ℂ)
      ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ legRowAction (charts := charts) φ) conjTranspose_one
      (BlockCommAll.one _ true)
    rw [glueConcat, rowBlk_transferLastAction, colBlk_firstLetterAction, transferLastRowInd_eq, ← Matrix.mul_assoc,
      h2, Matrix.mul_assoc, ← mul_kronecker_mul, h1, Matrix.one_kronecker_one, Matrix.mul_one, Matrix.mul_assoc,
      ← mul_kronecker_mul, Matrix.one_mul]
  rw [glueFine2, fine2_eq_sum_classes, kronecker_sum_right, Matrix.sum_mul, gluingFine2, Matrix.mul_sum]
  exact Finset.sum_congr rfl fun φ _ => hstep φ

/-- **The fine tests slide through the concatenations** (35c): `K₁ K₂ C = C K₁' K₂'`. -/
theorem glueFine_slide :
    glueFine1 M k S₀ b b' S₁ * glueFine2 M k S₀ b b' S₁ * glueConcat M k S₀ b b' S₁ =
      glueConcat M k S₀ b b' S₁ * gluingFine1 M k S₀ b b' S₁ * gluingFine2 M k S₀ b b' S₁ := by
  rw [Matrix.mul_assoc, glueFine2_slide, ← Matrix.mul_assoc, glueFine1_slide]

end Corner

end SymPlGH.Paper.Section15Steps
