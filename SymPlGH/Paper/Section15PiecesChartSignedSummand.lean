module

public import SymPlGH.Paper.Section15PiecesChartSignedUnit
public import SymPlGH.Paper.Section15PiecesChartSingleMap

/-!
# The numbered summand of the grade-zero algebra is a left multiplication, in the calculus

At the family of Lemma 15.67(a), the numbered summand `𝔭_i` on `𝒩 ⊗ 𝔄̲` (the opened projection of the label `i` of the
centre acting on `𝔄̲` by its multiplication through the inclusion of the centre) is the product of `𝔄̲` after its
value `p̂_i = 𝔭_i û` on the unit, placed before the identity: `𝔭_i = m̲ (p̂_i ⊗_𝒩 1)`.

* `zeroAlgSummandWord`: the numbered summand on the one-letter word `[𝔄]`;
* `zeroAlgSummand_eq_mul_unit`: **`𝔭_i = m̲ (𝔭_i û ⊗_𝒩 1)`**.

Paper: Lemma 15.72(ii), Step 8 (the summands `𝔭_i 𝔄` of the grade-zero algebra); Lemmas 15.58, 15.63.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Codes (placeSlice)
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "mA" => (zeroAlgCode M xfer roots conj keep positive d hpc).m

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-- **The numbered summand `𝔭_i` on the one-letter word `[𝔄]`.** -/
def zeroAlgSummandWord (i : Cs.X centreSortJ) : Matrix (LL k [BA]) (LL k [BA]) ℂ :=
  (zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i).submatrix
    (chartSingleLift M xfer roots conj keep positive d hpc k (BA))
    (chartSingleLift M xfer roots conj keep positive d hpc k (BA))

/-- The entries of the numbered summand: `Σ_h z_h^* ⊗ (Σ_l ι(l, h) m(· ; l, ·))`. -/
theorem zeroAlgSummand_apply (i : Cs.X centreSortJ) (n' n : Fin k) (g x : (BA).L) :
    zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i (n', g) (n, x) =
      ∑ h, (R.z centreSortJ h i)ᴴ n' n *
        ∑ l, zeroAlgInclL M xfer roots conj keep positive d hpc l h * mA g (l, x) := by
  simp only [zeroAlgSummand, SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.Coords.FrameResolution.openedProj,
    Matrix.sum_apply, Matrix.kroneckerMap_apply, placeSlice, Matrix.submatrix_apply, id, centreZeroAlgActF,
    centreZeroAlgAct, actionThrough, Matrix.of_apply]

/-- The entries of the product on the words. -/
theorem zeroMulWord_apply (g a b : (BA).L) :
    zeroMulWord M xfer roots conj keep positive d hpc (g, ()) (a, b, ()) = mA g (a, b) := by
  show (bundleProductMap M xfer roots conj keep positive d hpc (BA) (zeroAlgU M xfer roots conj keep positive d hpc)
      (zeroAlgMl M xfer roots conj keep positive d hpc) ⊗ₖ (1 : Matrix (WL []) (WL []) ℂ)) (g, ()) ((a, b), ()) = _
  rw [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one]

/-- The entries of the unit on the words. -/
theorem zeroUnitCol_apply (c : (BA).L) (u : WL []) :
    zeroUnitCol M xfer roots conj keep positive d hpc (c, ()) u =
      (zeroAlgCode M xfer roots conj keep positive d hpc).η c () := rfl

/-- **The right unit law of `𝔄̲`** in entries: `Σ_c m(a; l, c) η(c) = [a = l]`. -/
theorem zeroAlg_rightUnit_apply (a l : (BA).L) :
    ∑ c, mA a (l, c) * (zeroAlgCode M xfer roots conj keep positive d hpc).η c () = if a = l then 1 else 0 := by
  have h := congrFun (congrFun (zeroAlgCode M xfer roots conj keep positive d hpc).supp.rightUnit a) l
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at h
  rw [show (if a = l then (1 : ℂ) else 0) = (zeroAlgCode M xfer roots conj keep positive d hpc).P a l by
    rw [show (zeroAlgCode M xfer roots conj keep positive d hpc).P = 1 from rfl, Matrix.one_apply], ← h]
  simp only [SymPlGH.CopyPartition.insertRightUnit, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, id,
    ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-! ### Left multiplications on the words, generically -/

section Generic

variable (B : LiftObj M xfer roots conj keep positive d hpc) (U : Matrix (B.L × B.L) (B.juxt B).L ℂ)
  (ml : Matrix B.L (B.juxt B).L ℂ) (η : B.L → ℂ) {H : Type} [Fintype H] (ι : Matrix B.L H ℂ)
  (Z : H → Matrix (Fin k) (Fin k) ℂ)

/-- A left multiplication through `ι` with numbered coefficients: `Σ_h Z_h ⊗ (Σ_l ι(l, h) m(·; l, ·))`. -/
def leftMulNum : Matrix (Fin k × B.L) (Fin k × B.L) ℂ :=
  Matrix.of fun p r => ∑ h, Z h p.1 r.1 * ∑ l, ι l h * bundleProductMap M xfer roots conj keep positive d hpc B U ml p.2 (l, r.2)

/-- Its value on the unit: `Σ_h Z_h ⊗ ι(·, h)`. -/
theorem leftMulNum_unit_apply
    (hη : ∀ a l, ∑ c, bundleProductMap M xfer roots conj keep positive d hpc B U ml a (l, c) * η c =
      if a = l then 1 else 0) (n' n : Fin k) (a : B.L) (u : WL []) :
    ((leftMulNum M xfer roots conj keep positive d hpc B U ml ι Z).submatrix
        (chartSingleLift M xfer roots conj keep positive d hpc k B) (chartSingleLift M xfer roots conj keep positive d hpc k B) *
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ singleCol M xfer roots conj keep positive d hpc B η)) (n', (a, ())) (n, u) =
      ∑ h, Z h n' n * ι a h := by
  rw [Matrix.mul_apply]
  erw [Fintype.sum_prod_type]
  have hs : ∀ (x : Fin k) (F : WL [B] → ℂ), ∑ y, F y = ∑ c : B.L, F (c, PUnit.unit) := fun x F => by
    change ∑ y : B.L × PUnit, F y = _
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ => Fintype.sum_unique _
  rw [Finset.sum_congr rfl (fun x _ => hs x _)]
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, singleCol, Matrix.of_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  change ∑ c, leftMulNum M xfer roots conj keep positive d hpc B U ml ι Z (n', a) (n, c) * η c = _
  simp only [leftMulNum, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum, hη, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- The entries of the bundled product on the words. -/
theorem prodWord_apply (g a b : B.L) :
    prodWord M xfer roots conj keep positive d hpc B U ml (g, ()) (a, b, ()) =
      bundleProductMap M xfer roots conj keep positive d hpc B U ml g (a, b) := by
  show (bundleProductMap M xfer roots conj keep positive d hpc B U ml ⊗ₖ (1 : Matrix (WL []) (WL []) ℂ))
    (g, ()) ((a, b), ()) = _
  rw [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one]

/-- **A left multiplication is the product after its value on the unit**: `L = m̲ (L û ⊗_𝒩 1)`. -/
theorem leftMulNum_eq_mul_unit
    (hη : ∀ a l, ∑ c, bundleProductMap M xfer roots conj keep positive d hpc B U ml a (l, c) * η c =
      if a = l then 1 else 0) :
    (leftMulNum M xfer roots conj keep positive d hpc B U ml ι Z).submatrix
        (chartSingleLift M xfer roots conj keep positive d hpc k B) (chartSingleLift M xfer roots conj keep positive d hpc k B) =
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ prodWord M xfer roots conj keep positive d hpc B U ml) *
        (show Matrix (LL k [B, B]) (LL k [B]) ℂ from liftWordProd M xfer roots conj keep positive d lxfer hpc R
          ((leftMulNum M xfer roots conj keep positive d hpc B U ml ι Z).submatrix
              (chartSingleLift M xfer roots conj keep positive d hpc k B)
              (chartSingleLift M xfer roots conj keep positive d hpc k B) *
            ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ singleCol M xfer roots conj keep positive d hpc B η))
          (1 : Matrix (LL k [B]) (LL k [B]) ℂ)) := by
  ext ⟨n', g, ⟨⟩⟩ ⟨n, x, ⟨⟩⟩
  rw [Matrix.mul_apply]
  erw [Fintype.sum_prod_type]
  have hs : ∀ F : WL [B, B] → ℂ, ∑ y, F y = ∑ a : B.L, ∑ b : B.L, F (a, b, PUnit.unit) := fun F => by
    change ∑ y : B.L × (B.L × PUnit), F y = _
    simp only [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Fintype.sum_unique _
  rw [Finset.sum_congr rfl (fun x _ => hs _)]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, prodWord_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single n' (fun b _ hb => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
    if_neg (Ne.symm hb)) (by simp)]
  have hY : ∀ a b : B.L, liftWordProd M xfer roots conj keep positive d lxfer hpc R
      ((leftMulNum M xfer roots conj keep positive d hpc B U ml ι Z).submatrix
          (chartSingleLift M xfer roots conj keep positive d hpc k B)
          (chartSingleLift M xfer roots conj keep positive d hpc k B) *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ singleCol M xfer roots conj keep positive d hpc B η))
      (1 : Matrix (LL k [B]) (LL k [B]) ℂ) (n', a, b, PUnit.unit) (n, x, PUnit.unit) =
      (∑ h, Z h n' n * ι a h) * (if b = x then 1 else 0) := by
    intro a b
    erw [liftWordProd_one_right_apply]
    erw [leftMulNum_unit_apply M xfer roots conj keep positive d hpc B U ml η ι Z hη]
    congr 1
    by_cases hb : b = x
    · subst hb; rw [if_pos rfl]; exact if_pos rfl
    · rw [if_neg hb]
      exact if_neg fun h => hb (congrArg Prod.fst h)
  have hR : (∑ a : B.L, ∑ b : B.L, if n' = n' then bundleProductMap M xfer roots conj keep positive d hpc B U ml g (a, b) *
      liftWordProd M xfer roots conj keep positive d lxfer hpc R
      ((leftMulNum M xfer roots conj keep positive d hpc B U ml ι Z).submatrix
          (chartSingleLift M xfer roots conj keep positive d hpc k B)
          (chartSingleLift M xfer roots conj keep positive d hpc k B) *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ singleCol M xfer roots conj keep positive d hpc B η))
      (1 : Matrix (LL k [B]) (LL k [B]) ℂ) (n', a, b, PUnit.unit) (n, x, PUnit.unit) else 0) =
      ∑ a : B.L, bundleProductMap M xfer roots conj keep positive d hpc B U ml g (a, x) * ∑ h, Z h n' n * ι a h := by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [if_pos rfl, hY, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  erw [hR]
  change ∑ h, Z h n' n * ∑ l, ι l h * bundleProductMap M xfer roots conj keep positive d hpc B U ml g (l, x) = _
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun h _ => by ring

/-- A matrix with the entries of a left multiplication with numbered coefficients is that left multiplication. -/
theorem eq_leftMulNum {Pm : Matrix (Fin k × B.L) (Fin k × B.L) ℂ}
    (hP : ∀ n' g n x, Pm (n', g) (n, x) = ∑ h, Z h n' n * ∑ l, ι l h *
      bundleProductMap M xfer roots conj keep positive d hpc B U ml g (l, x)) :
    Pm = leftMulNum M xfer roots conj keep positive d hpc B U ml ι Z := by
  ext ⟨n', g⟩ ⟨n, x⟩
  rw [hP]
  rfl

end Generic

/-- **`𝔭_i = m̲ (𝔭_i û ⊗_𝒩 1)`** on the words: the numbered summand of `𝔄̲` is the product after its value on the
unit, placed before the identity. -/
theorem zeroAlgSummandWord_eq_mul_unit (i : Cs.X centreSortJ) :
    zeroAlgSummandWord M xfer roots conj keep positive d lxfer hpc R i =
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroMulWord M xfer roots conj keep positive d hpc) *
        (show Matrix (LL k [BA, BA]) (LL k [BA]) ℂ from liftWordProd M xfer roots conj keep positive d lxfer hpc R
          (zeroAlgSummandWord M xfer roots conj keep positive d lxfer hpc R i *
            ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroUnitCol M xfer roots conj keep positive d hpc))
          (1 : Matrix (LL k [BA]) (LL k [BA]) ℂ)) := by
  have hA : ∀ n' g n x, zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i (n', g) (n, x) =
      ∑ h : ((Fp).code centreSortJ).H, (R.z centreSortJ h i)ᴴ n' n * ∑ l : (BA).L,
        zeroAlgInclL M xfer roots conj keep positive d hpc l h *
          bundleProductMap M xfer roots conj keep positive d hpc (BA) (zeroAlgU M xfer roots conj keep positive d hpc)
            (zeroAlgMl M xfer roots conj keep positive d hpc) g (l, x) := by
    intro n' g n x
    simp only [zeroAlgSummand, SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.Coords.FrameResolution.openedProj,
      Matrix.sum_apply, Matrix.kroneckerMap_apply, placeSlice, Matrix.submatrix_apply, id, centreZeroAlgActF,
      centreZeroAlgAct, actionThrough, Matrix.of_apply]
  have hP := eq_leftMulNum M xfer roots conj keep positive d hpc (BA) (zeroAlgU M xfer roots conj keep positive d hpc)
    (zeroAlgMl M xfer roots conj keep positive d hpc) (H := ((Fp).code centreSortJ).H)
    (zeroAlgInclL M xfer roots conj keep positive d hpc)
    (fun h => (R.z centreSortJ h i)ᴴ) (Pm := zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R i) hA
  have h := leftMulNum_eq_mul_unit M xfer roots conj keep positive d lxfer hpc R (BA)
    (zeroAlgU M xfer roots conj keep positive d hpc) (zeroAlgMl M xfer roots conj keep positive d hpc)
    (bundleUnitVecL M xfer roots conj keep positive d hpc (BA) (zeroAlgFl M xfer roots conj keep positive d hpc))
    (H := ((Fp).code centreSortJ).H) (zeroAlgInclL M xfer roots conj keep positive d hpc)
    (fun h => (R.z centreSortJ h i)ᴴ) (zeroAlg_rightUnit_apply M xfer roots conj keep positive d hpc)
  rw [← hP] at h
  exact h

end SymPlGH.Paper.Section15Steps
