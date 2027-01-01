module

public import SymPlGH.Paper.Section15PiecesT3_1572InsFactor
public import SymPlGH.Paper.Section15PiecesT3_1572InsTailCut

/-!
# Lemma 15.76 ((T3) insertion) at the family of Lemma 15.67(a): the inserted vectors in coordinates

For a string `T₁ T_I T₂` of pieces, the coordinates of its word split as `(a, c, d)` over `T₁`, `T_I` and `T₂`:

* `gapDrop_wsplit3`, `gapWeight_wsplit3`: `ι` drops the coordinate `c` and weighs it by the unit;
* `insVec_wsplit3`: the vector `(1 ⊗ x′ ⊗ 1) x` at `(a, c, d)` is the right action, through the word of `T₁`, of the
  coefficient of `x′` at `c` on the vector `x` at `d`.

Paper: Lemma 15.76, the proof.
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
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc


variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "cP" => R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "SC" => stringChartCore M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LC" => letterChart M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "UC" => stringChartU M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "B₀" => chartSlices M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Sl" => stringSlices M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "PBw" => passBlockDW M xfer roots conj keep positive d hpc


set_option quotPrecheck false in
set_option hygiene false in
local notation "σw" => wsplit M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "W3" => wsplit3 M xfer roots conj keep positive d hpc

/-! ### The insertion of the unit in coordinates -/

theorem gapDropI_wsplit {ι : Type} (T₂ : List ι) : ∀ (TI : List ι) (c : WL (zw TI.length)) (dd : WL (zw T₂.length)),
    gapDropI M xfer roots conj keep positive d hpc T₂ TI ((σw TI T₂).symm (c, dd)) = dd
  | [], _, _ => rfl
  | y :: TI, c, dd => by
    obtain ⟨⟨l, c'⟩, rfl⟩ := (zcons M xfer roots conj keep positive d hpc TI.length).surjective c
    rw [wsplit_symm_zcons]
    exact gapDropI_wsplit T₂ TI c' dd

theorem gapWeightI_wsplit {ι : Type} (u : (Z₀).L → ℂ) (T₂ : List ι) : ∀ (TI : List ι) (c : WL (zw TI.length))
    (dd : WL (zw T₂.length)),
    gapWeightI M xfer roots conj keep positive d hpc u T₂ TI ((σw TI T₂).symm (c, dd)) =
      stringUnitVec M xfer roots conj keep positive d hpc u TI.length c
  | [], _, _ => rfl
  | y :: TI, c, dd => by
    obtain ⟨⟨l, c'⟩, rfl⟩ := (zcons M xfer roots conj keep positive d hpc TI.length).surjective c
    rw [wsplit_symm_zcons]
    exact congrArg (u l * ·) (gapWeightI_wsplit u T₂ TI c' dd)

/-- **`ι` drops the coordinates of `T_I`.** -/
theorem gapDrop_wsplit3 {ι : Type} (TI T₂ : List ι) : ∀ (T₁ : List ι) (a : WL (zw T₁.length))
    (c : WL (zw TI.length)) (dd : WL (zw T₂.length)),
    gapDrop M xfer roots conj keep positive d hpc TI T₂ T₁ (W3 T₁ TI T₂ ((a, c), dd)) = (σw T₁ T₂).symm (a, dd)
  | [], _, c, dd => gapDropI_wsplit M xfer roots conj keep positive d hpc T₂ TI c dd
  | y :: T₁, a, c, dd => by
    obtain ⟨⟨l, a'⟩, rfl⟩ := (zcons M xfer roots conj keep positive d hpc T₁.length).surjective a
    change (l, gapDrop M xfer roots conj keep positive d hpc TI T₂ T₁ (W3 T₁ TI T₂ ((a', c), dd))) =
      zcons M xfer roots conj keep positive d hpc (T₁ ++ T₂).length (l, (σw T₁ T₂).symm (a', dd))
    rw [gapDrop_wsplit3 TI T₂ T₁ a' c dd]
    rfl

/-- **`ι` weighs the coordinates of `T_I` by the unit.** -/
theorem gapWeight_wsplit3 {ι : Type} (u : (Z₀).L → ℂ) (TI T₂ : List ι) : ∀ (T₁ : List ι) (a : WL (zw T₁.length))
    (c : WL (zw TI.length)) (dd : WL (zw T₂.length)),
    gapWeight M xfer roots conj keep positive d hpc u TI T₂ T₁ (W3 T₁ TI T₂ ((a, c), dd)) =
      stringUnitVec M xfer roots conj keep positive d hpc u TI.length c
  | [], _, c, dd => gapWeightI_wsplit M xfer roots conj keep positive d hpc u T₂ TI c dd
  | y :: T₁, a, c, dd => by
    obtain ⟨⟨l, a'⟩, rfl⟩ := (zcons M xfer roots conj keep positive d hpc T₁.length).surjective a
    exact gapWeight_wsplit3 u TI T₂ T₁ a' c dd

/-! ### The inserted vector in coordinates -/

set_option quotPrecheck false in
set_option hygiene false in
local notation "VC" => vecCol M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "WA" => wordAppend M xfer roots conj keep positive d hpc

/-- The inserted vector is the placement in the gap applied to the vector. -/
theorem insVec_eq_mulVec {ι : Type} (T₁ TI T₂ : List ι) (x : LL k (zw (T₁ ++ T₂).length) → ℂ)
    (x' : LL k (zw TI.length) → ℂ) :
    insVec M xfer roots conj keep positive d lxfer hpc R T₁ TI T₂ x x' =
      placeMid M xfer roots conj keep positive d lxfer hpc R T₁ TI T₂ (VC _ x') *ᵥ x := by
  have h : insVec M xfer roots conj keep positive d lxfer hpc R T₁ TI T₂ x x' =
      (placeMid M xfer roots conj keep positive d lxfer hpc R T₁ TI T₂ (VC _ x') * VC _ x) *ᵥ
        unitVecNil M xfer roots conj keep positive d lxfer hpc R := by
    funext p
    simp only [insVec, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, unitVecNil, Fintype.sum_unique]
    rfl
  rw [h, ← Matrix.mulVec_mulVec, vecCol_mulVec_unit]

/-- The coordinates of the word of `A (B C)` read along an equality of words, split at `A`. -/
theorem wordAppend_cast_zw3 {ι : Type} (B C : List ι) : ∀ (A : List ι)
    (h : zw (A ++ (B ++ C)).length = zw A.length ++ (zw B.length ++ zw C.length))
    (h' : zw (B ++ C).length = zw B.length ++ zw C.length) (V : WL (zw (A ++ (B ++ C)).length)),
    WA (zw A.length) (zw B.length ++ zw C.length) (Equiv.cast (congrArg WL h) V) =
      ((σw A (B ++ C) V).1, Equiv.cast (congrArg WL h') (σw A (B ++ C) V).2)
  | [], h, h', V => by
    have : h = h' := rfl
    subst this
    rfl
  | y :: A, h, h', V => by
    obtain ⟨⟨l, V'⟩, rfl⟩ := (zcons M xfer roots conj keep positive d hpc (A ++ (B ++ C)).length).surjective V
    have h₀ : zw (A ++ (B ++ C)).length = zw A.length ++ (zw B.length ++ zw C.length) := by
      simp only [zeroWord, List.length_append, List.replicate_add]
    have e1 : Equiv.cast (congrArg WL h) (zcons M xfer roots conj keep positive d hpc (A ++ (B ++ C)).length (l, V')) =
        ((l, Equiv.cast (congrArg WL h₀) V') : WL (Z₀ :: (zw A.length ++ (zw B.length ++ zw C.length)))) :=
      cast_wordL_cons_gap M xfer roots conj keep positive d hpc (Z₀) h₀ (congrArg WL h) l V'
    rw [e1]
    change WA (Z₀ :: zw A.length) (zw B.length ++ zw C.length) (l, Equiv.cast (congrArg WL h₀) V') = _
    rw [wordAppend_cons_apply, wordAppend_cast_zw3 B C A h₀ h' V']
    rfl

theorem wsplit_wsplit3 {ι : Type} (T₁ TI T₂ : List ι) (a : WL (zw T₁.length)) (c : WL (zw TI.length))
    (dd : WL (zw T₂.length)) :
    σw T₁ (TI ++ T₂) (W3 T₁ TI T₂ ((a, c), dd)) = (a, (σw TI T₂).symm (c, dd)) :=
  Equiv.apply_symm_apply (σw T₁ (TI ++ T₂)) (a, (σw TI T₂).symm (c, dd))

/-- The coordinates of the word of `A B` read along an equality of words with an empty middle, split at `A`. -/
theorem wordAppend_cast_zw2 {ι : Type} (A B : List ι)
    (h : zw (A ++ B).length = zw A.length ++ ([] ++ zw B.length)) (V : WL (zw (A ++ B).length)) :
    WA (zw A.length) ([] ++ zw B.length) (Equiv.cast (congrArg WL h) V) = σw A B V :=
  wordAppend_cast_zw M xfer roots conj keep positive d hpc B A h V

/-- **The vector `(1 ⊗ x′ ⊗ 1) x` in coordinates** (Lemma 15.76): at the coordinates `(a, c, d)` of the word of
`T₁ T_I T₂` it is the right action, through the word of `T₁`, of the coefficient `x′(·, c)` on the vector `x(·, a, d)`. -/
theorem insVec_wsplit3 {ι : Type} (T₁ TI T₂ : List ι) (x : LL k (zw (T₁ ++ T₂).length) → ℂ)
    (x' : LL k (zw TI.length) → ℂ) (i' : Fin k) (a : WL (zw T₁.length)) (c : WL (zw TI.length))
    (dd : WL (zw T₂.length)) :
    insVec M xfer roots conj keep positive d lxfer hpc R T₁ TI T₂ x x' (i', W3 T₁ TI T₂ ((a, c), dd)) =
      (SymPlGH.Paper.numberedRightAct (frobRegAlg R) (wordNumPass M xfer roots conj keep positive d lxfer hpc R T₁.length)
        (fun m => x' (m, c)) *ᵥ fun p => x (p.1, (σw T₁ T₂).symm (p.2, dd))) (i', a) := by
  have h3 := zeroWord_split3 M xfer roots conj keep positive d hpc T₁ TI T₂
  have h2 := zeroWord_split2 M xfer roots conj keep positive d hpc T₁ T₂
  have hI : zw (TI ++ T₂).length = zw TI.length ++ zw T₂.length := by
    simp only [zeroWord, List.length_append, List.replicate_add]
  have hent : ∀ (b : Fin k) (a₀ : WL (zw T₁.length)) (w₂ : WL (zw T₂.length)),
      liftWordProd M xfer roots conj keep positive d lxfer hpc R
          (1 : Matrix (LL k (zw T₁.length)) (LL k (zw T₁.length)) ℂ)
          (liftWordProd M xfer roots conj keep positive d lxfer hpc R (VC (zw TI.length) x')
            (1 : Matrix (LL k (zw T₂.length)) (LL k (zw T₂.length)) ℂ))
          (i', Equiv.cast (congrArg WL h3) (W3 T₁ TI T₂ ((a, c), dd)))
          (b, Equiv.cast (congrArg WL h2) ((σw T₁ T₂).symm (a₀, w₂))) =
        if dd = w₂ then
          ((R.carrierPass (liftWordCarrier M xfer roots conj keep positive d lxfer hpc (zw T₁.length)))ᴴ *
            ((1 : Matrix (WL (zw T₁.length)) (WL (zw T₁.length)) ℂ) ⊗ₖ rightMulR (frobRegAlg R) fun m => x' (m, c)) *
            R.carrierPass (liftWordCarrier M xfer roots conj keep positive d lxfer hpc (zw T₁.length))) (i', a) (b, a₀)
        else 0 := by
    intro b a₀ w₂
    rw [liftWordProd_one_left_apply, wordAppend_cast_zw3 M xfer roots conj keep positive d hpc TI T₂ T₁ h3 hI,
      wordAppend_cast_zw2 M xfer roots conj keep positive d hpc T₁ T₂ h2, wsplit_wsplit3, Equiv.apply_symm_apply]
    have hG : ∀ b₁ b₂, liftWordProd M xfer roots conj keep positive d lxfer hpc R (VC (zw TI.length) x')
        (1 : Matrix (LL k (zw T₂.length)) (LL k (zw T₂.length)) ℂ)
        (b₁, Equiv.cast (congrArg WL hI) ((σw TI T₂).symm (c, dd))) (b₂, w₂) =
        rightMulR (frobRegAlg R) (fun m => x' (m, c)) b₁ b₂ * if dd = w₂ then 1 else 0 := by
      intro b₁ b₂
      rw [liftWordProd_one_right_apply, wordAppend_cast_zw M xfer roots conj keep positive d hpc T₂ TI hI,
        Equiv.apply_symm_apply]
      congr 1
      simp only [vecCol, Matrix.of_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
        Matrix.one_apply, leftMulR, rightMulR, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      done
    dsimp only
    simp only [hG]
    split_ifs with hd
    · simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, mul_one, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₂ _ => ?_
      rw [Finset.sum_eq_single y]
      · simp only [if_true]
      · intro y' _ hy'
        simp [hy']
      · simp
    · simp only [mul_zero, zero_mul, Finset.sum_const_zero]
  rw [insVec_eq_mulVec, numberedRightAct_eq_conj]
  simp only [placeMid, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Fintype.sum_prod_type]
  rw [liftCast_mk M xfer roots conj keep positive d hpc h3]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← (σw T₁ T₂).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a₀ _ => ?_
  have e1 : ∀ w₂ : WL (zw T₂.length),
      liftWordProd M xfer roots conj keep positive d lxfer hpc R
          (1 : Matrix (LL k (zw T₁.length)) (LL k (zw T₁.length)) ℂ)
          (liftWordProd M xfer roots conj keep positive d lxfer hpc R (VC (zw TI.length) x')
            (1 : Matrix (LL k (zw T₂.length)) (LL k (zw T₂.length)) ℂ))
          (i', Equiv.cast (congrArg WL h3) (W3 T₁ TI T₂ ((a, c), dd)))
          (liftCast M xfer roots conj keep positive d hpc h2 (b, (σw T₁ T₂).symm (a₀, w₂))) *
        x (b, (σw T₁ T₂).symm (a₀, w₂)) =
      if dd = w₂ then
        ((R.carrierPass (liftWordCarrier M xfer roots conj keep positive d lxfer hpc (zw T₁.length)))ᴴ *
          ((1 : Matrix (WL (zw T₁.length)) (WL (zw T₁.length)) ℂ) ⊗ₖ rightMulR (frobRegAlg R) fun m => x' (m, c)) *
          R.carrierPass (liftWordCarrier M xfer roots conj keep positive d lxfer hpc (zw T₁.length))) (i', a) (b, a₀) *
            x (b, (σw T₁ T₂).symm (a₀, dd))
      else 0 := by
    intro w₂
    rw [liftCast_mk M xfer roots conj keep positive d hpc h2, hent]
    split_ifs with hd
    · rw [hd]
    · rw [zero_mul]
  rw [Finset.sum_congr rfl fun w₂ _ => e1 w₂, Finset.sum_ite_eq]
  simp

end SymPlGH.Paper.Section15Steps
