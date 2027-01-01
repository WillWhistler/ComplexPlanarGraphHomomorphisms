module

public import SymPlGH.Assembly.CellsReadersActionOfLegs
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsLeftDiag
public import SymPlGH.Evaluation.Odd.Record.CompJSourcePair
public import SymPlGH.Evaluation.Odd.Codes.FrobPlaceCompress
public import SymPlGH.Evaluation.Odd.Codes.CoordMidCopyBasis
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The comparison codes on pin-summed sub-codes act by places through the rescaled legs (Lemma 15.17)

Lemma 15.17 (the opening of a code is one copy: the sum of its transported lifts; the action of the comparison
code on the pair by the legs) and Section 13.

The sub-code of a comparison code on an isometry `v` into its range has product `κ vᴴ m (v ⊗ v)` and unit
`κ⁻¹ vᴴ η` (`cellDiagCode_mR`, `cellDiagCode_ηR`); its opened word is that of the code with the isometry `emb v`,
and its half-passages are those of the code read through `v`. So the passage of the sub-code through the first letter
of the pair is that of the code read through `v` (`pairFirst_block_compress`), the range `v vᴴ` being kept by it
(`pairFirst_keep`), and the passed partition of the action of the coordinates on the sub-code is that on the code read
through `v` (`refPassedPartition_compress_blocks`). With `FrobCode.mul_keptCompress` and
`FrobCode.unit_keptCompress` the product and unit laws of the slices pass to the sub-codes at `κ c`, given that the
ranges are closed under the product and contain the unit; the sub-codes being COPY in a unitary, the dagger law follows
from the Gram law of their point actions (`coordMidSlice_dagger_of_copyBasis`): **the sub-codes act by places through
`κ c` times the legs** (`RNatCell.jScaledPlaceActionsAt_diag`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd Word
open scoped Kronecker

/-! ### Passed partitions read through an isometry -/

section Generic

variable {X H K' Y₁ Y₂ : Type} [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H] [Fintype K']
  [DecidableEq K'] [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]

/-- The block of a passage read through an isometry: `(1 ⊗ vᴴ) T (v ⊗ 1)` has the blocks
`Σ v̄_(h l) v_(h' x) T_(h h')`. -/
theorem passageBlock_compress_adj (T : Matrix (Y₁ × H) (H × Y₁) ℂ) (v : Matrix H K' ℂ) (l x : K') :
    passageBlock (((1 : Matrix Y₁ Y₁ ℂ) ⊗ₖ vᴴ) * T * (v ⊗ₖ (1 : Matrix Y₁ Y₁ ℂ))) l x =
      ∑ h, ∑ h', (star (v h l) * v h' x) • passageBlock T h h' := by
  rw [show ((1 : Matrix Y₁ Y₁ ℂ) ⊗ₖ vᴴ) = ((1 : Matrix Y₁ Y₁ ℂ) ⊗ₖ v)ᴴ by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]]
  ext y y'
  simp only [passageBlock, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]
  simp only [apply_ite star, star_zero, ite_mul, zero_mul]
  rw [Finset.sum_comm, Finset.sum_eq_single y (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ _) h)]
  simp only [ite_true]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The action of a point in the middle read through an isometry. -/
theorem middleAction_compress (emb : Matrix X H ℂ) (v : Matrix H K' ℂ) (Act : X → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)
    (l : K') : middleAction (emb * v) Act l = ∑ h, v h l • middleAction emb Act h := by
  unfold middleAction
  simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

/-- The passed partition is linear in a scalar multiple of the cell matrices. -/
theorem refPassedPartition_smul (S : Matrix (Y₁ × H) (H × Y₁) ℂ) (a : ℂ) (M : H → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)
    (x : H) : refPassedPartition S id (fun l => a • M l) x = a • refPassedPartition S id M x := by
  unfold refPassedPartition
  simp only [Finset.smul_sum, Matrix.smul_mul]

/-- Matrix multiplication distributes over a linear combination tensored with the identity. -/
theorem mul_sum_smul_kron (M : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) {ι : Type} [Fintype ι] (c : ι → ℂ)
    (B : ι → Matrix Y₁ Y₁ ℂ) :
    M * ((∑ i, c i • B i) ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) = ∑ i, c i • (M * (B i ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))) := by
  rw [sum_kronecker_place, Matrix.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.smul_kronecker, Matrix.mul_smul]

/-- **The passed partition on a range kept by the passage, read through its isometry** (Lemma 15.17): for a passage `S`
keeping `v vᴴ` and the passage `S'` read through `v`, the passed partition at `x` of the action in the middle read
through `emb v` is `Σ_h v_(h x)` times the passed partition at `h` of the action read through `emb`. -/
theorem refPassedPartition_compress_blocks (emb : Matrix X H ℂ) (v : Matrix H K' ℂ)
    (Act : X → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) (S : Matrix (Y₁ × H) (H × Y₁) ℂ) (S' : Matrix (Y₁ × K') (K' × Y₁) ℂ)
    (hS' : ∀ l x, passageBlock S' l x = ∑ h, ∑ h', (star (v h l) * v h' x) • passageBlock S h h')
    (hkeep : ∀ a b, ∑ w, (v * vᴴ) w b • passageBlock S a w = ∑ w, (v * vᴴ) a w • passageBlock S w b)
    (hQv : v * vᴴ * v = v) (x : K') :
    refPassedPartition S' id (middleAction (emb * v) Act) x =
      ∑ h, v h x • refPassedPartition S id (middleAction emb Act) h := by
  have hQv' : ∀ w, ∑ h', (v * vᴴ) w h' * v h' x = v w x := fun w => by rw [← Matrix.mul_apply, hQv]
  have key : ∀ h, ∑ l, v h l • passageBlock S' l x = ∑ w, v w x • passageBlock S h w := fun h => by
    calc ∑ l, v h l • passageBlock S' l x
        = ∑ l, v h l • ∑ h₁, ∑ h', (star (v h₁ l) * v h' x) • passageBlock S h₁ h' := by simp only [hS']
      _ = ∑ h₁, ∑ h', (∑ l, v h l * (star (v h₁ l) * v h' x)) • passageBlock S h₁ h' := by
          simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun h₁ _ => Finset.sum_comm
      _ = ∑ h₁, ∑ h', ((v * vᴴ) h h₁ * v h' x) • passageBlock S h₁ h' := by
          refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h' _ => ?_
          rw [Matrix.mul_apply, Finset.sum_mul]
          simp only [conjTranspose_apply]
          refine congrArg (fun t => t • _) ?_
          exact Finset.sum_congr rfl fun l _ => by ring
      _ = ∑ h', v h' x • ∑ h₁, (v * vᴴ) h h₁ • passageBlock S h₁ h' := by
          rw [Finset.sum_comm]
          simp only [Finset.smul_sum, smul_smul]
          exact Finset.sum_congr rfl fun h' _ => Finset.sum_congr rfl fun h₁ _ => by rw [mul_comm]
      _ = ∑ h', v h' x • ∑ w, (v * vᴴ) w h' • passageBlock S h w := by
          simp only [hkeep]
      _ = ∑ w, (∑ h', (v * vᴴ) w h' * v h' x) • passageBlock S h w := by
          simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun h' _ => by rw [mul_comm]
      _ = ∑ w, v w x • passageBlock S h w := by simp only [hQv']
  unfold refPassedPartition
  simp only [id, middleAction_compress, Finset.sum_mul, smul_mul_assoc]
  rw [Finset.sum_comm]
  have e : ∀ h, ∑ l, v h l • (middleAction emb Act h * (passageBlock S' l x ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))) =
      middleAction emb Act h * ((∑ l, v h l • passageBlock S' l x) ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) := fun h =>
    (mul_sum_smul_kron _ _ _).symm
  simp only [e, key, mul_sum_smul_kron, Finset.smul_sum]
  rw [Finset.sum_comm]

end Generic
/-! ### The first letter of the pair of a sub-code -/

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

section Family

variable {τ : Type} [Fintype τ] [DecidableEq τ]

/-- The passage of a new code through the left letter of grade `−1` is its half-passage at that grade. -/
theorem leftNegOne_block {Dt : τ → OpenedCode S} (L : CrossLaws Dt) (J : τ) (l h : (Dt J).code.H) :
    passageBlock ((chargedSel period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W'
      (Charged.chargeOf period (Charged.dletter period false Degree.negOne))).pass (Sum.inr J)) l h =
      passageBlock ((Dt J).passW ⟨_, Charged.isKeptGrade_val period (Charged.isKeptD_negOne period false)⟩) l h := by
  have hl : (Charged.letterEquiv period (Charged.chargeOf period (Charged.dletter period false Degree.negOne))).1 =
      false := by
    rw [Charged.chargeOf_dletter]
    unfold Charged.letter
    rw [Equiv.apply_symm_apply]
  rw [(openedNewCodes Dt L).chargedSel_pass_inr _ (Charged.isKeptD_negOne period false) J]
  unfold chargedSel
  simp only [hl, Bool.false_eq_true, ite_false]
  rw [(openedNewCodes Dt L).passW'_kept ⟨_, Charged.isKeptGrade_val period (Charged.isKeptD_negOne period false)⟩]
  rfl

variable (D) in
/-- The unitary of the grade of the first letter of the pair of the second fused letter. -/
abbrev pairOneU : Matrix (Fin q) (Fin q) ℂ :=
  srcMat D (Charged.keptGradeOf period (Charged.chargeOf period (Charged.dletter period true Degree.one))
    (Charged.isKeptD_one period true))

/-- The passage of a new code through the first letter of the pair of a fused letter is its half-passage at the
left grade `−1`, read along the unitary of the grade at the second fused letter. -/
theorem pairFirst_block_eq (M : pair.ShoreMatrices C finite S.charts) {Dt : τ → OpenedCode S} (L : CrossLaws Dt)
    (hV : ∀ t m, (Dt t).passV m = restrictProbePassage (srcMat D m) ((Dt t).passW m)) (J : τ) (j : Fin 2)
    (l h : (Dt J).code.H) :
    passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass (Sum.inr J)) l h =
      (if j = 0 then 1 else pairOneU (period := period) D)ᴴ *
        passageBlock ((Dt J).passW ⟨_, Charged.isKeptGrade_val period (Charged.isKeptD_negOne period false)⟩) l h *
          (if j = 0 then 1 else pairOneU (period := period) D) := by
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  rcases hj with rfl | rfl
  · simp only [ite_true, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    exact leftNegOne_block L J l h
  · simp only [show (1 : Fin 2) ≠ 0 by decide, ite_false]
    rw [pairOneFirst_block L M hV (Sum.inr J) l h, leftNegOne_block L J l h]

/-- **The passage of a sub-code through the first letter of the pair is that of the code read through its
isometry**, when its half-passages are those of the code read through it. -/
theorem pairFirst_block_compress (M : pair.ShoreMatrices C finite S.charts) {Dt Dt' : τ → OpenedCode S}
    (L : CrossLaws Dt) (L' : CrossLaws Dt') (J : τ) (v : Matrix (Dt' J).code.H (Dt J).code.H ℂ)
    (hV : ∀ t m, (Dt t).passV m = restrictProbePassage (srcMat D m) ((Dt t).passW m))
    (hV' : ∀ t m, (Dt' t).passV m = restrictProbePassage (srcMat D m) ((Dt' t).passW m))
    (hW : ∀ m, (Dt J).passW m =
      ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ vᴴ) * (Dt' J).passW m * (v ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)))
    (j : Fin 2) (l x : (Dt J).code.H) :
    passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass (Sum.inr J)) l x =
      ∑ h, ∑ h', (star (v h l) * v h' x) •
        passageBlock ((pairFirstCarrier period (openedNewCodes Dt' L').V' (openedNewCodes Dt' L').W' j).pass
          (Sum.inr J)) h h' := by
  rw [pairFirst_block_eq M L hV J j l x, hW, passageBlock_compress_adj]
  simp only [pairFirst_block_eq M L' hV' J j, Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_smul, Matrix.smul_mul]

/-- **The first letter of the pair keeps the range kept by the half-passages.** -/
theorem pairFirst_keep (M : pair.ShoreMatrices C finite S.charts) {Dt' : τ → OpenedCode S} (L' : CrossLaws Dt')
    (J : τ) (Q : Matrix (Dt' J).code.H (Dt' J).code.H ℂ)
    (hV' : ∀ t m, (Dt' t).passV m = restrictProbePassage (srcMat D m) ((Dt' t).passW m))
    (hk : ∀ m, MatrixPassNatural ((Dt' J).passW m) ((Dt' J).passW m) Q) (j : Fin 2) (a b : (Dt' J).code.H) :
    ∑ w, Q w b • passageBlock ((pairFirstCarrier period (openedNewCodes Dt' L').V' (openedNewCodes Dt' L').W' j).pass
        (Sum.inr J)) a w =
      ∑ w, Q a w • passageBlock ((pairFirstCarrier period (openedNewCodes Dt' L').V' (openedNewCodes Dt' L').W' j).pass
        (Sum.inr J)) w b := by
  have hkb := (matrixPassNatural_iff_block _ _ _).1
    (hk ⟨_, Charged.isKeptGrade_val period (Charged.isKeptD_negOne period false)⟩) a b
  simp only [pairFirst_block_eq M L' hV' J j]
  generalize (if j = 0 then (1 : Matrix (Fin q) (Fin q) ℂ) else pairOneU (period := period) D) = U
  calc _ = Uᴴ * (∑ w, Q w b • passageBlock ((Dt' J).passW
          ⟨_, Charged.isKeptGrade_val period (Charged.isKeptD_negOne period false)⟩) a w) * U := by
        simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    _ = Uᴴ * (∑ w, Q a w • passageBlock ((Dt' J).passW
          ⟨_, Charged.isKeptGrade_val period (Charged.isKeptD_negOne period false)⟩) w b) * U := by rw [hkb]
    _ = _ := by simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

end Family

/-! ### The sub-code of a comparison code -/

section Diag

open SymPlGH.Evaluation.Odd.Detectors.Alpha

variable {Y : RNatCell S C finite}

open scoped Notation.LObjY Notation.AlphY

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} {K : CellWordCode Y U e mu u}
  {Pi : aread (AlphY).obj U ⟶ aread (AlphY).obj U} {Pw : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom} {k : ℕ}

/-- The isometry of the sub-code data in the coordinates of the code on its range. -/
abbrev CellDiagData.vR (Dd : CellDiagData Y K Pw k) : Matrix K.codeR.H (Fin k) ℂ := Dd.v

/-- **The product of the sub-code is the product of the code read through its isometry, rescaled by `κ`.** -/
theorem cellDiagCode_mR (Dd : CellDiagData Y K Pw k) :
    (cellDiagCode Dd).m = Dd.κ • (Dd.vRᴴ * K.codeR.m * (Dd.vR ⊗ₖ Dd.vR)) := by
  show Dd.vᴴ * (Dd.v * (Dd.κ • (Dd.Dmᴴ * K.code.m * (Dd.Dm ⊗ₖ Dd.Dm))) * (Dd.vᴴ ⊗ₖ Dd.vᴴ)) * (Dd.v ⊗ₖ Dd.v) =
    Dd.κ • (Dd.vᴴ * (K.rangeIsoᴴ * K.code.m * (K.rangeIso ⊗ₖ K.rangeIso)) * (Dd.v ⊗ₖ Dd.v))
  rw [Dd.v_mul]
  have e1 : Dd.vᴴ * Dd.v = 1 := Dd.v_iso
  have e2 : (Dd.vᴴ ⊗ₖ Dd.vᴴ) * (Dd.v ⊗ₖ Dd.v) = 1 := by
    rw [← Matrix.mul_kronecker_mul, e1, Matrix.one_kronecker_one]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [e2, Matrix.mul_one, ← Matrix.mul_assoc Dd.vᴴ Dd.v, e1, Matrix.one_mul]

/-- **The unit of the sub-code is the unit of the code read through its isometry, rescaled by `κ⁻¹`.** -/
theorem cellDiagCode_ηR (Dd : CellDiagData Y K Pw k) :
    (cellDiagCode Dd).η = Dd.κ⁻¹ • (Dd.vRᴴ * K.codeR.η) := by
  show Dd.vᴴ * (Dd.v * (Dd.κ⁻¹ • (Dd.Dmᴴ * K.code.η))) = Dd.κ⁻¹ • (Dd.vᴴ * (K.rangeIsoᴴ * K.code.η))
  rw [Dd.v_unit, Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc, Dd.v_iso, Matrix.one_mul]

/-- **A range of the code closed under its product is closed in the coordinates of the range.** -/
theorem CellDiagData.vR_closed (Dd : CellDiagData Y K Pw k)
    (hcl : Dd.Dm * Dd.Dmᴴ * K.code.m * (Dd.Dm ⊗ₖ Dd.Dm) = K.code.m * (Dd.Dm ⊗ₖ Dd.Dm)) :
    Dd.vR * Dd.vRᴴ * K.codeR.m * (Dd.vR ⊗ₖ Dd.vR) = K.codeR.m * (Dd.vR ⊗ₖ Dd.vR) := by
  show Dd.v * Dd.vᴴ * (K.rangeIsoᴴ * K.code.m * (K.rangeIso ⊗ₖ K.rangeIso)) * (Dd.v ⊗ₖ Dd.v) =
    K.rangeIsoᴴ * K.code.m * (K.rangeIso ⊗ₖ K.rangeIso) * (Dd.v ⊗ₖ Dd.v)
  have hk : (K.rangeIso ⊗ₖ K.rangeIso) * (Dd.v ⊗ₖ Dd.v) = Dd.Dm ⊗ₖ Dd.Dm := by
    rw [← Matrix.mul_kronecker_mul, Dd.w_v]
  have hv : Dd.v = K.rangeIsoᴴ * Dd.Dm := rfl
  calc Dd.v * Dd.vᴴ * (K.rangeIsoᴴ * K.code.m * (K.rangeIso ⊗ₖ K.rangeIso)) * (Dd.v ⊗ₖ Dd.v)
      = Dd.v * (Dd.vᴴ * K.rangeIsoᴴ) * K.code.m * ((K.rangeIso ⊗ₖ K.rangeIso) * (Dd.v ⊗ₖ Dd.v)) := by
        simp only [Matrix.mul_assoc]
    _ = K.rangeIsoᴴ * (Dd.Dm * Dd.Dmᴴ * K.code.m * (Dd.Dm ⊗ₖ Dd.Dm)) := by
        rw [Dd.v_adj_w, hk, hv]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hcl, ← hk]
        simp only [Matrix.mul_assoc]

/-- **A range of the code containing its unit contains it in the coordinates of the range.** -/
theorem CellDiagData.vR_unit (Dd : CellDiagData Y K Pw k) (hη : Dd.Dm * Dd.Dmᴴ * K.code.η = K.code.η) :
    Dd.vR * Dd.vRᴴ * K.codeR.η = K.codeR.η := by
  show Dd.v * Dd.vᴴ * (K.rangeIsoᴴ * K.code.η) = K.rangeIsoᴴ * K.code.η
  have hv : Dd.v = K.rangeIsoᴴ * Dd.Dm := rfl
  calc Dd.v * Dd.vᴴ * (K.rangeIsoᴴ * K.code.η) = Dd.v * (Dd.vᴴ * K.rangeIsoᴴ) * K.code.η := by
        simp only [Matrix.mul_assoc]
    _ = K.rangeIsoᴴ * (Dd.Dm * Dd.Dmᴴ * K.code.η) := by
        rw [Dd.v_adj_w, hv]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hη]

end Diag

variable (Y : RNatCell S C finite)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
