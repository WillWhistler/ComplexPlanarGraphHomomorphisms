module

public import SymPlGH.Paper.Section15PiecesT3_1572StringL4Defs
public import SymPlGH.Paper.Section15PiecesT3_1572OmegaGap
public import SymPlGH.Paper.Section15PiecesChartUncutInside
public import SymPlGH.Paper.Section15PiecesChartUncutComm
public import SymPlGH.Paper.Section15PiecesChartStringRight
public import SymPlGH.Paper.Section15PiecesChartStringHerm
public import SymPlGH.Paper.Section15PiecesChartGramBasis
public import SymPlGH.Paper.Section15PiecesChartGramFrame
public import SymPlGH.Paper.Section15PiecesChartTraceUnit
public import SymPlGH.Paper.Section15PiecesChartStandard
public import SymPlGH.Paper.Section15PiecesChartStepDefs

/-!
# Lemma 15.76 (T3): the vector of an operator on a string of pieces, as a closed diagram

For the string `𝒩 ⊗ (Vᵛ V)^n` of `n` doubled wires and the action `ρ` of the word `𝖠₀ ⋯ 𝖠₀` on it
(`stringSlices`), read as one matrix `B : (Vᵛ V)^n → 𝖠₀^n ⊗ (Vᵛ V)^n`:

* `stringHalfGram n F`: **the half-closed chart Gram** of an operator `F` on the string, the map from `𝒩` into the
  lift of the word `ptr((1 ⊗ B)^* F)`, the doubled wires closed on the right;
* `stringHalfGram_leftMul`, `stringHalfGram_mul_leftMul`: it carries the left actions on the string to those on the
  lifts;
* `stringOpVec_eq_halfGram`, `stringOpMap_eq_halfGram`: for an operator `Y` on the string cut by the piece string
  on both sides, right-linear and commuting with the left actions, the vector `P̂_T^*(Y)` of `Y` is the value of the
  half-closed Gram at the unit, and its column is the half-closed Gram;
* `stringOpMap_cut_eq`: for `Y = (L_e ⊗ 1) T X T`, the column of the vector of `Y` is `(L_e ⊗ 1)` times the
  half-closed Gram of `T X T`.

Paper: Lemma 15.76 (T3); Lemma 15.75 (T2e), the proof, *the algebra of a string*, *two spaces*.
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
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wd" => fun n => wordL M xfer roots conj keep positive d hpc (zeroWord M xfer roots conj keep positive d hpc n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Sl" => stringSlices M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "DWn" => fun (n : ℕ) => strType q (doubledWord n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ps" => pieceString M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lf" => wordLeft M xfer roots conj keep positive d lxfer hpc R

/-- **The action of the word on the string as one matrix** `B : (Vᵛ V)^n → 𝖠₀^n ⊗ (Vᵛ V)^n`, `B(y, (w, y′)) = ρ(w)_{y y′}`. -/
abbrev stringActArray (n : ℕ) : Matrix ((DWn) n) ((Wd) n × (DWn) n) ℂ :=
  chartSliceArray (Sl n)

/-- **The half-closed chart Gram of an operator on the string** (Lemma 15.75 (T2e), *two spaces*): the map from `𝒩`
into the lift of the word `𝖠₀ ⋯ 𝖠₀`, `ptr((1 ⊗ B)^* F)`, the action `1 ⊗ B` of the word beside `𝒩`, its adjoint
after `F`, and the doubled wires closed on the right. -/
def stringHalfGram (n : ℕ) (F : Matrix (Fin k × (DWn) n) (Fin k × (DWn) n) ℂ) :
    Matrix (LL k (zw n)) (LL k []) ℂ :=
  Matrix.of fun p r => ∑ y, ((chartActBeside (Fin k) (stringActArray M xfer roots conj keep positive d hpc n))ᴴ * F)
    (p, y) (r.1, y)

theorem stringHalfGram_apply (n : ℕ) (F : Matrix (Fin k × (DWn) n) (Fin k × (DWn) n) ℂ) (i : Fin k) (w : (Wd) n)
    (r : LL k []) :
    stringHalfGram M xfer roots conj keep positive d hpc n F (i, w) r =
      ∑ y', ∑ y, star (Sl n w y y') * F (i, y) (r.1, y') := by
  simp only [stringHalfGram, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    chartActBeside_apply]
  refine Finset.sum_congr rfl fun y' _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [stringActArray, chartSliceArray]
  · intro b _ hb
    simp [hb]
  · simp

/-- The half-closed Gram is linear in the operator. -/
theorem stringHalfGram_add (n : ℕ) (F G : Matrix (Fin k × (DWn) n) (Fin k × (DWn) n) ℂ) :
    stringHalfGram M xfer roots conj keep positive d hpc n (F + G) =
      stringHalfGram M xfer roots conj keep positive d hpc n F + stringHalfGram M xfer roots conj keep positive d hpc n G := by
  ext p r
  simp only [stringHalfGram, Matrix.of_apply, Matrix.mul_add, Matrix.add_apply, Finset.sum_add_distrib]

theorem leftMul_kron_one_mul_apply {T X : Type} [Fintype T] [DecidableEq T] [Fintype X]
    (z : Fin k → ℂ) (F : Matrix (Fin k × T) X ℂ) (i : Fin k) (y : T) (c : X) :
    ((leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix T T ℂ)) * F) (i, y) c =
      ∑ a, leftMulR (frobRegAlg R) z i a * F (a, y) c := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem mul_leftMul_kron_one_apply {T X : Type} [Fintype T] [DecidableEq T]
    (z : Fin k → ℂ) (F : Matrix X (Fin k × T) ℂ) (c : X) (j : Fin k) (y : T) :
    (F * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix T T ℂ))) c (j, y) =
      ∑ a, F c (a, y) * leftMulR (frobRegAlg R) z a j := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The half-closed Gram carries the left actions on the string to those on the lifts of the word.** -/
theorem stringHalfGram_leftMul (n : ℕ) (F : Matrix (Fin k × (DWn) n) (Fin k × (DWn) n) ℂ) (z : Fin k → ℂ) :
    stringHalfGram M xfer roots conj keep positive d hpc n
        ((leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix ((DWn) n) ((DWn) n) ℂ)) * F) =
      Lf (zw n) z * stringHalfGram M xfer roots conj keep positive d hpc n F := by
  ext ⟨i, w⟩ r
  rw [stringHalfGram_apply]
  unfold wordLeft
  rw [leftMul_kron_one_mul_apply]
  simp only [leftMul_kron_one_mul_apply, stringHalfGram_apply, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y' _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- **The half-closed Gram carries the left actions on the string, on the right, to the left actions on `𝒩`.** -/
theorem stringHalfGram_mul_leftMul (n : ℕ) (F : Matrix (Fin k × (DWn) n) (Fin k × (DWn) n) ℂ) (z : Fin k → ℂ) :
    stringHalfGram M xfer roots conj keep positive d hpc n
        (F * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix ((DWn) n) ((DWn) n) ℂ))) =
      stringHalfGram M xfer roots conj keep positive d hpc n F * Lf [] z := by
  ext ⟨i, w⟩ ⟨j, t⟩
  rw [stringHalfGram_apply]
  unfold wordLeft
  rw [mul_leftMul_kron_one_apply]
  simp only [mul_leftMul_kron_one_apply, stringHalfGram_apply, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y' _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-! ### The vector of an operator cut by the piece string -/

/-- A sandwich by a self-adjoint operator moves across the trace pairing. -/
theorem trace_sandwich_conjTranspose {Λ : Type} [Fintype Λ] [DecidableEq Λ] (S A Y : Matrix Λ Λ ℂ) (hS : Sᴴ = S) :
    Matrix.trace ((S * A * S)ᴴ * Y) = Matrix.trace (Aᴴ * (S * Y * S)) := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hS, Matrix.mul_assoc S, Matrix.trace_mul_comm S]
  simp only [Matrix.mul_assoc]

set_option quotPrecheck false in
set_option hygiene false in
local notation "Nr" => numRightString M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "SP" => stringNumPass M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Cu" => stringChartU M xfer roots conj keep positive d lxfer hpc R

/-- The uncut action of the word on the string is the balanced extension of the matrix of the action. -/
theorem stringChartU_eq_liftChart (n : ℕ) :
    Cu n = liftChart (frobRegAlg R) (SP n)
      (SymPlGH.Evaluation.Odd.Codes.placeSlice (stringActArray M xfer roots conj keep positive d hpc n)) := rfl

/-- An operator on the string commuting with the right actions is right-linear for the passage through the string. -/
theorem rightLin_of_numRightString (n : ℕ) {Y : Matrix (Fin k × (DWn) n) (Fin k × (DWn) n) ℂ}
    (hR : ∀ z, Y * Nr n z = Nr n z * Y) : RightLin (frobRegAlg R) (SP n) (SP n) Y := by
  intro z
  have h := hR z
  rw [chart_numRightString_pass] at h
  exact h

/-- The adjoint of a right-linear operator on the string is right-linear. -/
theorem rightLin_conjTranspose_string (n : ℕ) {T : Matrix (Fin k × (DWn) n) (Fin k × (DWn) n) ℂ}
    (hT : RightLin (frobRegAlg R) (SP n) (SP n) T) : RightLin (frobRegAlg R) (SP n) (SP n) Tᴴ := by
  intro z
  obtain ⟨w, hw⟩ := chart_right_star R (stringCarrier M xfer roots conj keep positive d lxfer hpc n) z
  have h := congrArg Matrix.conjTranspose (hT w)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hw] at h
  exact h.symm

/-- **The vector of an operator cut by the piece string is the half-closed Gram at the unit** (Lemma 15.75 (T2e),
*two spaces*): for `Y = T Y T` commuting with the right actions, `P̂_T^*(Y) = ptr((1 ⊗ B)^* Y) 1`. -/
theorem stringOpVec_eq_halfGram (xs : List (Cs.X pieceSort))
    {Y : Matrix (Fin k × (DWn) xs.length) (Fin k × (DWn) xs.length) ℂ} (hY : Ps xs * Y * Ps xs = Y)
    (hR : ∀ z, Y * Nr xs.length z = Nr xs.length z * Y) :
    stringOpVec M xfer roots conj keep positive d lxfer hpc R xs Y =
      stringHalfGram M xfer roots conj keep positive d hpc xs.length Y *ᵥ
        unitVecNil M xfer roots conj keep positive d lxfer hpc R := by
  funext a
  have hS := chart_string_piece_herm M xfer roots conj keep positive d lxfer hpc R xs
  have h1 : Matrix.trace ((stringChartCore M xfer roots conj keep positive d lxfer hpc R xs (Pi.single a 1))ᴴ * Y) =
      Matrix.trace ((Cu xs.length (Pi.single a 1))ᴴ * Y) := by
    conv_lhs => rw [← hY]
    rw [← trace_sandwich_conjTranspose _ _ _ hS, chart_string_cut_core, trace_sandwich_conjTranspose _ _ _ hS, hY]
  have hT : RightLin (frobRegAlg R) (SP xs.length) (SP xs.length) ((Cu xs.length (Pi.single a 1))ᴴ * Y) :=
    (rightLin_conjTranspose_string M xfer roots conj keep positive d lxfer hpc R xs.length
      (balancedCore_rightLinear (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) _ _)).mul
      (rightLin_of_numRightString M xfer roots conj keep positive d lxfer hpc R xs.length hR)
  have h2 := chart_trace_of_rightLin (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R)
    (chart_trace_leftMul R) (SP xs.length) rfl (frobRefPass_unit R _) _ hT
  have h3 := chartLift_mul_unitCols (frobRegAlg R) (frobRegAlg_mul_unit R) (SP xs.length) (frobRefPass_unit R _)
    (stringActArray M xfer roots conj keep positive d hpc xs.length) a
  rw [← stringChartU_eq_liftChart] at h3
  change Matrix.trace (_ * Y) = _
  rw [h1, h2, ← Matrix.mul_assoc, ← Matrix.conjTranspose_mul, h3]
  obtain ⟨i, w⟩ := a
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, chartActionColumn,
    Matrix.submatrix_apply, chartActBeside_apply, unitCols, Matrix.of_apply, Fintype.sum_prod_type, Matrix.mulVec,
    dotProduct, stringHalfGram_apply, unitVecNil, id]
  simp only [mul_ite, ite_mul, zero_mul, mul_zero, star_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, stringActArray, chartSliceArray, Matrix.of_apply, Finset.sum_mul]
  simp only [apply_ite star, star_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  conv_lhs => enter [2, y', 2, j]; rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [Finset.sum_const, Finset.card_univ, show Fintype.card (wordL M xfer roots conj keep positive d hpc []) = 1 from rfl, one_smul]
  conv_rhs => rw [Finset.sum_comm]

/-- **The column of the vector of an operator cut by the piece string is its half-closed Gram** (Lemma 15.75 (T2e),
*two spaces*): for `Y = T Y T` commuting with the left and the right actions, `η ↦ η P̂_T^*(Y)` is `ptr((1 ⊗ B)^* Y)`. -/
theorem stringOpMap_eq_halfGram (xs : List (Cs.X pieceSort))
    {Y : Matrix (Fin k × (DWn) xs.length) (Fin k × (DWn) xs.length) ℂ} (hY : Ps xs * Y * Ps xs = Y)
    (hL : ∀ z, (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix ((DWn) xs.length) ((DWn) xs.length) ℂ)) * Y =
      Y * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix ((DWn) xs.length) ((DWn) xs.length) ℂ)))
    (hR : ∀ z, Y * Nr xs.length z = Nr xs.length z * Y) :
    stringOpMap M xfer roots conj keep positive d lxfer hpc R xs Y =
      stringHalfGram M xfer roots conj keep positive d hpc xs.length Y := by
  unfold stringOpMap
  rw [stringOpVec_eq_halfGram M xfer roots conj keep positive d lxfer hpc R xs hY hR]
  refine vecCol_unit_eq M xfer roots conj keep positive d lxfer hpc R _ fun a => ?_
  rw [← stringHalfGram_mul_leftMul, ← hL, stringHalfGram_leftMul]

/-- **The column of the vector of a cut operator** (Lemma 15.76; Lemma 15.75 (T2e), *two spaces*): for a central
`e` and an operator `X` on the string commuting with the two actions, the column of the vector of
`Y = (L_e ⊗ 1) T X T` is `(L_e ⊗ 1)` times the half-closed Gram of `T X T`. -/
theorem stringOpMap_cut_eq (xs : List (Cs.X pieceSort)) {e : Fin k → ℂ} (he : RegAlgCentral (frobRegAlg R) e)
    {X : Matrix (Fin k × (DWn) xs.length) (Fin k × (DWn) xs.length) ℂ}
    (hL : ∀ z, (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix ((DWn) xs.length) ((DWn) xs.length) ℂ)) * X =
      X * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix ((DWn) xs.length) ((DWn) xs.length) ℂ)))
    (hR : ∀ z, X * Nr xs.length z = Nr xs.length z * X) :
    stringOpMap M xfer roots conj keep positive d lxfer hpc R xs
        ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((DWn) xs.length) ((DWn) xs.length) ℂ)) * Ps xs * X * Ps xs) =
      Lf (zw xs.length) e * stringHalfGram M xfer roots conj keep positive d hpc xs.length (Ps xs * X * Ps xs) := by
  let Le := leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((DWn) xs.length) ((DWn) xs.length) ℂ)
  let T := Ps xs
  have hTi : T * T = T := chart_pieceString_idem M xfer roots conj keep positive d lxfer hpc R xs
  have hTL := chart_pieceString_leftLinear M xfer roots conj keep positive d lxfer hpc R xs
  have hTR := chart_pieceString_right M xfer roots conj keep positive d lxfer hpc R xs
  have hLz : ∀ z, Le * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix ((DWn) xs.length) ((DWn) xs.length) ℂ)) =
      (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix ((DWn) xs.length) ((DWn) xs.length) ℂ)) * Le := by
    intro z
    simp only [Le, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    rw [he, StepsBimoduleMaps.leftMulR_mul_rightMulR (frobRegAlg R) (frobRegAlg_assoc R)]
  have hLR : ∀ z, Le * Nr xs.length z = Nr xs.length z * Le := by
    intro z
    rw [chart_numRightString_pass]
    exact SymPlGH.Evaluation.Odd.Record.leftMul_comm_rightAct (frobRegAlg R) (frobRegAlg_assoc R)
      (stringNumPass M xfer roots conj keep positive d lxfer hpc R xs.length) (passLeft_of_passMul _ _
        (frobRefPass_productLaw R _)) e z
  have hY : T * (Le * T * X * T) * T = Le * T * X * T := by
    rw [← (hTL e)]
    change T * (T * Le * X * T) * T = T * Le * X * T
    simp only [← Matrix.mul_assoc]
    rw [hTi, Matrix.mul_assoc _ T T, hTi]
  rw [stringOpMap_eq_halfGram M xfer roots conj keep positive d lxfer hpc R xs hY]
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, stringHalfGram_leftMul, Matrix.mul_assoc]
  · intro z
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc _ Le, ← hLz, Matrix.mul_assoc, ← Matrix.mul_assoc _ T, ← hTL, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ X, hL, Matrix.mul_assoc, hTL]
  · intro z
    simp only [Matrix.mul_assoc]
    rw [hTR, ← Matrix.mul_assoc X, hR, Matrix.mul_assoc, ← Matrix.mul_assoc T, hTR, Matrix.mul_assoc,
      ← Matrix.mul_assoc Le, hLR, Matrix.mul_assoc]

end SymPlGH.Paper.Section15Steps
