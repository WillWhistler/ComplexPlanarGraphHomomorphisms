module

public import SymPlGH.Paper.Section15PiecesT3_1572Targets

/-!
# Lemma 15.76 ((T3) insertion) at the family of Lemma 15.67(a): the base of the exterior gap law

* `stringChartU_gapI`: the uncut action on `T_I T₂` with the unit of `𝖠₀` on the letters of `T_I`;
* `gap_nil_uncut`: **the base of the exterior gap law**, `(a ⊗ 1) P̂(v) = P̂(ι v) (a ⊗ 1)`, for an arc `a` passed in
  coordinates by the word of `T₂` (`WordArcCoeff`).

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

variable {u : (Z₀).L → ℂ}
  (hu : ∀ (y y'' : strType q [false, true]) (l'' : (Z₀).L),
    ∑ l, u l * bundlePassB M xfer roots conj keep positive d (Z₀) [false, true] (y, l'') (l, y'') =
      if y = y'' then u l'' else 0)

variable (hB : ∑ l, u l • B₀ l = 1)



/-! ### The base of the exterior gap law for the uncut action -/

set_option quotPrecheck false in
set_option hygiene false in
local notation "Xu" => fun (T₂ : List (Cs.X pieceSort)) (h : WL (zw T₂.length)) =>
  UC T₂.length (unitVecW M xfer roots conj keep positive d lxfer hpc R _ h)

/-- The uncut action on a string, expanded on the unit vectors of the word. -/
theorem stringChartU_expand_unit (T₂ : List (Cs.X pieceSort)) (v : LL k (zw T₂.length) → ℂ) :
    UC T₂.length v = ∑ i, ∑ h, v (i, h) • ((leftMulR (frobRegAlg R) (Pi.single i 1) ⊗ₖ
      (1 : Matrix (strType q (doubledWord T₂.length)) (strType q (doubledWord T₂.length)) ℂ)) *
        UC T₂.length (unitVecW M xfer roots conj keep positive d lxfer hpc R _ h)) := by
  rw [stringChartU_expand]
  simp only [stringChartU_unitVecW]

include hu hB in
/-- **The uncut action on `T_I T₂` with the unit of `𝖠₀` inserted on the letters of `T_I`**: the coordinates of `T₂`
placed after the string `T_I`. -/
theorem stringChartU_gapI (TI T₂ : List (Cs.X pieceSort)) (v : LL k (zw T₂.length) → ℂ) :
    UC (TI ++ T₂).length (insUnit M xfer roots conj keep positive d hpc u [] TI T₂ v) =
      ∑ i, ∑ h, v (i, h) • ((leftMulR (frobRegAlg R) (Pi.single i 1) ⊗ₖ
        (1 : Matrix (strType q (doubledWord (TI ++ T₂).length)) (strType q (doubledWord (TI ++ T₂).length)) ℂ)) *
        (afterWord (numPassString (cP) TI) (PWs M xfer roots conj keep positive d hpc T₂ TI) h
          (fun h'' => UC T₂.length (unitVecW M xfer roots conj keep positive d lxfer hpc R _ h''))).submatrix
          (numSplit TI T₂) (numSplit TI T₂)) := by
  rw [stringChartU_expand]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [← passedSlice_slI, ← stringSlices_gapI M xfer roots conj keep positive d hpc hu hB, map_sum, map_smul,
    Matrix.mul_sum, Matrix.mul_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [Finset.sum_eq_single (gapDropI M xfer roots conj keep positive d hpc T₂ TI H)]
  · rw [if_pos rfl]
    change (gapWeightI M xfer roots conj keep positive d hpc u T₂ TI H *
      v (i, gapDropI M xfer roots conj keep positive d hpc T₂ TI H)) • _ = _
    rw [mul_comm]
  · intro b _ hb; rw [if_neg (Ne.symm hb), mul_zero, zero_smul]
  · simp

/-- The insertion of the arcs after the empty string, from `𝒩 ⊗ T₂` to `𝒩 ⊗ T_I T₂`. -/
def insJM0 (TI T₂ : List (Cs.X pieceSort))
    (a : Matrix (Fin k × strType q (doubledWord TI.length)) (Fin k × strType q (doubledWord 0)) ℂ) :
    Matrix (Fin k × strType q (doubledWord (TI ++ T₂).length)) (Fin k × strType q (doubledWord T₂.length)) ℂ :=
  insJM (cP) [] TI T₂ a

/-- The insertion of the arcs after the empty string is `a ⊗ 1`. -/
theorem insJM_nil (TI T₂ : List (Cs.X pieceSort))
    (a : Matrix (Fin k × strType q (doubledWord TI.length)) (Fin k × Unit) ℂ) :
    insJM (cP) [] TI T₂ a = (arcKron a).submatrix (numSplit TI T₂) id := by
  ext ⟨i, y⟩ ⟨j, t⟩
  simp only [insJM, placeBetween, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, arcKron, Matrix.of_apply,
    Matrix.one_apply, id]
  rfl

/-- The coefficients of `C a` of a right-linear map `a` from `𝒩`: `(C a)((y,m),(n,∗)) = ∑_s Fs y s m_{m,(s,n)}`. -/
theorem arc_leftType (TI : List (Cs.X pieceSort))
    (a : Matrix (Fin k × strType q (doubledWord TI.length)) (Fin k × Unit) ℂ)
    (hR : RightLinStr (cP) (frobRegAlg R) (A := TI) (B := []) a) (y : strType q (doubledWord TI.length))
    (m n : Fin k) :
    (numPassString (cP) TI * a) (y, m) (n, ()) =
      ∑ s, (∑ u, (frobRegAlg R).unit u * (numPassString (cP) TI * a) (y, s) (u, ())) * (frobRegAlg R).mul m (s, n) := by
  have hc := R.carrierPass_unitary (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  have hT := passString_comm_of_rightString (𝒩 := frobRegAlg R) hc hR
  have hpn : ∀ (Y : Type) [Fintype Y]
      (F : Matrix (Y × Fin k) (Fin k × strType q (doubledWord ([] : List (Cs.X pieceSort)).length)) ℂ) (y : Y)
      (m n : Fin k),
      (F * (numPassString (cP) ([] : List (Cs.X pieceSort)))ᴴ) (y, m) ((), n) = F (y, m) (n, ()) := by
    intro Y _ F y m n
    simp [numPassString, passNil, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simp
    exact Fintype.sum_unique (fun x : Unit => F (y, m) (n, x))
  have e := eq_leftType_of_comm_rightMul (frobRegAlg R) hT y m () n
  simp only [Matrix.mul_assoc] at e
  rw [← Matrix.mul_assoc, hpn] at e
  simp only [← Matrix.mul_assoc, hpn] at e
  exact e

set_option maxHeartbeats 1000000 in
include hu hB in
/-- **The base of the exterior gap law for the uncut action** (Lemma 15.76): for a map `a` of `𝒩` into the string
`T_I`, left- and right-linear and passed in coordinates by the word of `T₂`, `(a ⊗ 1) P̂(v) = P̂(ι v)(a ⊗ 1)`. -/
theorem gap_nil_uncut (TI T₂ : List (Cs.X pieceSort))
    (a : Matrix (Fin k × strType q (doubledWord TI.length)) (Fin k × Unit) ℂ)
    (hR : RightLinStr (cP) (frobRegAlg R) (A := TI) (B := []) a)
    (hLa : LeftLinStr (frobRegAlg R) (A := TI) (B := []) a)
    (harc : WordArcCoeff M xfer roots conj keep positive d lxfer hpc R TI T₂ a)
    (v : LL k (zw T₂.length) → ℂ) :
    insJM0 M xfer roots conj keep positive d lxfer hpc R TI T₂ a * UC T₂.length v =
      UC (TI ++ T₂).length (insUnit M xfer roots conj keep positive d hpc u [] TI T₂ v) *
        insJM0 M xfer roots conj keep positive d lxfer hpc R TI T₂ a := by
  unfold insJM0
  have hc := R.carrierPass_unitary (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  have hS3 : ∀ h, afterWord (numPassString (cP) TI) (PWs M xfer roots conj keep positive d hpc T₂ TI) h
      (fun h'' => UC T₂.length (unitVecW M xfer roots conj keep positive d lxfer hpc R _ h'')) * arcKron a =
      arcKron a * UC T₂.length (unitVecW M xfer roots conj keep positive d lxfer hpc R _ h) := by
    intro h
    refine afterWord_arc (frobRegAlg R) (numPassString (cP) TI) (numPassString_unitary hc TI).1 _ _
      (wordNumPass M xfer roots conj keep positive d lxfer hpc R T₂.length).cinv (fun h s => ?_) a _
      (arc_leftType M xfer roots conj keep positive d lxfer hpc R TI a hR) harc h
    simp only [stringChartU_unitVecW]
    exact passedSlice_exchange (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) _
      (passLeft_of_passMul _ _ (frobRefPass_productLaw R _)) (frobRefPass_unit R _) _ _
      (chart_string_natural M xfer roots conj keep positive d lxfer hpc R T₂.length) h s
  have hLL : ∀ i, (arcKron a).submatrix (numSplit TI T₂) id * (leftMulR (frobRegAlg R) (Pi.single i 1) ⊗ₖ
      (1 : Matrix (strType q (doubledWord T₂.length)) (strType q (doubledWord T₂.length)) ℂ)) =
      (leftMulR (frobRegAlg R) (Pi.single i 1) ⊗ₖ
        (1 : Matrix (strType q (doubledWord (TI ++ T₂).length)) (strType q (doubledWord (TI ++ T₂).length)) ℂ)) *
        (arcKron a).submatrix (numSplit TI T₂) id := by
    intro i
    rw [← insJM_nil]
    exact (LeftLinStr.placeBetween hc (carrierPass_leftMul_conj_comm R _) [] T₂ hLa (Pi.single i 1)).symm
  rw [stringChartU_gapI M xfer roots conj keep positive d lxfer hpc R hu hB, stringChartU_expand_unit, insJM_nil]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun h _ => ?_
  have hJX : (arcKron a * UC T₂.length (unitVecW M xfer roots conj keep positive d lxfer hpc R _ h)).submatrix
      (numSplit TI T₂) id = (arcKron a).submatrix (numSplit TI T₂) id *
        UC T₂.length (unitVecW M xfer roots conj keep positive d lxfer hpc R _ h) := by
    ext p r
    simp [Matrix.mul_apply]
  have lhs_eq := congrArg (fun Mt => Mt * UC T₂.length (unitVecW M xfer roots conj keep positive d lxfer hpc R _ h))
    (hLL i)
  simp only [Matrix.mul_assoc] at lhs_eq
  rw [lhs_eq, Matrix.mul_assoc, Matrix.submatrix_mul_equiv, hS3 h, hJX]

include hu hB in
/-- **The exterior gap law for the uncut action** (Lemma 15.76): for an arc `a` on `T_I`, left- and right-linear and
passed in coordinates by the word of `T₂`, the insertion `J = 1_{T₁} ⊗ a ⊗ 1_{T₂}` takes the uncut action of `v` on
`T₁ T₂` to that of `ι v` on `T₁ T_I T₂`: `J P̂(v) = P̂(ι v) J`. -/
theorem gap_uncut (TI T₂ : List (Cs.X pieceSort))
    (a : Matrix (Fin k × strType q (doubledWord TI.length)) (Fin k × Unit) ℂ)
    (hR : RightLinStr (cP) (frobRegAlg R) (A := TI) (B := []) a)
    (hLa : LeftLinStr (frobRegAlg R) (A := TI) (B := []) a)
    (harc : WordArcCoeff M xfer roots conj keep positive d lxfer hpc R TI T₂ a) :
    ∀ (T₁ : List (Cs.X pieceSort)) (v : LL k (zw (T₁ ++ T₂).length) → ℂ),
      insJM (cP) T₁ TI T₂ a * UC (T₁ ++ T₂).length v =
        UC (T₁ ++ (TI ++ T₂)).length (insUnit M xfer roots conj keep positive d hpc u T₁ TI T₂ v) *
          insJM (cP) T₁ TI T₂ a := by
  have hc := R.carrierPass_unitary (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
  intro T₁
  induction T₁ with
  | nil => exact gap_nil_uncut M xfer roots conj keep positive d lxfer hpc R hu hB TI T₂ a hR hLa harc
  | cons x T₁ ih =>
    exact gap_cons_uncut M xfer roots conj keep positive d lxfer hpc R hu x T₁ TI T₂ a
      (LeftLinStr.placeBetween hc (carrierPass_leftMul_conj_comm R _) T₁ T₂ hLa) ih

end SymPlGH.Paper.Section15Steps
