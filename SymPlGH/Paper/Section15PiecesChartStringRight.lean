module

public import SymPlGH.Paper.Section15PiecesChartUncutInside
public import SymPlGH.Paper.Section15PiecesStringRight1572
public import SymPlGH.Paper.Section15PiecesT2_1572CalcProd

/-!
# Right linearity of the chart of a string

The recursive right action is conjugation by the passage through the
string carrier. Both the projection of the string and the balanced
action commute with it, as does left multiplication at the cut.
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

private theorem chart_right_nil {k : ℕ} (H : Matrix (Fin k) (Fin k) ℂ) :
    H ⊗ₖ (1 : Matrix Unit Unit ℂ) = passNilᴴ * ((1 : Matrix Unit Unit ℂ) ⊗ₖ H) * passNil := by
  ext ⟨i, ⟨⟩⟩ ⟨j, ⟨⟩⟩
  simp [passNil, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]

private theorem chart_right_cons {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] {k : ℕ} (e : Z ≃ X × Y)
    (c : Matrix (X × Fin k) (Fin k × X) ℂ) (d : Matrix (Y × Fin k) (Fin k × Y) ℂ)
    (H : Matrix (Fin k) (Fin k) ℂ) :
    (afterCarrier c (dᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ H) * d)).submatrix
        (((Equiv.refl (Fin k)).prodCongr e).trans (Equiv.prodAssoc _ _ _).symm)
        (((Equiv.refl (Fin k)).prodCongr e).trans (Equiv.prodAssoc _ _ _).symm) =
      (reindexCarrierPassage e (successiveCarrierPassage c d))ᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ H) *
        reindexCarrierPassage e (successiveCarrierPassage c d) := by
  have h : (1 : Matrix Z Z ℂ) ⊗ₖ H =
      ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ H).submatrix
        (e.prodCongr (Equiv.refl _)) (e.prodCongr (Equiv.refl _)) := by
    ext ⟨z,i⟩ ⟨w,j⟩
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [afterCarrier_conj_successive, Matrix.submatrix_submatrix, h]
  unfold reindexCarrierPassage
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  rfl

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Sc" => stringCarrier M xfer roots conj keep positive d lxfer hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "SP" => stringNumPass M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "Nr" => numRightString M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "Ps" => pieceString M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "PP" => pieceProj M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "AD" => afterDoubled M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "Tn" => fun n => strType q (doubledWord n)
set_option quotPrecheck false in
set_option hygiene false in
local notation "Cu" => stringChartU M xfer roots conj keep positive d lxfer hpc R

/-- Right multiplication transported through the string is the recursive right action. -/
theorem chart_numRightString_pass (n : ℕ) (z : Fin k → ℂ) :
    Nr n z = SymPlGH.Evaluation.Odd.Record.passRightAct (frobRegAlg R) (SP n) z := by
  change Nr n z = (R.carrierPass (Sc n))ᴴ *
    ((1 : Matrix ((Tn) n) ((Tn) n) ℂ) ⊗ₖ SymPlGH.Evaluation.Odd.Record.rightMulR (frobRegAlg R) z) * R.carrierPass (Sc n)
  induction n with
  | zero =>
    rw [numRightString, stringCarrier, carrierPass_jointLeg_nil M xfer roots conj keep positive d lxfer hpc]
    exact chart_right_nil _
  | succ n ih =>
    rw [numRightString_succ, ih, stringCarrier, R.carrierPass_ofEquiv, R.carrierPass_tensor]
    exact chart_right_cons (strAppendEquiv [false, true] (doubledWord n)) _ _ _

private theorem chart_string_left_right (n : ℕ) (e z : Fin k → ℂ) :
    (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((Tn) n) ((Tn) n) ℂ)) * Nr n z =
      Nr n z * (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((Tn) n) ((Tn) n) ℂ)) := by
  rw [chart_numRightString_pass]
  exact SymPlGH.Evaluation.Odd.Record.leftMul_comm_rightAct (frobRegAlg R) (frobRegAlg_assoc R) (SP n)
    (passLeft_of_passMul _ _ (frobRefPass_productLaw R (Sc n))) e z

/-- The projection of a string is right linear. -/
theorem chart_pieceString_right (xs : List (Cs.X pieceSort)) (z : Fin k → ℂ) :
    Ps xs * Nr xs.length z = Nr xs.length z * Ps xs := by
  induction xs with
  | nil => rw [pieceString, Matrix.one_mul, Matrix.mul_one]
  | cons x xs ih =>
    have h := chart_afterDoubled_comm M xfer roots conj keep positive d lxfer hpc R (PP x)
      (pieceProj_numRight_comm M xfer roots conj keep positive d lxfer hpc R x)
      (Nr xs.length z) (fun w => (chart_string_left_right M xfer roots conj keep positive d lxfer hpc R
        xs.length w z).symm)
    rw [pieceString_rightCut, ih, afterDoubled_mul, ← Matrix.mul_assoc, h, Matrix.mul_assoc]
    change _ = (AD (Nr xs.length z)).submatrix (doubledSplit xs.length) (doubledSplit xs.length) *
      ((PP x ⊗ₖ (1 : Matrix ((Tn) xs.length) ((Tn) xs.length) ℂ)) * AD (Ps xs)).submatrix
        (doubledSplit xs.length) (doubledSplit xs.length)
    rw [Matrix.submatrix_mul_equiv]

/-- Every value of the string chart commutes with right multiplication. -/
theorem chart_string_right (e : Fin k → ℂ) (xs : List (Cs.X pieceSort))
    (v : liftL M xfer roots conj keep positive d hpc k (zeroWord M xfer roots conj keep positive d hpc xs.length) → ℂ)
    (z : Fin k → ℂ) :
    pieceStringChart M xfer roots conj keep positive d lxfer hpc R e xs v * Nr xs.length z =
      Nr xs.length z * pieceStringChart M xfer roots conj keep positive d lxfer hpc R e xs v := by
  have hc : Cu xs.length v * Nr xs.length z = Nr xs.length z * Cu xs.length v := by
    rw [chart_numRightString_pass]
    exact balancedCore_rightLinear (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R)
      (SP xs.length) (chartSliceSum (frobRegAlg R) (stringSlices M xfer roots conj keep positive d hpc xs.length) v) z
  have hp := chart_pieceString_right M xfer roots conj keep positive d lxfer hpc R xs z
  have he := chart_string_left_right M xfer roots conj keep positive d lxfer hpc R xs.length e z
  rw [chart_string_eq_uncut]
  exact (Commute.mul_left he (Commute.mul_left (Commute.mul_left hp hc) hp)).eq

end SymPlGH.Paper.Section15Steps
