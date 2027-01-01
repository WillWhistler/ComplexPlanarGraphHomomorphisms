module

public import SymPlGH.Paper.Section15PiecesChartStringIdem
public import SymPlGH.Paper.Section15PiecesT2_1572StringChartDefs

/-!
# Self-adjointness of strings of pieces and cuts

The carried projection of the tail commutes with the first piece.
Their product is therefore self-adjoint in the coordinates of the string.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

private theorem splitProduct_herm {Y Z : Type} [Fintype Z] (e : Y ≃ Z)
    {P G : Matrix Z Z ℂ} (hc : P * G = G * P) (hp : Pᴴ = P) (hg : Gᴴ = G) :
    ((P * G).submatrix e e)ᴴ = (P * G).submatrix e e := by
  rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_mul, hp, hg, hc]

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
local notation "PS" => pieceString M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "PP" => pieceProj M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "NL" => numLeft M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "AD" => afterDoubled M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "DC" => doubledCarrier M xfer roots conj keep positive d lxfer hpc

/-- The balanced product of the piece projections is self-adjoint. -/
theorem chart_string_piece_herm (xs : List (Cs.X pieceSort)) : (PS xs)ᴴ = PS xs := by
  induction xs with
  | nil => rw [pieceString, Matrix.conjTranspose_one]
  | cons x xs ih =>
    have hcomm := chart_afterDoubled_comm M xfer roots conj keep positive d lxfer hpc R (PP x)
      (pieceProj_numRight_comm M xfer roots conj keep positive d lxfer hpc R x) (PS xs)
      (chart_pieceString_leftLinear M xfer roots conj keep positive d lxfer hpc R xs)
    have ht : (AD (PS xs))ᴴ = AD (PS xs) :=
      (passOver_conjTranspose (c := R.carrierPass DC) (PS xs)).trans (congrArg (fun g => AD g) ih)
    refine splitProduct_herm (doubledSplit xs.length) hcomm ?_ ht
    rw [Matrix.conjTranspose_kronecker, pieceProj_herm, Matrix.conjTranspose_one]

/-- The left action of a central projection on a string is self-adjoint. -/
theorem chart_string_cut_herm {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e) (xs : List (Cs.X pieceSort)) :
    (leftMulR (frobRegAlg R) e ⊗ₖ
      (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ))ᴴ =
    leftMulR (frobRegAlg R) e ⊗ₖ
      (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ) := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, frobRegAlg_leftMulR_adj, hc.2.2]

/-- The left action of a central projection on a string is idempotent. -/
theorem chart_string_cut_idem {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e) (xs : List (Cs.X pieceSort)) :
    (leftMulR (frobRegAlg R) e ⊗ₖ
      (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)) *
    (leftMulR (frobRegAlg R) e ⊗ₖ
      (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)) =
    leftMulR (frobRegAlg R) e ⊗ₖ
      (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ) := by
  rw [← Matrix.mul_kronecker_mul, ← leftMulR_regAlgProd _ (frobRegAlg_assoc R), hc.2.1, Matrix.one_mul]

end SymPlGH.Paper.Section15Steps
