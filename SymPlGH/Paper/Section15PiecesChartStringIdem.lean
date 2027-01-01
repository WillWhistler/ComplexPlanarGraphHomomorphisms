module

public import SymPlGH.Paper.Section15PiecesT2_1572StringChartDefs
public import SymPlGH.Paper.Section15PiecesT2_1572CalcProd

/-!
# Idempotence of the projection of a string of pieces

The projection of the tail is left-linear. After it passes the first
doubled wire, the interchange law makes it commute both with the left
action and with the projection of the first piece.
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

private theorem splitProduct_comm {Y Z : Type} [Fintype Y] [Fintype Z] (e : Y ≃ Z)
    {P G L : Matrix Z Z ℂ} (hp : L * P = P * L) (hg : L * G = G * L) :
    (P * G).submatrix e e * L.submatrix e e = L.submatrix e e * (P * G).submatrix e e := by
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.mul_assoc, ← hg,
    ← Matrix.mul_assoc, ← hp, Matrix.mul_assoc]

private theorem splitProduct_idem {Y Z : Type} [Fintype Y] [Fintype Z] (e : Y ≃ Z)
    {P G : Matrix Z Z ℂ} (hc : P * G = G * P) (hp : P * P = P) (hg : G * G = G) :
    (P * G).submatrix e e * (P * G).submatrix e e = (P * G).submatrix e e := by
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_assoc, Matrix.mul_assoc P G P, ← hc,
    ← Matrix.mul_assoc, hp, Matrix.mul_assoc, hg]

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

/-- The interchange law for a right-linear operator on the first doubled wire
and a left-linear operator carried past that wire. -/
theorem chart_afterDoubled_comm {T : Type} [Fintype T] [DecidableEq T]
    (f : Matrix (Fin k × strType q [false,true]) (Fin k × strType q [false,true]) ℂ)
    (hf : ∀ w, f * numRight M xfer roots conj keep positive d lxfer hpc R w =
      numRight M xfer roots conj keep positive d lxfer hpc R w * f)
    (g : Matrix (Fin k × T) (Fin k × T) ℂ)
    (hg : ∀ z, g * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix T T ℂ)) =
      (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix T T ℂ)) * g) :
    (f ⊗ₖ (1 : Matrix T T ℂ)) * AD g = AD g * (f ⊗ₖ (1 : Matrix T T ℂ)) :=
  kron_mul_carriedPast M xfer roots conj keep positive d lxfer hpc R DC DC f hf g hg

/-- A string of pieces commutes with the left action of the numbering algebra. -/
theorem chart_pieceString_leftLinear (xs : List (Cs.X pieceSort)) :
    ∀ z, PS xs * (leftMulR (frobRegAlg R) z ⊗ₖ
        (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)) =
      (leftMulR (frobRegAlg R) z ⊗ₖ
        (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)) * PS xs := by
  induction xs with
  | nil => intro z; rw [pieceString, Matrix.one_mul, Matrix.mul_one]
  | cons x xs ih =>
    intro z
    have htail := chart_afterDoubled_comm M xfer roots conj keep positive d lxfer hpc R (NL z)
      (numLeft_numRight_comm M xfer roots conj keep positive d lxfer hpc R z) (PS xs) ih
    let E := (1 : Matrix (strType q (doubledWord xs.length)) (strType q (doubledWord xs.length)) ℂ)
    have hhead : (NL z ⊗ₖ E) * (PP x ⊗ₖ E) = (PP x ⊗ₖ E) * (NL z ⊗ₖ E) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, numLeft_pieceProj_comm]
    rw [pieceString, kron_one_doubledSplit (q := q) xs.length (leftMulR (frobRegAlg R) z)]
    exact splitProduct_comm (doubledSplit xs.length) hhead htail

/-- The balanced product of the piece projections is idempotent. -/
theorem chart_pieceString_idem (xs : List (Cs.X pieceSort)) : PS xs * PS xs = PS xs := by
  induction xs with
  | nil => rw [pieceString, Matrix.one_mul]
  | cons x xs ih =>
    have hcomm := chart_afterDoubled_comm M xfer roots conj keep positive d lxfer hpc R (PP x)
      (pieceProj_numRight_comm M xfer roots conj keep positive d lxfer hpc R x) (PS xs)
      (chart_pieceString_leftLinear M xfer roots conj keep positive d lxfer hpc R xs)
    have ht : AD (PS xs) * AD (PS xs) = AD (PS xs) :=
      (carriedPast_mul M xfer roots conj keep positive d lxfer hpc R DC (PS xs) (PS xs)).symm.trans
        (congrArg (fun g => AD g) ih)
    refine splitProduct_idem (doubledSplit xs.length) hcomm ?_ ht
    rw [← Matrix.mul_kronecker_mul, pieceProj_idem, Matrix.one_mul]

end SymPlGH.Paper.Section15Steps
