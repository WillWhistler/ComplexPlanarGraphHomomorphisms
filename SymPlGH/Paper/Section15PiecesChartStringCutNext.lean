module

public import SymPlGH.Paper.Section15PiecesChartStringIdem
public import SymPlGH.Paper.Section15PiecesDual1572

/-!
# Passing a cut from the first piece to the remaining string

When the cuts at the two ends of the first piece agree, its left cut
is fixed by the right action of the next projection. The balancing
passage carries that action onto the remaining string.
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
local notation "NR" => numRight M xfer roots conj keep positive d lxfer hpc R
local notation "LC" => leftCut M xfer roots conj keep positive d lxfer hpc R
local notation "RC" => rightCut M xfer roots conj keep positive d lxfer hpc R
local notation "Cp" => IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R
local notation "LA" => leftMulR (frobRegAlg R)
local notation "IdW" => fun n => (1 : Matrix (strType q (doubledWord n)) (strType q (doubledWord n)) ℂ)

/-- Passing the right action of the next central projection inserts the cut on the remaining string. -/
theorem chart_string_cut_next (x : Cs.X pieceSort) (xs : List (Cs.X pieceSort))
    {e f : Fin k → ℂ} (hc : Cp e) (hf : Cp f) (hee : LC e (PP x) = RC f (PP x)) :
    (LA e ⊗ₖ (IdW) (xs.length + 1)) * PS (x :: xs) =
      ((LC e (PP x) ⊗ₖ (IdW) xs.length) * AD ((LA f ⊗ₖ (IdW) xs.length) * PS xs)).submatrix
        (doubledSplit xs.length) (doubledSplit xs.length) := by
  have hfix : LC e (PP x) * NR f = LC e (PP x) := by
    unfold leftCut rightCut at hee
    unfold leftCut
    rw [Matrix.mul_assoc, ← hee, ← Matrix.mul_assoc, ← numLeft_prod, hc.2.1]
  rw [pieceString, kron_one_doubledSplit (q := q) xs.length (LA e), Matrix.submatrix_mul_equiv,
    ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [hf.1, ← numRight_afterDoubled, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    hfix, Matrix.one_mul]
  rfl

/-- Cutting a string on the left by a central projection preserves left linearity. -/
theorem chart_string_cut_leftLinear (xs : List (Cs.X pieceSort)) {f : Fin k → ℂ} (hf : Cp f)
    (z : Fin k → ℂ) :
    ((LA f ⊗ₖ (IdW) xs.length) * PS xs) * (LA z ⊗ₖ (IdW) xs.length) =
      (LA z ⊗ₖ (IdW) xs.length) * ((LA f ⊗ₖ (IdW) xs.length) * PS xs) := by
  rw [Matrix.mul_assoc, chart_pieceString_leftLinear, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hf.1,
    leftMulR_rightMulR_comm_dual (frobRegAlg_assoc R) (frobRegAlg_mul_unit R)]

/-- The cut first piece commutes with the cut string placed after it. -/
theorem chart_string_cut_comm (x : Cs.X pieceSort) (xs : List (Cs.X pieceSort))
    {e f : Fin k → ℂ} (_hc : Cp e) (hf : Cp f) :
    (LC e (PP x) ⊗ₖ (IdW) xs.length) * AD ((LA f ⊗ₖ (IdW) xs.length) * PS xs) =
      AD ((LA f ⊗ₖ (IdW) xs.length) * PS xs) * (LC e (PP x) ⊗ₖ (IdW) xs.length) := by
  refine chart_afterDoubled_comm M xfer roots conj keep positive d lxfer hpc R _ ?_ _
    (chart_string_cut_leftLinear M xfer roots conj keep positive d lxfer hpc R xs hf)
  intro w
  rw [leftCut, Matrix.mul_assoc, pieceProj_numRight_comm, ← Matrix.mul_assoc, numLeft_numRight_comm,
    Matrix.mul_assoc]

end SymPlGH.Paper.Section15Steps

