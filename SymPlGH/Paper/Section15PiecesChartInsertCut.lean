module

public import SymPlGH.Paper.Section15PiecesChartStringAbsorb
public import SymPlGH.Paper.Section15PiecesChartUncutInside

/-!
# Inserting a cut before an operator on the remaining string

The cut carried onto the tail replaces its uncut chart by the chosen
operator between the tail projections. No commutation of that operator
with the first piece is needed.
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

private theorem insert_cut_split {V Y : Type} [Fintype V] [Fintype Y] (s : V ≃ Y)
    (A B C F T X : Matrix Y Y ℂ) (U : Matrix V V ℂ)
    (hcomm : A * B = B * A) (habs : C * F = F)
    (hv : A * U.submatrix s.symm s.symm = A * T)
    (ht : B * T * C = B * X * C) :
    (A * B).submatrix s s * U * F.submatrix s s =
      (A * B).submatrix s s * X.submatrix s s * F.submatrix s s := by
  have h : A * B * U.submatrix s.symm s.symm * F = A * B * X * F := by
    rw [hcomm, Matrix.mul_assoc B A, hv, ← Matrix.mul_assoc, ← hcomm]
    have he : B * T * F = B * X * F := by
      simpa only [Matrix.mul_assoc, habs] using congrArg (· * F) ht
    rw [Matrix.mul_assoc A B T, Matrix.mul_assoc A, he]
    simp only [Matrix.mul_assoc]
  have hu : U = (U.submatrix s.symm s.symm).submatrix s s := by ext i j; simp
  rw [hu]
  simp only [Matrix.submatrix_mul_equiv, h]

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

local notation "Ch" => pieceStringChart M xfer roots conj keep positive d lxfer hpc R
local notation "UC" => stringChartU M xfer roots conj keep positive d lxfer hpc R
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc
local notation "LL" => liftL M xfer roots conj keep positive d hpc k
local notation "Hs" => fun n => Fin k × strType q (doubledWord n)

/-- Extend the compressed chart by one piece when its two ends carry matching cuts. -/
theorem chart_insert_cut_step (x : Cs.X pieceSort) (xs : List (Cs.X pieceSort))
    {e f : Fin k → ℂ} (hc : Cp e) (hf : Cp f) (hrel : LC e (PP x) = RC f (PP x))
    (v : LL (zw (xs.length + 1)) → ℂ) (v' : LL (zw xs.length) → ℂ)
    (X : Matrix ((Hs) xs.length) ((Hs) xs.length) ℂ)
    (hv : (LC e (PP x) ⊗ₖ (IdW) xs.length) * (UC (xs.length + 1) v).submatrix
        (doubledSplit xs.length).symm (doubledSplit xs.length).symm =
      (LC e (PP x) ⊗ₖ (IdW) xs.length) * AD (UC xs.length v'))
    (ih : Ch f xs v' = (LA f ⊗ₖ (IdW) xs.length) * PS xs * X * PS xs) :
    Ch e (x :: xs) v = (LA e ⊗ₖ (IdW) (xs.length + 1)) * PS (x :: xs) *
      (AD X).submatrix (doubledSplit xs.length) (doubledSplit xs.length) * PS (x :: xs) := by
  rw [chart_string_eq_uncut, ← Matrix.mul_assoc, ← Matrix.mul_assoc] at ih
  have ht : AD ((LA f ⊗ₖ (IdW) xs.length) * PS xs) * AD (UC xs.length v') * AD (PS xs) =
      AD ((LA f ⊗ₖ (IdW) xs.length) * PS xs) * AD X * AD (PS xs) := by
    rw [← afterDoubled_mul, ← afterDoubled_mul, ← afterDoubled_mul, ← afterDoubled_mul, ih]
  rw [chart_string_eq_uncut, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  dsimp only [List.length_cons]
  rw [chart_string_cut_next M xfer roots conj keep positive d lxfer hpc R x xs hc hf hrel]
  exact insert_cut_split (doubledSplit xs.length) _ _ _ _ _ _ _
    (chart_string_cut_comm M xfer roots conj keep positive d lxfer hpc R x xs hc hf)
    (chart_string_absorb M xfer roots conj keep positive d lxfer hpc R x xs hc hf hrel).2.2 hv ht

end SymPlGH.Paper.Section15Steps
