module

public import SymPlGH.Paper.Section15PiecesChartStringLaws
public import SymPlGH.Paper.Section15PiecesChartStringRight

/-!
# Support and right linearity of the chart of a string

The two support equations follow from multiplication of compressed
operators with the identity inserted at either end.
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
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

private theorem chart_comp_support {Y : Type} [Fintype Y] [DecidableEq Y]
    (E S U : Matrix Y Y ℂ) (hE : E * E = E) (hS : S * S = S)
    (hSE : S * E = E * S) (hEU : E * U = U * E) (hSU : S * U = U * S) :
    E * S * (E * (S * U * S)) = E * (S * U * S) ∧
      E * (S * U * S) * (E * S) = E * (S * U * S) := by
  constructor
  · simpa only [Matrix.mul_one, hS] using
      chart_comp_mul E S 1 U U hE hS hSE (by rw [Matrix.mul_one, Matrix.one_mul]) hSU (Matrix.one_mul U)
  · simpa only [Matrix.mul_one, hS] using
      chart_comp_mul E S U 1 U hE hS hSE hEU (by rw [Matrix.mul_one, Matrix.one_mul]) (Matrix.mul_one U)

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

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wd" => fun n => wordL M xfer roots conj keep positive d hpc (zeroWord M xfer roots conj keep positive d hpc n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "U₀" => bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) Z₀

set_option quotPrecheck false in
set_option hygiene false in
local notation "ZW" => zeroWord M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ps" => pieceString M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "Ch" => pieceStringChart M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "Nr" => numRightString M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "Tn" => fun n => strType q (doubledWord n)

/-- Every value of the chart belongs to the right-linear endomorphisms
supported on the cut string. -/
theorem chart_string_supported {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (he : leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (Z₀).L (Z₀).L ℂ) =
      SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R (U₀)) e)
    (xs : List (Cs.X pieceSort))
    (v : liftL M xfer roots conj keep positive d hpc k (ZW xs.length) → ℂ) :
    ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((Tn) xs.length) ((Tn) xs.length) ℂ)) * Ps xs) *
        Ch e xs v = Ch e xs v ∧
      Ch e xs v * ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((Tn) xs.length) ((Tn) xs.length) ℂ)) *
        Ps xs) = Ch e xs v ∧
      ∀ z, Ch e xs v * Nr xs.length z = Nr xs.length z * Ch e xs v := by
  have h := chart_comp_support _ _ _
    (chart_string_cut_idem M xfer roots conj keep positive d lxfer hpc R hc xs)
    (chart_pieceString_idem M xfer roots conj keep positive d lxfer hpc R xs)
    (chart_pieceString_leftLinear M xfer roots conj keep positive d lxfer hpc R xs e)
    (chart_uncut_comm_e M xfer roots conj keep positive d lxfer hpc R hc he xs.length v)
    (chart_uncut_piece_comm M xfer roots conj keep positive d lxfer hpc R xs v)
  rw [← chart_string_eq_uncut M xfer roots conj keep positive d lxfer hpc R e xs v] at h
  exact ⟨h.1, h.2, chart_string_right M xfer roots conj keep positive d lxfer hpc R e xs v⟩

end SymPlGH.Paper.Section15Steps
