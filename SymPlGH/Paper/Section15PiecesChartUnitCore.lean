module

public import SymPlGH.Paper.Section15PiecesChartLetterVector
public import SymPlGH.Paper.Section15PiecesChartLetterUnit
public import SymPlGH.Paper.Section15PiecesChartAfterUnit
public import SymPlGH.Paper.Section15PiecesChartStringLinear

/-!
# Lemma 15.75 · The product unit under the uncompressed string action
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

open SymPlGH.Evaluation.Odd.Codes
open scoped ComplexOrder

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
local notation "B₀" => chartSlices M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "DW" => strType q [false, true]

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "U₀" => bundleJointCarrier lxfer Wc Z₀
set_option quotPrecheck false in
set_option hygiene false in
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc


set_option quotPrecheck false in
set_option hygiene false in
local notation "Wd" => fun n => wordL M xfer roots conj keep positive d hpc (zeroWord M xfer roots conj keep positive d hpc n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Su" =>  stringUnitVec M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lc" => letterChart M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Pr" => pieceProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Sc" => stringChartCore M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ps" => pieceString M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Uw" => unitVecW M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Pa" => passBlockDW M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ap" => afterPassDW M xfer roots conj keep positive d lxfer hpc R

set_option maxHeartbeats 1800000 in
/-- The uncompressed recursion already takes the product unit to the whole piece projection.
The only passage hypothesis used is the passage of the unit of the tail. -/
theorem chart_string_unit_core (u : (Z₀).L → ℂ)
    (hu : (∑ l, u l • B₀ l) = 1)
    (hv : ∀ (n : ℕ) (w' : (Wd) n), (∑ w, Su u n w • Pa (Zw n) w w') =
      Su u n w' • (1 : Matrix DW DW ℂ)) (xs : List (Cs.X pieceSort)) :
    Sc xs (chartPure (frobRegAlg R).unit (Su u xs.length)) = Ps xs := by
  induction xs with
  | nil =>
    rw [stringChartCore, pieceString]
    simp only [List.length_nil, chartPure, stringUnitVec, mul_one,
      leftMulR_unit', Matrix.one_kronecker_one]
  | cons x xs ih =>
    let K := fun w => Sc xs (Uw (Zw xs.length) w)
    have hafter := chart_after_pass_unit M xfer roots conj keep positive d lxfer hpc R
      (Zw xs.length) (Su u xs.length) K (hv xs.length)
    have hex : (∑ w, Su u xs.length w • K w) = Ps xs :=
      (chart_string_unit_expand M xfer roots conj keep positive d lxfer hpc R xs (Su u xs.length)).trans ih
    rw [hex] at hafter
    have hletter := chart_letter_vec M xfer roots conj keep positive d lxfer hpc R x u
      (chart_letter_unit M xfer roots conj keep positive d lxfer hpc R x u hu)
      (chart_letter_smul M xfer roots conj keep positive d lxfer hpc R x) xs.length
      (fun w => Ap (Zw xs.length) w K)
    rw [hafter] at hletter
    rw [stringChartCore, pieceString]
    exact congrArg (fun A => A.submatrix (doubledSplit xs.length) (doubledSplit xs.length)) hletter

end SymPlGH.Paper.Section15Steps

