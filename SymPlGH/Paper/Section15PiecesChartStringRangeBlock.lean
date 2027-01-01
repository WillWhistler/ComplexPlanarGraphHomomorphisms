module

public import SymPlGH.Paper.Section15PiecesChartStringRangeFirst
public import SymPlGH.Paper.Section15PiecesChartStringSpan
public import SymPlGH.Paper.Section15PiecesChartWordPassDual

/-!
# Lemma 15.75 · Reconstructing a block in the string chart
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

set_option quotPrecheck false in
set_option hygiene false in
local notation "Tn" => fun n => strType q (doubledWord n)


set_option quotPrecheck false in
set_option hygiene false in
local notation "SU" => stringChartU M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Qs" => wordNumPass M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Cw" => liftWordCarrier M xfer roots conj keep positive d lxfer hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Pd" => liftWordPassDW M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Cs₀" => stringCarrier M xfer roots conj keep positive d lxfer hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Sr" => stringSlices M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ss" => stringNumPass M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "VV" => fun n => liftL M xfer roots conj keep positive d hpc k (Zw n) → ℂ

set_option quotPrecheck false in
set_option hygiene false in
local notation "EK" => fun (e : Fin k → ℂ) (n : ℕ) => leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((Tn) n) ((Tn) n) ℂ)

set_option quotPrecheck false in
set_option hygiene false in
local notation "GU" => fun x e => leftCut M xfer roots conj keep positive d lxfer hpc R e (Pr x)

set_option quotPrecheck false in
set_option hygiene false in
local notation "LC" => liftChart (frobRegAlg R) (frobRefPass R (V₀)) B₀

set_option quotPrecheck false in
set_option hygiene false in
local notation "CC" => R.carrierPass (V₀)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ku" => fun n j => SU n (Uw (Zw n) j)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Rt" => numRightString M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "AD" => afterDoubled M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Sch" => pieceStringChart M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "GC" => fun x e n => (GU) x e ⊗ₖ (1 : Matrix ((Tn) n) ((Tn) n) ℂ)

set_option quotPrecheck false in
set_option hygiene false in
local notation "GG" => fun x n => Pr x ⊗ₖ (1 : Matrix ((Tn) n) ((Tn) n) ℂ)

set_option quotPrecheck false in
set_option hygiene false in
local notation "IT" => fun n => (1 : Matrix ((Tn) n) ((Tn) n) ℂ)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Rp" => fun e xs => (EK) e (List.length xs) * Ps xs

set_option quotPrecheck false in
set_option hygiene false in
local notation "CP" => IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "RC" => rightCut M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Vim" => chartSplitRange M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "FL" => fun (i : Fin k) => leftMulR (frobRegAlg R) (Pi.single i 1)

set_option quotPrecheck false in
set_option hygiene false in
local notation "RF" => fun B i => chartRightFactor (CC) B ((FL) i)

set_option quotPrecheck false in
set_option hygiene false in
local notation "AA" => fun n w => afterP (CC) (Pd (Zw n)) w ((Ku) n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "DL" => fun x e xs => (GC) x e (List.length xs) * AD (Ps xs)

set_option quotPrecheck false in
set_option hygiene false in
local notation "ER" => fun x xs => (GG) x (List.length xs) * AD (Ps xs)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Zc" => fun n => (Fin k × (Tn) n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Cb" => chartStringBlock (CC)

set_option maxHeartbeats 1400000 in
/-- Reconstruct a block with a tail taken from the chart of the next cut. -/
theorem chart_range_block (x : Cs.X pieceSort) (xs : List (Cs.X pieceSort))
    {e f : Fin k → ℂ} (hc : CP e) (hf : CP f)
    (hee : (GU) x e = RC f (Pr x))
    (hon : ∀ T ∈ cutPieceAlgebra M xfer roots conj keep positive d lxfer hpc R e (Pr x),
      ∃ a, pieceChartN M xfer roots conj keep positive d lxfer hpc R e (Pr x) a = T)
    (hD : (DL) x e xs * AD ((Rp) f xs) = (DL) x e xs)
    (hE : AD (Ps xs) * (ER) x xs = (ER) x xs)
    (A : Matrix DW DW ℂ) (v : (VV) xs.length) :
    (DL) x e xs * Cb A (Sch f xs v) * (ER) x xs ∈ Vim e x xs := by
  obtain ⟨U,hu⟩ := chartWord_pass_dual M xfer roots conj keep positive d lxfer hpc xs.length
  have hex : SU xs.length v =
      ∑ i, ∑ j, v (i,j) • (((FL) i ⊗ₖ (IT) xs.length) * (Ku) xs.length j) := by
    rw [stringChartU_expand]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    rw [stringChartU_unitVecW]
  rw [chart_string_split, hex]
  exact chart_string_span (CC) (R.carrierPass_unitary (V₀)).2 (Pd (Zw xs.length))
    ((Ku) xs.length) U hu (FL) ((DL) x e xs) ((ER) x xs) ((Rp) f xs) (Ps xs)
    (Vim e x xs) hD hE
    (chart_range_first M xfer roots conj keep positive d lxfer hpc R x xs hc hf hee hon) A v

end SymPlGH.Paper.Section15Steps

