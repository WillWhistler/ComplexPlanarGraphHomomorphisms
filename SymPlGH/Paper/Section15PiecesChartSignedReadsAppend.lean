module

public import SymPlGH.Paper.Section15PiecesChartSignedReadsMiddle
public import SymPlGH.Paper.Section15PiecesChartMulAppend

/-!
# The multiplication of two adjacent signed words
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

open SymPlGH.Even.Record (PassReaderNatural)

set_option linter.unusedSectionVars false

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
local notation "LO" => LiftObj M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordL M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "WT" => wordTensor M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "WC" => wordCrossB M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)
variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc k
set_option quotPrecheck false in
set_option hygiene false in
local notation "LWP" => liftWordProd M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "LWC" => liftWordCross M xfer roots conj keep positive d hpc (k := k)
set_option quotPrecheck false in
set_option hygiene false in
local notation "IK" => (1 : Matrix (Fin k) (Fin k) ℂ)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lf" => wordLeft M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "Rt" => wordRight M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "CL" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R
set_option quotPrecheck false in
set_option hygiene false in
local notation "COK" => cutOneKron M xfer roots conj keep positive d lxfer hpc R

variable {e : Fin k → ℂ} (ω : CutSignedCoords (CL e))
  (he : regAlgProd (frobRegAlg R) e e = e) (hc : RegAlgCentral (frobRegAlg R) e)
  (hC : ∀ W : List LO, Rt W e = Lf W e)
  {U V W U' V' : List LO}


open ChartRegularPair

set_option quotPrecheck false in
set_option hygiene false in
local notation "Read" => Reads M xfer roots conj keep positive d lxfer hpc hper R ω

set_option quotPrecheck false in
set_option hygiene false in
local notation "WA" => wordAppend M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "WX" => wordCross M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "AF" => liftFrame M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "assocL" => (show ChartSignedAppend.Assoc (AF) from fun _ _ _ => List.append_assoc _ _ _)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Sm" => stringMul M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "SMt" => strProdMat M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "SPm" => strProdMap M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Za" => zw_append (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) (lxfer := lxfer) (hpc := hpc)

include he hc hC in
/-- Reading a product reindexed by the given concatenation of words. -/
theorem chart_signed_reads_word (U V X : List LO) (hX : X = U ++ V)
    (μ : Matrix (WL U) (WL U × WL U) ℂ) (ν : Matrix (WL V) (WL V × WL V) ℂ)
    (a : Matrix (ω.S U) (ω.S (U ++ U)) ℂ) (b : Matrix (ω.S V) (ω.S (V ++ V)) ℂ)
    (hμ : Read (μ.submatrix id (WA U U)) a) (hν : Read (ν.submatrix id (WA V V)) b) :
    let sp := (Equiv.cast (congrArg WL hX)).trans (WA U V)
    Read (((wordMul (WX V U) μ ν).submatrix sp (Equiv.prodCongr sp sp)).submatrix id (WA X X))
      ((ChartSignedAppend.signedMul ω assocL U V a b).submatrix (Equiv.cast (congrArg ω.S hX))
        (Equiv.cast (congrArg ω.S (congrArg (fun W => W ++ W) hX)))) := by
  subst X
  exact chart_signed_reads_middle M xfer roots conj keep positive d lxfer hpc hper R
    ω he hc hC U V μ ν a b hμ hν

include he hc hC in
theorem chart_signed_reads_append (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ)
    (xs ys : List (Cs.X pieceSort))
    (a : Matrix (ω.S (zw xs.length)) (ω.S (zw xs.length ++ zw xs.length)) ℂ)
    (b : Matrix (ω.S (zw ys.length)) (ω.S (zw ys.length ++ zw ys.length)) ℂ)
    (hμ : Read (SMt μ xs.length) a) (hν : Read (SMt μ ys.length) b) :
    Read (SMt μ (xs ++ ys).length)
      ((ChartSignedAppend.signedMul ω assocL (zw xs.length) (zw ys.length) a b).submatrix
        (Equiv.cast (congrArg ω.S (Za xs ys)))
        (Equiv.cast (congrArg ω.S (congrArg (fun W => W ++ W) (Za xs ys))))) := by
  change Read ((Sm μ (xs ++ ys).length).submatrix id (WA _ _)) _
  rw [chart_mul_append M xfer roots conj keep positive d lxfer hpc μ xs ys]
  exact chart_signed_reads_word M xfer roots conj keep positive d lxfer hpc hper R ω he hc hC
    (zw xs.length) (zw ys.length) (zw (xs ++ ys).length) (Za xs ys)
    (Sm μ xs.length) (Sm μ ys.length) a b hμ hν

end SymPlGH.Paper.Section15Steps

