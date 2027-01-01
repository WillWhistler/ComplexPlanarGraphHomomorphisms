module

public import SymPlGH.Paper.Section15PiecesChartSignedReadsAppend
public import SymPlGH.Paper.Section15PiecesChartMulLift
public import SymPlGH.Paper.Section15PiecesChartMulTransport
public import SymPlGH.Paper.Section15PiecesChartCloseSupport

/-!
# Reading the graded multiplication of a concatenated string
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
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Obj" => LiftObj M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Kc" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Cp" => IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "NC" => InNumberedC M xfer roots conj keep positive d lxfer Wc R

local notation "Pr" => pieceProj M xfer roots conj keep positive d lxfer hpc R
local notation "LC" => leftCut M xfer roots conj keep positive d lxfer hpc R
local notation "RC" => rightCut M xfer roots conj keep positive d lxfer hpc R
local notation "WC" => WordChain M xfer roots conj keep positive d lxfer hpc R
local notation "SR" => StrRelW M xfer roots conj keep positive d lxfer hpc R
local notation "ORel" => OneRelW M xfer roots conj keep positive d lxfer hpc R
local notation "InvT" => InvTransport M xfer roots conj keep positive d lxfer hpc hper R
local notation "InvW" => InvTransportW M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc
local notation "WL" => wordL M xfer roots conj keep positive d hpc
local notation "ρW" => wordDWPass (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
  (positive := positive) (d := d) (hpc := hpc)
local notation "DW" => strType q [false, true]
local notation "PM" => strProdMat M xfer roots conj keep positive d hpc

local notation "LA" => leftMulR (frobRegAlg R)
local notation "NL" => numLeft M xfer roots conj keep positive d lxfer hpc R
local notation "NR" => numRight M xfer roots conj keep positive d lxfer hpc R
local notation "PD" => PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc
local notation "CP" => carriedPast M xfer roots conj keep positive d lxfer hpc R (V₀)
local notation "PR" => strProdMap M xfer roots conj keep positive d lxfer hpc R


set_option quotPrecheck false in
set_option hygiene false in
local notation "Za" => zw_append (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) (lxfer := lxfer) (hpc := hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Xw" => zw xs.length

set_option quotPrecheck false in
set_option hygiene false in
local notation "Yw" => zw ys.length

set_option quotPrecheck false in
set_option hygiene false in
local notation "Tw" => zw (xs ++ ys).length

set_option quotPrecheck false in
set_option hygiene false in
local notation "μ₁" => (ml * Uᴴ)

set_option quotPrecheck false in
set_option hygiene false in
local notation "assocL" => (show ChartSignedAppend.Assoc (liftFrame M xfer roots conj keep positive d lxfer hpc R) from fun _ _ _ => List.append_assoc _ _ _)

set_option maxHeartbeats 800000 in
/-- The graded product on all signed vectors comes from the actual word product. -/
theorem chart_signed_glue
    {U : Matrix ((Z₀).L × (Z₀).L) ((Z₀).juxt (Z₀)).L ℂ}
    {ml : Matrix (Z₀).L ((Z₀).juxt (Z₀)).L ℂ}
    (hU : IsProductLift (Z₀).base (Z₀).base ((Z₀).juxt (Z₀)).base
        (1 : Matrix ((Z₀).X.Xo × (Z₀).X.Xo) ((Z₀).X.Xo × (Z₀).X.Xo) ℂ) U)
    (hml : IsLiftOf ((Z₀).juxt (Z₀)).base (Z₀).base (pairsMul₀ d true (Z₀).X.incl) ml)
    (O : OuterOpening (shoreFamily M)) {e f : Fin k → ℂ}
    (hc : Cp e) (hC : NC O e) (hf : Cp f) (hF : NC O f)
    (τ : CalcReading (Kc e) (Kc f)) (xs : List (Cs.X pieceSort)) (hch : WC O xs e f)
    (hinv : InvT xs e f τ.τ) (hiw : InvW xs e f τ.τ)
    (ω : CutSignedCoords (Kc e)) (hsplit : ChartSignedAppend.SplitAssoc ω)
    (ys : List (Cs.X pieceSort)) :
    GradedGlue ((Equiv.cast (congrArg ω.S (Za xs ys))).trans (ω.split Xw Yw))
      (ω.par Xw) (ω.par Yw)
      (ω.ω (Xw ++ Xw) Xw (PR e μ₁ xs.length)) (ω.split Xw Xw)
      ((ω.carried τ).ω (Yw ++ Yw) Yw (PR f μ₁ ys.length)) (ω.split Yw Yw)
      (ω.ω (Tw ++ Tw) Tw (PR e μ₁ (xs ++ ys).length)) (ω.split Tw Tw) := by
  have hm (a : Fin k → ℂ) (n : ℕ) :=
    chart_strProdMap_mem M xfer roots conj keep positive d lxfer hpc hper R hU hml a n
  have ht := chart_mul_transport M xfer roots conj keep positive d lxfer hpc hper R
    hU hml O hc hC hf hF τ xs hch hinv hiw ys.length (fun a => hm a ys.length)
  rw [carried_omega, ht]
  have h := chart_signed_reads_append M xfer roots conj keep positive d lxfer hpc hper R
    ω hc.2.1 hc.1 (chart_word_agree_of_inNumberedC M xfer roots conj keep positive d lxfer hpc R O hC)
    μ₁ xs ys (ω.ω (Xw ++ Xw) Xw (PR e μ₁ xs.length)) (ω.ω (Yw ++ Yw) Yw (PR e μ₁ ys.length))
    ⟨hm e xs.length, rfl⟩ ⟨hm e ys.length, rfl⟩
  have heq : ω.ω (Tw ++ Tw) Tw (PR e μ₁ (xs ++ ys).length) = _ := h.2
  rw [heq]
  exact ChartSignedAppend.glue_cast ω assocL hsplit Xw Yw _ _ Tw (Za xs ys)

end SymPlGH.Paper.Section15Steps

