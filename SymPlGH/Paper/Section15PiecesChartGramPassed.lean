module

public import SymPlGH.Paper.Section15PiecesChartGramWitness
public import SymPlGH.Paper.Section15PiecesChartBlockLift
public import SymPlGH.Paper.Section15PiecesChartBundleOrth
public import SymPlGH.Paper.Section15PiecesT2_1572Lifts
public import SymPlGH.Paper.Section15ChartActionNatural

/-!
# The whole chart Gram passes every lift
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
  (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)
set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc
local notation "B₀" => chartAction M xfer roots conj keep positive d hpc
local notation "DW" => strType q [false, true]

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc
local notation "U₀" => bundleJointCarrier lxfer Wc Z₀
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc

/-- The Gram of the whole chart passes every lift, with the crossing in
the direction of the equation for maps of lifts. -/
theorem pieceChartGram₀_pass (x : Cs.X pieceSort) (Z : LiftObj M xfer roots conj keep positive d hpc) :
    let Gr := pieceChartGram₀ M xfer roots conj keep positive d lxfer hpc R x
    liftPass M xfer roots conj keep positive d hpc (k := k) Z₀ Z * (Gr ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) =
      carriedPast M xfer roots conj keep positive d lxfer hpc R (bundleJointCarrier lxfer Wc Z) Gr *
        liftPass M xfer roots conj keep positive d hpc (k := k) Z₀ Z := by
  let P := R.carrierPass (bundleJointCarrier lxfer Wc Z)
  let K := bundleCross M xfer roots conj keep positive d Z Z₀
  let V := bundlePassB M xfer roots conj keep positive d Z [false,true]
  have hp := R.carrierPass_unitary (bundleJointCarrier lxfer Wc Z)
  have hk := Corner.bundleCross_unitary M xfer roots conj keep positive d Z Z₀ lxfer
  have hv := bundlePassB_unitary M xfer roots conj keep positive d Z [false,true]
  have hn := chartAction_natural M xfer roots conj keep positive d hpc lxfer Z
  have ho := chart_bundlePass_orth M xfer roots conj keep positive d lxfer hpc Z
  have hg := liftDoubledPass_mul_liftPieceProj M xfer roots conj keep positive d lxfer hpc R Z x
  have h := chart_gram_after P K V B₀ (pieceProj M xfer roots conj keep positive d lxfer hpc R x)
    hp hk.symm hv.symm hn ho.1 ho.2 hg
  have he : Kᴴ = bundleCross M xfer roots conj keep positive d Z₀ Z :=
    (Corner.bundleCross_eq_conjTranspose M xfer roots conj keep positive d Z₀ Z lxfer).symm
  rw [he] at h
  exact h
end SymPlGH.Paper.Section15Steps

