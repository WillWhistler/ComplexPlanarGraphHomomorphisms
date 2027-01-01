module

public import SymPlGH.Paper.Section15PiecesChartDualReading
public import SymPlGH.Paper.Section15PiecesChartDualMetric

/-!
# The metric of a reading and idempotence of the physical unit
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

set_option quotPrecheck false in
set_option hygiene false in
local notation "bc" => bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "B₀" => chartSlices M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "sL" => chartSingleLift M xfer roots conj keep positive d hpc k

set_option quotPrecheck false in
set_option hygiene false in
local notation "DWn" => fun (n : ℕ) => strType q (doubledWord n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "DV" => vecCol M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "DP" => stringDomainProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "DRead" => ChartDualReading M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "RLaws" => ReadingLaws M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Kc" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Cp" => IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "NC" => InNumberedC M xfer roots conj keep positive d lxfer Wc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Phys" => ReadingLawsPhys M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "PA" => Cs.X centreSortJ × Cs.X centreSortJ

set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Spm" => strProdMap M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Su" => stringUnitVec M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "UV" => fun u e n p => DP e n p *ᵥ chartPure (frobRegAlg R).unit (Su u n)

/-- The weighted metric needed in adjunction follows from the reading alone
once the trace of the physical identity is known. -/
theorem chart_dual_reading_metric (e : Fin k → ℂ)
    (ω : CutSignedCoords (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e))
    (ys : List (Cs.X pieceSort)) (pairs : Fin ys.length → Cs.X centreSortJ × Cs.X centreSortJ)
    (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ)
    (Sw : Matrix (wordL M xfer roots conj keep positive d hpc (zw ys.length))
      (wordL M xfer roots conj keep positive d hpc (zw ys.length)) ℂ)
    (one : LL k (zw ys.length) → ℂ)
    (m : Matrix (LL k (zw ys.length)) (LL k (zw ys.length ++ zw ys.length)) ℂ)
    (S : Type) [Fintype S] [DecidableEq S] (par : S → ZMod 2)
    (Ξ : (ω.S (zw ys.length) → ℂ) →ₗ[ℂ] Matrix S S ℂ) (dd δ : ℂ)
    (hc : Cp e) (h : DRead e ω ys pairs μ Sw one m S par Ξ dd δ)
    (ht : ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((DWn) ys.length) ((DWn) ys.length) ℂ)) *
      pieceString M xfer roots conj keep positive d lxfer hpc R ys).trace =
      dd ^ ys.length * (leftMulR (frobRegAlg R) e).trace) :
    ChartDualMetric M xfer roots conj keep positive d lxfer hpc hper R e ω ys pairs δ := by
  obtain ⟨a, b, c, g, j, l, m', hs⟩ := h.1
  exact chart_dual_metric_of_col M xfer roots conj keep positive d lxfer hpc hper R hc ω ys pairs
    (μ := μ) (Sw := Sw) (one := one) ⟨a, b, c, g, j, l, m'⟩ hs.2.2.2.2.2.2.1.1
    (ht.trans (mul_comm _ _)) h.2.2.1

/-- The unit of the physical chart is idempotent under its actual multiplication. -/
theorem chart_dual_unit_product (e : Fin k → ℂ)
    (ys : List (Cs.X pieceSort)) (pairs : Fin ys.length → Cs.X centreSortJ × Cs.X centreSortJ)
    (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ)
    (Sw : Matrix (wordL M xfer roots conj keep positive d hpc (zw ys.length))
      (wordL M xfer roots conj keep positive d hpc (zw ys.length)) ℂ)
    (one : LL k (zw ys.length) → ℂ)

    (hp : Phys e ys pairs μ Sw one) :
    liftChartProduct (frobRegAlg R) (wordNumPass M xfer roots conj keep positive d lxfer hpc R ys.length)
      (stringMul M xfer roots conj keep positive d hpc μ ys.length) one one = one := by
  obtain ⟨-, hmul, ⟨hm, hch⟩, -, -, hinj, hr⟩ := hp
  obtain ⟨hmm, hhh⟩ := hmul one hm one hm
  refine hinj hmm hm ?_
  rw [hhh]
  have hf := ((hr _).mp ⟨one, hm, rfl⟩).1
  rwa [← hch] at hf

end SymPlGH.Paper.Section15Steps

