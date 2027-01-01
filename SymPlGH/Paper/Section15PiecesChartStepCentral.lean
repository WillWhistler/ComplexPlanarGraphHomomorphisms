module

public import SymPlGH.Paper.Section15PiecesChartStepDiag
public import SymPlGH.Paper.Section15PiecesChartActionStar
public import SymPlGH.Paper.Section15PiecesChartLaws

/-!
# Lemma 15.75 · Central multiplication and the whole chart Gram

The whole chart respects the lifted pair product and has image closed under
adjoints. To obtain commutation with the domain projection, it suffices that
multiplication by one element on either side is the domain projection.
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
variable (x : Cs.X pieceSort)
set_option quotPrecheck false in
set_option hygiene false in
local notation "G₀" => pieceProj M xfer roots conj keep positive d lxfer hpc R x
set_option quotPrecheck false in
set_option hygiene false in
local notation "Ch" => pieceChartWhole M xfer roots conj keep positive d lxfer hpc R x
set_option quotPrecheck false in
set_option hygiene false in
local notation "Gr" => pieceChartGram₀ M xfer roots conj keep positive d lxfer hpc R x
set_option quotPrecheck false in
set_option hygiene false in
local notation "L₀" => liftLeft M xfer roots conj keep positive d lxfer hpc R Z₀
set_option quotPrecheck false in
set_option hygiene false in
local notation "Chₑ" => pieceChartN M xfer roots conj keep positive d lxfer hpc R

variable {e : Fin k → ℂ} (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
  {O : OuterOpening (shoreFamily M)}
  (hC : InNumberedC M xfer roots conj keep positive d lxfer Wc R O e)

variable (i j : Cs.X centreSortJ)
set_option quotPrecheck false in
set_option hygiene false in
local notation "D₀" => chartDomain M xfer roots conj keep positive d lxfer hpc R e i j
set_option quotPrecheck false in
set_option hygiene false in
local notation "Pcut" => chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j
set_option quotPrecheck false in
set_option hygiene false in
local notation "Ecut" => leftCut M xfer roots conj keep positive d lxfer hpc R e G₀
local notation "CA" => cutPieceAlgebra M xfer roots conj keep positive d lxfer hpc R e G₀
local notation "Bsl" => chartSliceArray (chartSlices M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "U₀" => bundleJointCarrier lxfer Wc Z₀
set_option quotPrecheck false in
set_option hygiene false in
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc
local notation "Q₀" => frobRefPass R U₀
local notation "Vp" => doubledPass M xfer roots conj keep positive d lxfer hpc R
local notation "Mp" => liftChartProduct (frobRegAlg R) Q₀

/-- The image of the whole chart is closed under adjoints. -/
theorem chart_step_whole_star (a : Fin k × (Z₀).L → ℂ) : ∃ b, Ch b = (Ch a)ᴴ := by
  obtain ⟨S₀, hs⟩ := chartSlices_star_exists M xfer roots conj keep positive d lxfer hpc
  have hn := chartSlices_carrierPass_natural M xfer roots conj keep positive d lxfer hpc R
    (chartSlices_natural M xfer roots conj keep positive d lxfer hpc)
  refine ⟨liftChartStar (frobRegAlg R) Q₀ S₀ a, ?_⟩
  exact (balancedChart_star (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) Vp
    (passLeft_of_passMul _ _ (frobRefPass_productLaw R V₀)) (frobRefPass_unit R V₀)
    Q₀ B₀ hn rfl S₀ hs (fun _ => frobRegAlg_leftMulR_adj R _) G₀
    (pieceProj_herm M xfer roots conj keep positive d lxfer hpc R x) a).symm

/-- The product in the whole chart uses the same array of structure constants as the slices. -/
theorem chart_step_whole_mul (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ)
    (hm : ∀ a b, B₀ a * B₀ b = ∑ l, μ l (a,b) • B₀ l)
    (a b : Fin k × (Z₀).L → ℂ) :
    Ch a * Ch b = Ch (Mp μ a b) := by
  have hn := chartSlices_carrierPass_natural M xfer roots conj keep positive d lxfer hpc R
    (chartSlices_natural M xfer roots conj keep positive d lxfer hpc)
  exact balancedChart_mul (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) Vp
    (passLeft_of_passMul _ _ (frobRefPass_productLaw R V₀)) (frobRefPass_unit R V₀)
    Q₀ B₀ hn μ hm G₀ (pieceProj_idem M xfer roots conj keep positive d lxfer hpc R x)
    a b (pieceProj_comm_liftChart_printed M xfer roots conj keep positive d lxfer hpc R x b)

/-- It suffices to move the projection between the two factors after applying the chart. -/
theorem chart_step_comm_of_balanced (hProj : Pcut * Pcut = Pcut ∧ (Pcut)ᴴ = Pcut)
    (hb : ∀ a b, Ch (Pcut *ᵥ a) * Ch b = Ch a * Ch (Pcut *ᵥ b)) :
    Gr * Pcut = Pcut * Gr := by
  rw [← pieceChartWhole_gram]
  exact chart_gram_comm_of_balanced Ch Pcut hProj
    (chart_step_whole_star M xfer roots conj keep positive d lxfer hpc R x) hb

/-- Multiplication by the same element on either side gives the required commutation.
No separate formula for the adjoint of this element is required. -/
theorem chart_step_comm_of_central (hProj : Pcut * Pcut = Pcut ∧ (Pcut)ᴴ = Pcut)
    (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ)
    (hm : ∀ a b, B₀ a * B₀ b = ∑ l, μ l (a,b) • B₀ l)
    (hz : ∃ z, ∀ a, Mp μ z a = Pcut *ᵥ a ∧ Mp μ a z = Pcut *ᵥ a) :
    Gr * Pcut = Pcut * Gr := by
  obtain ⟨z,hz⟩ := hz
  have h := chart_step_whole_mul M xfer roots conj keep positive d lxfer hpc R x μ hm
  refine chart_step_comm_of_balanced M xfer roots conj keep positive d lxfer hpc R x i j hProj ?_
  intro a b
  rw [← (hz a).2, ← (hz b).1, ← h a z, ← h z b, Matrix.mul_assoc]

include hc hC in
/-- The scalar Gram on the full chart follows from the central multiplication
identity for the lifted product of pairs and the diagonal law on one active domain. -/
theorem chart_step_single_of_central (hProj : Pcut * Pcut = Pcut ∧ (Pcut)ᴴ = Pcut)
    (hs : ∃ c : ℂ, ∀ a ∈ D₀, star a ⬝ᵥ Gr *ᵥ a = c * (star a ⬝ᵥ a))
    (ha : ∃ a ∈ D₀, Chₑ e G₀ a ≠ 0)
    (hsurj : ∀ T ∈ CA, ∃ a ∈ D₀, Chₑ e G₀ a = T)
    {U : Matrix ((Z₀).L × (Z₀).L) ((Z₀).juxt (Z₀)).L ℂ}
    {ml : Matrix (Z₀).L ((Z₀).juxt (Z₀)).L ℂ}
    (hU : IsProductLift (Z₀).base (Z₀).base ((Z₀).juxt (Z₀)).base
        (1 : Matrix ((Z₀).X.Xo × (Z₀).X.Xo) ((Z₀).X.Xo × (Z₀).X.Xo) ℂ) U)
    (hml : IsLiftOf ((Z₀).juxt (Z₀)).base (Z₀).base (pairsMul₀ d true (Z₀).X.incl) ml)
    (hz : ∃ z, ∀ a, Mp (ml * Uᴴ) z a = Pcut *ᵥ a ∧ Mp (ml * Uᴴ) a z = Pcut *ᵥ a) :
    ∃ c : ℂ, c ≠ 0 ∧ chartClosedGram Bsl Ecut = c • Pcut :=
  chart_step_single_of_comm M xfer roots conj keep positive d lxfer hpc R x hc hC i j hProj hs ha hsurj
    (chart_step_comm_of_central M xfer roots conj keep positive d lxfer hpc R x i j hProj (ml * Uᴴ)
      (chartSlices_mul M xfer roots conj keep positive d lxfer hpc hU hml) hz)

end SymPlGH.Paper.Section15Steps
