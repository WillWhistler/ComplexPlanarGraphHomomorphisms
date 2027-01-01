module

public import SymPlGH.Paper.Section15PiecesChartSignedForm
public import SymPlGH.Paper.Section15PiecesChartSignedMem
public import SymPlGH.Paper.Section15PiecesChartSignedCompress

/-!
# The signed image of the whole Gram gives the diagonal scalar law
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

open SymPlGH.Algebra.SuperStar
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
set_option quotPrecheck false in
set_option hygiene false in
local notation "B₀" => chartAction M xfer roots conj keep positive d hpc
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
local notation "P₀" => doubledPass M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "A₀" => liftChart (frobRegAlg R) P₀ (chartSlices M xfer roots conj keep positive d hpc)
set_option quotPrecheck false in
set_option hygiene false in
local notation "L₀" => liftLeft M xfer roots conj keep positive d lxfer hpc R Z₀
set_option quotPrecheck false in
set_option hygiene false in
local notation "Chₑ" => pieceChartN M xfer roots conj keep positive d lxfer hpc R

variable {e : Fin k → ℂ} (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)

variable (i j : Cs.X centreSortJ)
set_option quotPrecheck false in
set_option hygiene false in
local notation "D₀" => chartDomain M xfer roots conj keep positive d lxfer hpc R e i j
set_option quotPrecheck false in
set_option hygiene false in
local notation "ch" => pieceChartOn M xfer roots conj keep positive d lxfer hpc R e G₀ D₀

set_option quotPrecheck false in
set_option hygiene false in
local notation "Pcut" => chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j
set_option quotPrecheck false in
set_option hygiene false in
local notation "wL" => chartSingleLift M xfer roots conj keep positive d hpc k Z₀
set_option quotPrecheck false in
set_option hygiene false in
local notation "Kc" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e
set_option quotPrecheck false in
set_option hygiene false in
local notation "Xc" => [Z₀]
set_option quotPrecheck false in
set_option hygiene false in
local notation "Qcut" => (Pcut).submatrix wL wL
set_option quotPrecheck false in
set_option hygiene false in
local notation "Gcut" => (L₀ e * Gr).submatrix wL wL

include hc in
/-- The diagonal identity required by the chart count. All data for the
two multiplications are taken in the signed image of the two summands. -/
theorem pieceChartGram₀_diag_of_signed (ω : CutSignedCoords Kc)
    {B B' : FinSuperStarAlgebra} (hB : B.GradedSimple) (hB' : B'.GradedSimple)
    (hi : Pcut * Pcut = Pcut) (hh : (Pcut)ᴴ = Pcut) (hQ : Qcut ∈ (Kc).maps Xc Xc)
    (J : Matrix (ω.S Xc) (Fin B.N × Fin B'.N) ℂ)
    (hj : J * Jᴴ = ω.ω Xc Xc Qcut) (hiso : Jᴴ * J = 1)
    (hp : parityOpS (ω.par Xc) * J = J * gParity B B')
    (hl' : ∀ a b, (Jᴴ * ω.ω Xc Xc Gcut * J) * gLeft B B' a b = gLeft B B' a b * (Jᴴ * ω.ω Xc Xc Gcut * J))
    (hr' : ∀ a b, (Jᴴ * ω.ω Xc Xc Gcut * J) * gRight B B' a b = gRight B B' a b * (Jᴴ * ω.ω Xc Xc Gcut * J)) :
    ∃ c : ℂ, ∀ a ∈ D₀, star a ⬝ᵥ Gr *ᵥ a = c * (star a ⬝ᵥ a) := by
  have hG := pieceChartGram₀_cut_mem M xfer roots conj keep positive d lxfer hpc hper R x (e := e)
  have hid : Qcut * Qcut = Qcut := by
    rw [Matrix.submatrix_mul_equiv, hi]
  obtain ⟨c,hc'⟩ := chart_signed_compress ω (X := Xc) hB hB' Gcut Qcut hG hQ
    (fun _ _ h h' => cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 h h')
    hid J hj hiso hp hl' hr'
  have hL := chartDomainProj_left M xfer roots conj keep positive d lxfer hpc R hc i j
  have hcomm := (pieceChartGram₀_isLiftMap M xfer roots conj keep positive d lxfer hpc hper R x).2.1 e
  exact ⟨c, chart_compressed_form wL Pcut (L₀ e) Gr hi hh hL hcomm.symm c hc'⟩
end SymPlGH.Paper.Section15Steps

