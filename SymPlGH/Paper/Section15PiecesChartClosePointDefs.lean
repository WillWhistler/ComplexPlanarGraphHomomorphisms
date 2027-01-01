module

public import SymPlGH.Paper.Section15PiecesChartCloseUnitAppend
public import SymPlGH.Paper.Section15PiecesChartSignedReading

/-!
# The projected unit as a point of the one-letter domain

The coordinates of the coefficient omit the trivial tail of the
singleton word.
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
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "sL" => chartSingleLift M xfer roots conj keep positive d hpc k

set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "DP" => stringDomainProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Qd" => chartDomainProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Cp" => IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "NC" => InNumberedC M xfer roots conj keep positive d lxfer Wc R

open SymPlGH.Evaluation.Odd.Codes

set_option quotPrecheck false in
set_option hygiene false in
local notation "Su" => stringUnitVec M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "UN" => (frobRegAlg R).unit

set_option quotPrecheck false in
set_option hygiene false in
local notation "fl₀" => (chartUnitLift_exists M xfer roots conj keep positive d hpc).choose

set_option quotPrecheck false in
set_option hygiene false in
local notation "uF" => fun y => bundleUnitVec M xfer roots conj keep positive d hpc Z₀ fl₀ y ()

set_option quotPrecheck false in
set_option hygiene false in
local notation "sZ" => sL Z₀

/-- The unit of the pair bundle projected onto the selected summands. -/
def chartClosePoint (e : Fin k → ℂ) (i j : Cs.X centreSortJ) : Fin k × (Z₀).L → ℂ :=
  Qd e i j *ᵥ chartPure UN (bundleUnitVecL M xfer roots conj keep positive d hpc Z₀ fl₀)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Pt" => chartClosePoint M xfer roots conj keep positive d lxfer hpc R

/-- The projected coefficient is in the pair domain by construction. -/
theorem chart_close_point_mem (e : Fin k → ℂ) (i j : Cs.X centreSortJ) :
    Pt e i j ∈ chartDomain M xfer roots conj keep positive d lxfer hpc R e i j :=
  ⟨chartPure UN (bundleUnitVecL M xfer roots conj keep positive d hpc Z₀ fl₀), rfl⟩

/-- In the coordinates of the singleton lift the point is the projected word unit. -/
theorem chart_close_point_reindex (O : OuterOpening (shoreFamily M)) {e : Fin k → ℂ}
    (hc : Cp e) (hC : NC O e) (i j : Cs.X centreSortJ) :
    (fun w => Pt e i j (sZ w)) =
      DP e 1 (fun _ => (i,j)) *ᵥ chartPure UN (Su (uF) 1) := by
  rw [chart_string_domain_single M xfer roots conj keep positive d lxfer hpc R O hc hC i j]
  refine Eq.trans ?_ (Matrix.submatrix_mulVec_equiv (Qd e i j) (chartPure UN (Su (uF) 1)) (sZ) (sZ)).symm
  have h : chartPure UN (Su (uF) 1) ∘ (sZ).symm =
      chartPure UN (bundleUnitVecL M xfer roots conj keep positive d hpc Z₀ fl₀) := by
    funext ⟨a,b⟩
    change UN a * ((uF) b * 1) = UN a * (uF) b
    rw [mul_one]
  exact congrArg (fun v : Fin k × (Z₀).L → ℂ => (Qd e i j *ᵥ v) ∘ (sZ)) h.symm

end SymPlGH.Paper.Section15Steps
