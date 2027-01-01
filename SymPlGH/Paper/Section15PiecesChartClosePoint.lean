module

public import SymPlGH.Paper.Section15PiecesChartClosePointDefs
public import SymPlGH.Paper.Section15ChartDomainCalc

/-!
# The signed column of the projected one-letter unit

Composition in the calculus identifies the signed column of the point
with the signed projection applied to the signed unit column.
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

set_option quotPrecheck false in
set_option hygiene false in
local notation "Pt" => chartClosePoint M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "VC" => vecCol M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Cc" => chartCoeffCol M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Uc" => fun e i j => VC (zw 1) (DP e 1 (fun _ => (i,j)) *ᵥ chartPure UN (Su (uF) 1))

set_option quotPrecheck false in
set_option hygiene false in
local notation "Kc" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordLeft M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "U₀" => ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroPairUnitCol M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Sc" => signedCol M xfer roots conj keep positive d lxfer hpc hper R

private theorem chart_close_point_col_mul {I J K : Type} [Fintype J] [Fintype K]
    (P : Matrix I J ℂ) (U : Matrix J K ℂ) :
    stringColOf (P * U) = P *ᵥ stringColOf U := by
  have h {X : Type} (T : Matrix X K ℂ) : stringColOf T = T *ᵥ fun _ => 1 := by
    funext x
    simp [stringColOf, Matrix.mulVec, dotProduct]
  rw [h, h, Matrix.mulVec_mulVec]

/-- The coefficient column of the projected unit is the singleton string's unit column. -/
theorem chart_close_point_coeff (O : OuterOpening (shoreFamily M)) {e : Fin k → ℂ}
    (hc : Cp e) (hC : NC O e) (i j : Cs.X centreSortJ) :
    Cc (Pt e i j) = (Uc) e i j :=
  congrArg (VC [Z₀]) (chart_close_point_reindex M xfer roots conj keep positive d lxfer hpc R O hc hC i j)

include hper in
/-- The cut unit can be used before projecting onto the two summands. -/
theorem chart_close_point_coeff_cut (O : OuterOpening (shoreFamily M)) {e : Fin k → ℂ}
    (hc : Cp e) (hC : NC O e) (i j : Cs.X centreSortJ) :
    Cc (Pt e i j) = (Qd e i j).submatrix (sZ) (sZ) * (WL [Z₀] e * U₀) := by
  let E : SignedCoordsAt.LiftCut M xfer roots conj keep positive d lxfer hpc R :=
    ⟨e, hc, chart_word_agree_of_inNumberedC M xfer roots conj keep positive d lxfer hpc R O hC⟩
  have hp := chartDomainProj_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e i j
  have hpl := (SignedCoordsAt.isLiftBimod_of_mem M xfer roots conj keep positive d lxfer hpc hper R E hp).1
  rw [← Matrix.mul_assoc, hpl e, cutLiftCalc_cut_mul M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hp]
  exact (chart_close_point_coeff M xfer roots conj keep positive d lxfer hpc R O hc hC i j).trans
    (chart_close_unit_single M xfer roots conj keep positive d lxfer hpc hper R O hc hC (uF) i j)

/-- The projected unit is a point of the calculus, with signed readings in
both the coordinates of the string and the coordinates of the cut unit. -/
theorem chart_close_point (O : OuterOpening (shoreFamily M)) {e : Fin k → ℂ}
    (hc : Cp e) (hC : NC O e) (ω : CutSignedCoords (Kc e)) (i j : Cs.X centreSortJ) :
    Pt e i j ∈ chartDomain M xfer roots conj keep positive d lxfer hpc R e i j ∧
    IsCalcPoint M xfer roots conj keep positive d lxfer hpc hper R e (Pt e i j) ∧
    Sc ω (Pt e i j) = stringColOf (ω.ω [] [Z₀] ((Uc) e i j)) ∧
    Sc ω (Pt e i j) = ω.ω [Z₀] [Z₀] ((Qd e i j).submatrix (sZ) (sZ)) *ᵥ
      stringColOf (ω.ω [] [Z₀] (WL [Z₀] e * U₀)) := by
  have hp := chartDomainProj_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e i j
  have hu : WL [Z₀] e * U₀ ∈ (Kc e).maps [] [Z₀] := by
    have h := chart_regular_unit_col_mem M xfer roots conj keep positive d lxfer hpc hper R
      (chartUnitLift_exists M xfer roots conj keep positive d hpc).choose_spec e
    rw [chart_regular_unit_col_eq] at h
    exact h
  have hm := chart_close_point_coeff_cut M xfer roots conj keep positive d lxfer hpc hper R O hc hC i j
  refine ⟨chart_close_point_mem M xfer roots conj keep positive d lxfer hpc R e i j, ?_, ?_, ?_⟩
  · unfold IsCalcPoint
    rw [hm]
    exact cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hu hp
  · change stringColOf (ω.ω [] [Z₀] (Cc (Pt e i j))) = _
    rw [chart_close_point_coeff M xfer roots conj keep positive d lxfer hpc R O hc hC i j]
  · change stringColOf (ω.ω [] [Z₀] (Cc (Pt e i j))) = _
    rw [hm, ω.comp _ _ hu hp, chart_close_point_col_mul]

end SymPlGH.Paper.Section15Steps
