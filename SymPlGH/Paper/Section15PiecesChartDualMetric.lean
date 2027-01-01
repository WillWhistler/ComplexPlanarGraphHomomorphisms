module

public import SymPlGH.Paper.Section15PiecesChartCloseExact
public import SymPlGH.Paper.Section15PiecesChartStringUnitCol
public import SymPlGH.Paper.Section15PiecesChartStringDomainMem

/-!
# The trace form with a scaled signed unit

The physical trace and the signed norm of the unscaled projected unit
differ by the trace of the cut and a scalar. The same factors relate the
physical trace pairing and signed dot product on all supported columns.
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


private theorem chart_dual_metric_cancel {u a b t s c d v r δ : ℂ}
    (hu : u ≠ 0) (h : u * a = b * t) (htr : b = s * r)
    (hone : u = c * d) (ht : t = c * v) (hnorm : δ * d = r) :
    a = s * δ * v := by
  apply mul_left_cancel₀ hu
  rw [h, htr, ← hnorm, hone, ht]
  ring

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
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LP" => liftWordProd M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "DP" => stringDomainProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "PA" => Cs.X centreSortJ × Cs.X centreSortJ

set_option quotPrecheck false in
set_option hygiene false in
local notation "Cp" => IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "NC" => InNumberedC M xfer roots conj keep positive d lxfer Wc R

open SymPlGH.Evaluation.Odd.Codes

set_option quotPrecheck false in
set_option hygiene false in
local notation "VC" => vecCol M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Su" => stringUnitVec M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "UN" => (frobRegAlg R).unit

set_option quotPrecheck false in
set_option hygiene false in
local notation "UnitCol" => fun (u : (Z₀).L → ℂ) (e : Fin k → ℂ) (n : ℕ) (p : Fin n → PA) =>
  VC (zw n) (DP e n p *ᵥ chartPure UN (Su u n))

set_option quotPrecheck false in
set_option hygiene false in
local notation "ZUnit" => unitBundle M xfer roots conj keep positive d hpc

variable {fl : Matrix (Z₀).L (ZUnit).L ℂ}
    (hfl : IsLiftOf (ZUnit).base (Z₀).base (pairsUnit₀ d true (Z₀).X.incl) fl)

set_option quotPrecheck false in
set_option hygiene false in
local notation "uF" => fun y => bundleUnitVec M xfer roots conj keep positive d hpc Z₀ fl y ()

local notation "Kc" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R
local notation "DWn" => fun n => strType q (doubledWord n)
local notation "LA" => leftMulR (frobRegAlg R)
local notation "PS" => pieceString M xfer roots conj keep positive d lxfer hpc R
local notation "Wd" => wordL M xfer roots conj keep positive d hpc

variable (O : OuterOpening (shoreFamily M)) {e : Fin k → ℂ}
    (hc : Cp e) (hC : NC O e)

local notation "LL" => liftL M xfer roots conj keep positive d hpc
local notation "Uv" => mapUnitVec M xfer roots conj keep positive d lxfer hpc R
local notation "Ch" => pieceStringChart M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "V₁" => zw ys.length

/-- The trace pairing on supported columns with the weight of the signed unit. -/
def ChartDualMetric (e : Fin k → ℂ) (ω : CutSignedCoords (Kc e)) (ys : List (Cs.X pieceSort))
    (p : Fin ys.length → PA) (δ : ℂ) : Prop :=
  ∀ {z w : Matrix (LL k V₁) (LL k []) ℂ}, z ∈ (Kc e).maps [] V₁ → w ∈ (Kc e).maps [] V₁ →
    DP e ys.length p * z = z → DP e ys.length p * w = w →
      ((Ch e ys (Uv z))ᴴ * Ch e ys (Uv w)).trace =
        (LA e).trace * δ * (star (stringColOf (ω.ω [] V₁ z)) ⬝ᵥ stringColOf (ω.ω [] V₁ w))

include hc in
/-- Cancellation uses the nonzero physical norm, without dividing by any signed coefficient. -/
theorem chart_dual_metric_of_col (ω : CutSignedCoords (Kc e)) (ys : List (Cs.X pieceSort))
    (p : Fin ys.length → PA)
    {μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ}
    {Sw : Matrix (Wd V₁) (Wd V₁) ℂ} {one : LL k V₁ → ℂ} {δ r : ℂ}
    (hphys : ReadingLawsPhys M xfer roots conj keep positive d lxfer hpc R e ys p μ Sw one)
    (hone : VC V₁ one ∈ (Kc e).maps [] V₁)
    (htrace : ((LA e ⊗ₖ (1 : Matrix ((DWn) ys.length) ((DWn) ys.length) ℂ)) * PS ys).trace =
      (LA e).trace * r)
    (hnorm : δ * (star (stringColOf (ω.ω [] V₁ (VC V₁ one))) ⬝ᵥ
      stringColOf (ω.ω [] V₁ (VC V₁ one))) = r) :
    ChartDualMetric M xfer roots conj keep positive d lxfer hpc hper R e ω ys p δ := by
  intro z w hz hw hfz hfw
  have hzw := chart_mapUnitVec_form M xfer roots conj keep positive d lxfer hpc hper R hc ω hz hw
  have hunit := chart_mapUnitVec_form M xfer roots conj keep positive d lxfer hpc hper R hc ω hone hone
  have hu : Uv (VC V₁ one) = one :=
    vecCol_mulVec_unitVecNil M xfer roots conj keep positive d lxfer hpc R V₁ one
  rw [hu] at hunit
  obtain ⟨hne, hip⟩ := hphys.2.2.2.2.1
  have hp := hip _ (chart_close_mapUnit_mem M xfer roots conj keep positive d lxfer hpc R hfz)
    _ (chart_close_mapUnit_mem M xfer roots conj keep positive d lxfer hpc R hfw)
  exact chart_dual_metric_cancel hne hp htrace hunit hzw hnorm

include hfl hc hC in
/-- The projected unit of a word gives the weighted physical metric. -/
theorem chart_dual_metric (ω : CutSignedCoords (Kc e)) (ys : List (Cs.X pieceSort))
    (p : Fin ys.length → PA)
    {μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ}
    {Sw : Matrix (Wd V₁) (Wd V₁) ℂ} {δ r : ℂ}
    (hphys : ReadingLawsPhys M xfer roots conj keep positive d lxfer hpc R e ys p μ Sw
      (DP e ys.length p *ᵥ chartPure UN (Su (uF) ys.length)))
    (htrace : ((LA e ⊗ₖ (1 : Matrix ((DWn) ys.length) ((DWn) ys.length) ℂ)) * PS ys).trace =
      (LA e).trace * r)
    (hnorm : δ * (star (stringColOf (ω.ω [] V₁ ((UnitCol) (uF) e ys.length p))) ⬝ᵥ
      stringColOf (ω.ω [] V₁ ((UnitCol) (uF) e ys.length p))) = r) :
    ChartDualMetric M xfer roots conj keep positive d lxfer hpc hper R e ω ys p δ :=
  chart_dual_metric_of_col M xfer roots conj keep positive d lxfer hpc hper R hc ω ys p hphys
    (chart_string_unit_col_mem M xfer roots conj keep positive d lxfer hpc hper R hfl hc.1 ys.length p
      (stringDomainProj_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R O hc hC ys.length p))
    htrace hnorm

end SymPlGH.Paper.Section15Steps
