module

public import SymPlGH.Paper.Section15PiecesChartColumnForm
public import SymPlGH.Paper.Section15PiecesChartCloseCounts
public import SymPlGH.Paper.Section15Lemma1575T2eCoordsPhys
public import SymPlGH.Paper.Section15Lemma1575StringProductMap

/-!
# The trace form of the chart on columns at a cut

The physical and signed forms are both normalized by the squared norm of
the unit. Its signed norm is the same factor that occurs in the trace of
the string projection, leaving just the trace of the cut.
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


private theorem chart_close_cancel {u a b t s c d v : ℂ}
    (hu : u ≠ 0) (h : u * a = b * t) (htr : b = d * s) (hone : u = c * d) (ht : t = c * v) :
    a = s * v := by
  apply mul_left_cancel₀ hu
  rw [h, htr, hone, ht]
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
local notation "LL" => liftL M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

local notation "zw" => zeroWord M xfer roots conj keep positive d hpc
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc
local notation "WL" => wordL M xfer roots conj keep positive d hpc
local notation "Ke" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R
local notation "UV" => mapUnitVec M xfer roots conj keep positive d lxfer hpc R
local notation "VC" => vecCol M xfer roots conj keep positive d lxfer hpc R
local notation "Ch" => pieceStringChart M xfer roots conj keep positive d lxfer hpc R
local notation "DP" => stringDomainProj M xfer roots conj keep positive d lxfer hpc R
local notation "PS" => pieceString M xfer roots conj keep positive d lxfer hpc R
local notation "LA" => leftMulR (frobRegAlg R)
local notation "DWn" => fun n => strType q (doubledWord n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "W" => zw ys.length

/-- A column fixed by the domain projection takes the physical unit to the domain. -/
theorem chart_close_mapUnit_mem {e : Fin k → ℂ} {n : ℕ}
    {pairs : Fin n → Cs.X centreSortJ × Cs.X centreSortJ}
    {z : Matrix (LL k (zw n)) (LL k []) ℂ} (hf : DP e n pairs * z = z) :
    UV z ∈ stringDomain M xfer roots conj keep positive d lxfer hpc R e n pairs := by
  refine ⟨UV z, ?_⟩
  change DP e n pairs *ᵥ UV z = UV z
  rw [mapUnitVec, Matrix.mulVec_mulVec, hf]

/-- The trace of the physical pairing is the signed column pairing times the trace of the cut.
The scalar in the trace hypothesis is supplied by the right closure of the string. -/
theorem chart_close_isometry {e : Fin k → ℂ}
    (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (ω : CutSignedCoords (Ke e)) (ys : List (Cs.X pieceSort))
    {pairs : Fin ys.length → Cs.X centreSortJ × Cs.X centreSortJ}
    {μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ}
    {Sw : Matrix (WL W) (WL W) ℂ} {one : LL k W → ℂ} {dd : ℂ}
    (hphys : ReadingLawsPhys M xfer roots conj keep positive d lxfer hpc R e ys pairs μ Sw one)
    (hone : VC W one ∈ (Ke e).maps [] W)
    (htrace : ((LA e ⊗ₖ (1 : Matrix ((DWn) ys.length) ((DWn) ys.length) ℂ)) * PS ys).trace =
      dd * (LA e).trace)
    (hnorm : star (stringColOf (ω.ω [] W (VC W one))) ⬝ᵥ stringColOf (ω.ω [] W (VC W one)) = dd)
    {z w : Matrix (LL k W) (LL k []) ℂ} (hz : z ∈ (Ke e).maps [] W) (hw : w ∈ (Ke e).maps [] W)
    (hfz : DP e ys.length pairs * z = z) (hfw : DP e ys.length pairs * w = w) :
    ((Ch e ys (UV z))ᴴ * Ch e ys (UV w)).trace =
      (LA e).trace * (star (stringColOf (ω.ω [] W z)) ⬝ᵥ stringColOf (ω.ω [] W w)) := by
  have hzw := chart_mapUnitVec_form M xfer roots conj keep positive d lxfer hpc hper R he ω hz hw
  have hunit := chart_mapUnitVec_form M xfer roots conj keep positive d lxfer hpc hper R he ω hone hone
  have hu : UV (VC W one) = one :=
    vecCol_mulVec_unitVecNil M xfer roots conj keep positive d lxfer hpc R W one
  rw [hu, hnorm] at hunit
  obtain ⟨hne, hip⟩ := hphys.2.2.2.2.1
  have hp := hip _ (chart_close_mapUnit_mem M xfer roots conj keep positive d lxfer hpc R hfz)
    _ (chart_close_mapUnit_mem M xfer roots conj keep positive d lxfer hpc R hfw)
  exact chart_close_cancel hne hp htrace hunit hzw

end SymPlGH.Paper.Section15Steps
