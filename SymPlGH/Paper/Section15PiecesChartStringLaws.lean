module

public import SymPlGH.Paper.Section15PiecesChartCompressedLaws
public import SymPlGH.Paper.Section15PiecesChartUncutComm
public import SymPlGH.Paper.Section15PiecesChartStringSlicesMul
public import SymPlGH.Paper.Section15PiecesChartStringSlicesStar
public import SymPlGH.Paper.Section15PiecesChartStringHerm
public import SymPlGH.Paper.Section15PiecesChartUncutLaws

/-!
# Lemma 15.75 · Product and adjoint for the chart of a string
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
set_option quotPrecheck false in
set_option hygiene false in
local notation "U₀" => bundleJointCarrier lxfer Wc Z₀
set_option quotPrecheck false in
set_option hygiene false in
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc


set_option quotPrecheck false in
set_option hygiene false in
local notation "Wd" => fun n => wordL M xfer roots conj keep positive d hpc (zeroWord M xfer roots conj keep positive d hpc n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Su" =>  stringUnitVec M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lc" => letterChart M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Pr" => pieceProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Sc" => stringChartCore M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ps" => pieceString M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Uw" => unitVecW M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Pa" => passBlockDW M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ap" => afterPassDW M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Tn" => fun n => strType q (doubledWord n)


set_option quotPrecheck false in
set_option hygiene false in
local notation "SU" => stringChartU M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Qs" => wordNumPass M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Cw" => liftWordCarrier M xfer roots conj keep positive d lxfer hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Pd" => liftWordPassDW M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Cs₀" => stringCarrier M xfer roots conj keep positive d lxfer hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Sr" => stringSlices M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ss" => stringNumPass M xfer roots conj keep positive d lxfer hpc R
set_option maxHeartbeats 1200000 in
/-- **The chart of a string respects products** (Lemma 15.75 (T2e)): for the product `μ` of `𝖠₀` on the slices, the
chart of the product of two vectors of `𝖠₀^♮ ⊗_𝒩 ⋯ ⊗_𝒩 𝖠₀^♮`, formed with the passages of the factors through one
another, is the composite of their charts. -/
theorem pieceStringChart_mul_printed {e : Fin k → ℂ} (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (he : leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (Z₀).L (Z₀).L ℂ) =
      SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R (U₀)) e) :
    ∃ μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ, (∀ t l, B₀ t * B₀ l = ∑ j, μ j (t, l) • B₀ j) ∧
      ∀ (xs : List (Cs.X pieceSort))
        (v v' : liftL M xfer roots conj keep positive d hpc k (zeroWord M xfer roots conj keep positive d hpc xs.length) → ℂ),
        pieceStringChart M xfer roots conj keep positive d lxfer hpc R e xs v *
            pieceStringChart M xfer roots conj keep positive d lxfer hpc R e xs v' =
          pieceStringChart M xfer roots conj keep positive d lxfer hpc R e xs
            (liftChartProduct (frobRegAlg R) (wordNumPass M xfer roots conj keep positive d lxfer hpc R xs.length)
              (stringMul M xfer roots conj keep positive d hpc μ xs.length) v v') := by
  obtain ⟨μ,hB,hμ⟩ := chart_string_slices_mul M xfer roots conj keep positive d lxfer hpc
  refine ⟨μ,hB, fun xs v v' => ?_⟩
  rw [chart_string_eq_uncut, chart_string_eq_uncut, chart_string_eq_uncut]
  exact chart_comp_mul _ _ _ _ _
    (chart_string_cut_idem M xfer roots conj keep positive d lxfer hpc R hc xs)
    (chart_pieceString_idem M xfer roots conj keep positive d lxfer hpc R xs)
    (chart_pieceString_leftLinear M xfer roots conj keep positive d lxfer hpc R xs e)
    (chart_uncut_comm_e M xfer roots conj keep positive d lxfer hpc R hc he xs.length v)
    (chart_uncut_piece_comm M xfer roots conj keep positive d lxfer hpc R xs v')
    (chart_uncut_mul_of M xfer roots conj keep positive d lxfer hpc R μ hμ xs.length v v')

set_option maxHeartbeats 1200000 in
/-- **The chart of a string respects adjoints** (Lemma 15.75 (T2e)): the adjoint of the chart of a vector is the chart
of its adjoint vector, the coefficients conjugated, the factors taken to their adjoints and exchanged by the inverse
passages. -/
theorem pieceStringChart_star_printed {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (he : leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (Z₀).L (Z₀).L ℂ) =
      SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R (U₀)) e) :
    ∃ Sw : (n : ℕ) → Matrix ((Wd) n) ((Wd) n) ℂ, ∀ (xs : List (Cs.X pieceSort))
        (a : liftL M xfer roots conj keep positive d hpc k (zeroWord M xfer roots conj keep positive d hpc xs.length) → ℂ),
      (pieceStringChart M xfer roots conj keep positive d lxfer hpc R e xs a)ᴴ =
        pieceStringChart M xfer roots conj keep positive d lxfer hpc R e xs
          (liftChartStar (frobRegAlg R) (wordNumPass M xfer roots conj keep positive d lxfer hpc R xs.length)
            (Sw xs.length) a) := by
  obtain ⟨Sw, hs⟩ := chart_string_slices_star M xfer roots conj keep positive d lxfer hpc
  refine ⟨Sw, fun xs a => ?_⟩
  rw [chart_string_eq_uncut, chart_string_eq_uncut]
  exact chart_comp_star _ _ _ _
    (chart_string_cut_herm M xfer roots conj keep positive d lxfer hpc R hc xs)
    (chart_string_piece_herm M xfer roots conj keep positive d lxfer hpc R xs)
    (chart_pieceString_leftLinear M xfer roots conj keep positive d lxfer hpc R xs e)
    (chart_uncut_comm_e M xfer roots conj keep positive d lxfer hpc R hc he xs.length a)
    (chart_uncut_star_of M xfer roots conj keep positive d lxfer hpc R Sw hs xs.length a)

end SymPlGH.Paper.Section15Steps

