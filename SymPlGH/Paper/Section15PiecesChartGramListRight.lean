module

public import SymPlGH.Paper.Section15PiecesChartGramClose
public import SymPlGH.Paper.Section15PiecesChartActHom

/-!
# The closed Gram commutes with the right action on the list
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

private theorem chart_carrier_hom_comp {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ}
    {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    {V : F.Carrier X} {W : F.Carrier Y} {T : F.Carrier Z}
    {A : Matrix Y X ℂ} {B : Matrix Z Y ℂ}
    (hA : V.Hom W A) (hB : W.Hom T B) : V.Hom T (B * A) := by
  intro s a b
  rw [← Matrix.mul_assoc, hB s a b, Matrix.mul_assoc, hA s a b, Matrix.mul_assoc]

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

/-- The doubled cup beside any carrier is a map of carriers. -/
theorem chart_doubledCup_hom {X : Type} [Fintype X] [DecidableEq X] (U : (Fp).Carrier X) :
    U.Hom ((U.tensor V₀).tensor V₀) (chartBesideCup X (cupDW (q := q))) := by
  refine chartBesideCup_hom U V₀ (jointLegCarrier lxfer Wc [])
    (jointLeg_nil_block M xfer roots conj keep positive d lxfer hpc Wc) _ ?_
  rw [← legsSplit_doubledCup]
  exact chart_carrier_hom_comp (doubledCup_hom M xfer roots conj keep positive d lxfer hpc Wc)
    (legsSplit_hom M xfer roots conj keep positive d lxfer hpc)

/-- Full-list commutation of the chart Gram with the right action
through the bundle, before restriction to any summand. -/
theorem chartGram_list_right (F : Matrix (Cs.frameCode.H × DW) (Cs.frameCode.H × DW) ℂ)
    (hF : ∀ z, frameRight Cs V₀ z * F = F * frameRight Cs V₀ z) (z : Cs.frameCode.H → ℂ) :
    frameRight Cs U₀ z * chartClosedGram B₀ F = chartClosedGram B₀ F * frameRight Cs U₀ z := by
  exact chart_frameRight_ptr Cs U₀ V₀ (chart_doubledCup_hom M xfer roots conj keep positive d lxfer hpc U₀)
    ((chartActBeside Cs.frameCode.H B₀)ᴴ * F * chartActBeside Cs.frameCode.H B₀)
    (chart_frameRight_before_trace Cs U₀ V₀ B₀ (chartAction_isHom M xfer roots conj keep positive d lxfer hpc)
      F hF) z
end SymPlGH.Paper.Section15Steps

