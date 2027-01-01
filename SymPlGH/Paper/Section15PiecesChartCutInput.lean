module

public import SymPlGH.Paper.Section15PiecesChartGramIsLift

/-!
# End cuts as projections of chart inputs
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

/-- The left numbering action goes through the whole chart. -/
theorem pieceChartWhole_left (z : Fin k → ℂ) (a : Fin k × (Z₀).L → ℂ) :
    Ch (L₀ z *ᵥ a) = numLeft M xfer roots conj keep positive d lxfer hpc R z * Ch a := by
  have h : A₀ (L₀ z *ᵥ a) = numLeft M xfer roots conj keep positive d lxfer hpc R z * A₀ a :=
    liftChart_left (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) P₀
      (passLeft_of_passMul _ _ (frobRefPass_productLaw R V₀)) (frobRefPass_unit R V₀) _ z a
  change G₀ * A₀ (L₀ z *ᵥ a) * G₀ = _ * (G₀ * A₀ a * G₀)
  rw [h, ← Matrix.mul_assoc, ← numLeft_pieceProj_comm M xfer roots conj keep positive d lxfer hpc R x z]
  simp only [Matrix.mul_assoc]

variable {e : Fin k → ℂ} (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
  (he : L₀ e = liftRight M xfer roots conj keep positive d lxfer hpc R Z₀ e)

include hc he in
/-- On every input, cutting the output is the same as projecting the input of the whole chart. -/
theorem pieceChartN_eq_whole_left (a : Fin k × (Z₀).L → ℂ) :
    Chₑ e G₀ a = Ch (L₀ e *ᵥ a) := by
  let E := leftCut M xfer roots conj keep positive d lxfer hpc R e G₀
  have hee : E * E = E := leftCut_pieceProj_idem M xfer roots conj keep positive d lxfer hpc R hc x
  have hce : E * A₀ a = A₀ a * E :=
    leftCut_comm_liftChart_printed M xfer roots conj keep positive d lxfer hpc R he x a
  have hg : G₀ * A₀ a = A₀ a * G₀ :=
    pieceProj_comm_liftChart_printed M xfer roots conj keep positive d lxfer hpc R x a
  rw [pieceChartWhole_left]
  change E * A₀ a * E = _ * (G₀ * A₀ a * G₀)
  rw [Matrix.mul_assoc E, ← hce, ← Matrix.mul_assoc, hee, Matrix.mul_assoc G₀,
    ← hg, ← Matrix.mul_assoc G₀, pieceProj_idem, ← Matrix.mul_assoc]
  rfl
end SymPlGH.Paper.Section15Steps

