module

public import SymPlGH.Paper.Section15PiecesChartStringNatural
public import SymPlGH.Paper.Section15PiecesChartStringCentral
public import SymPlGH.Paper.Section15PiecesChartLaws

/-!
# Algebra laws on the uncut string chart

Naturality for the numbering transports the product and adjoint of the
word slices to the balanced action. Agreement of the two actions on the
word lets a central cut commute with that action.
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
open scoped Matrix Kronecker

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wd" => fun n => wordL M xfer roots conj keep positive d hpc (zeroWord M xfer roots conj keep positive d hpc n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "U₀" => bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) Z₀

set_option quotPrecheck false in
set_option hygiene false in
local notation "ZW" => zeroWord M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Sc" => stringCarrier M xfer roots conj keep positive d lxfer hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "Sl" => stringSlices M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "Cu" => stringChartU M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "SP" => stringNumPass M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "WP" => wordNumPass M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc k
set_option quotPrecheck false in
set_option hygiene false in
local notation "Sm" => stringMul M xfer roots conj keep positive d hpc

/-- The uncut chart transports the multiplication of the slices. -/
theorem chart_uncut_mul_of (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ)
    (hμ : ∀ n a b, Sl n a * Sl n b = ∑ j, Sm μ n j (a, b) • Sl n j)
    (n : ℕ) (a b : LL (ZW n) → ℂ) :
    Cu n a * Cu n b = Cu n (liftChartProduct (frobRegAlg R) (WP n) (Sm μ n) a b) :=
  liftChart_mul (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) (SP n)
    (passLeft_of_passMul _ _ (frobRefPass_productLaw R (Sc n))) (frobRefPass_unit R (Sc n))
    (WP n) (Sl n) (chart_string_natural M xfer roots conj keep positive d lxfer hpc R n)
    (Sm μ n) (hμ n) a b

/-- The uncut chart transports the adjoint of the slices. -/
theorem chart_uncut_star_of (Sw : (n : ℕ) → Matrix ((Wd) n) ((Wd) n) ℂ)
    (hs : ∀ n w, (Sl n w)ᴴ = ∑ j, Sw n j w • Sl n j)
    (n : ℕ) (a : LL (ZW n) → ℂ) :
    (Cu n a)ᴴ = Cu n (liftChartStar (frobRegAlg R) (WP n) (Sw n) a) :=
  liftChart_star (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) (SP n)
    (passLeft_of_passMul _ _ (frobRefPass_productLaw R (Sc n))) (frobRefPass_unit R (Sc n)) rfl
    (WP n) (Sl n) (chart_string_natural M xfer roots conj keep positive d lxfer hpc R n)
    (Sw n) (hs n) (fun _ => frobRegAlg_leftMulR_adj R _) a

/-- A central cut acting equally at the two ends of one bundle commutes
with the uncut action of the whole word. -/
theorem chart_uncut_comm_e {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (he : leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (Z₀).L (Z₀).L ℂ) =
      SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R (U₀)) e)
    (n : ℕ) (a : LL (ZW n) → ℂ) :
    (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (strType q (doubledWord n)) (strType q (doubledWord n)) ℂ)) *
      Cu n a = Cu n a *
      (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (strType q (doubledWord n)) (strType q (doubledWord n)) ℂ)) := by
  have hL := passLeft_of_passMul (frobRegAlg R) _ (frobRefPass_productLaw R (Sc n))
  have hU := frobRefPass_unit R (Sc n)
  unfold stringChartU
  rw [← liftChart_left _ (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) (SP n) hL hU (Sl n) e a,
    chart_string_he M xfer roots conj keep positive d lxfer hpc R hc he n]
  exact liftChart_right _ (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) (SP n) hL hU
    (WP n) (Sl n) (chart_string_natural M xfer roots conj keep positive d lxfer hpc R n) e a

end SymPlGH.Paper.Section15Steps
