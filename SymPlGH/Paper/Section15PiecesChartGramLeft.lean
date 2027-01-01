module

public import SymPlGH.Paper.Section15PiecesChartGramLeftCore
public import SymPlGH.Paper.Section15PiecesChartStepCentral
public import SymPlGH.Paper.Section15PiecesChartRegularNatural
public import SymPlGH.Paper.Section15PiecesChartRegularMulSeed
public import SymPlGH.Paper.Section15PiecesChartRegularUnit
public import SymPlGH.Paper.Section15PiecesChartDagger

/-!
# Commutation of the whole piece Gram with a Hermitian left multiplication

The physical chart and the regular action on the single lifted bundle use
the same product and the same adjoint coefficients from its Frobenius cup.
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

private theorem chart_gram_joint_star (K : FrobCode) {Y : Type} [Fintype Y] [DecidableEq Y]
    (B : K.H → Matrix Y Y ℂ) (μ : Matrix K.H (K.H × K.H) ℂ)
    (s : ℂ) (hs : s ≠ 0) (hreal : star s = s) (hm : K.m = s⁻¹ • μ)
    (hb : ∀ h l, B h * B l = ∑ j, μ j (h,l) • B j)
    (hg : ∑ h, B h * (B h)ᴴ = s^2 • (1 : Matrix Y Y ℂ)) :
    ∃ S : Matrix K.H K.H ℂ, (∀ h, (B h)ᴴ = ∑ j, S j h • B j) ∧
      (∀ h, (placeSlice μ h)ᴴ = ∑ j, S j h • placeSlice μ j) := by
  refine ⟨Matrix.of fun j h => K.cup h j, chart_dagger_of_scaled_code K B μ s hs hreal hm hb hg, ?_⟩
  intro h
  ext i j
  have he := K.star_m_eq_sum_cup j h i
  simp only [hm, Matrix.smul_apply, smul_eq_mul, star_mul', star_inv₀, hreal, mul_assoc,
    ← Finset.mul_sum] at he
  rw [Matrix.conjTranspose_apply, Matrix.sum_apply]
  change star (μ j (h, i)) = _
  rw [mul_left_cancel₀ (inv_ne_zero hs) he]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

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
local notation "U₀" => bundleJointCarrier lxfer Wc Z₀
set_option quotPrecheck false in
set_option hygiene false in
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc
local notation "Q₀" => frobRefPass R U₀
local notation "Vp" => doubledPass M xfer roots conj keep positive d lxfer hpc R
local notation "Mp" => liftChartProduct (frobRegAlg R) Q₀

variable {U : Matrix ((Z₀).L × (Z₀).L) ((Z₀).juxt (Z₀)).L ℂ}
    {ml : Matrix (Z₀).L ((Z₀).juxt (Z₀)).L ℂ}
    (hU : IsProductLift (Z₀).base (Z₀).base ((Z₀).juxt (Z₀)).base
        (1 : Matrix ((Z₀).X.Xo × (Z₀).X.Xo) ((Z₀).X.Xo × (Z₀).X.Xo) ℂ) U)
    (hml : IsLiftOf ((Z₀).juxt (Z₀)).base (Z₀).base (pairsMul₀ d true (Z₀).X.incl) ml)

local notation "μ₀" => (ml * Uᴴ)
local notation "Act" => liftChart (frobRegAlg R) Q₀ (placeSlice μ₀)
local notation "Op" => Mp μ₀

include hU hml in
set_option maxHeartbeats 1000000 in
/-- The whole chart and the single-letter regular action represent the same algebra
with adjoint. The regular action recovers the coefficients on its unit vector. -/
theorem chart_piece_regular_laws :
    ∃ (u : Fin k × (Z₀).L → ℂ) (s : (Fin k × (Z₀).L → ℂ) → Fin k × (Z₀).L → ℂ),
      (∀ a b, Ch a * Ch b = Ch (Op a b)) ∧ (∀ a, (Ch a)ᴴ = Ch (s a)) ∧
      (∀ a b, Act a * Act b = Act (Op a b)) ∧ (∀ a, (Act a)ᴴ = Act (s a)) ∧
      (∀ a, Act a *ᵥ u = a) := by
  obtain ⟨fl, hfl⟩ := chartUnitLift_exists M xfer roots conj keep positive d hpc
  have hs : (loopScale d true : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (loopProj_spec d true).1.ne'
  have hlaws := chart_pairs_laws d (Z₀).X.iso (chartInclusion_range M xfer roots conj keep positive d hpc)
  have hm := chartSlices_mul M xfer roots conj keep positive d lxfer hpc hU hml
  obtain ⟨S₀, hB, hL⟩ := chart_gram_joint_star
    (chartLiftCode M xfer roots conj keep positive d hpc hU hml hfl (loopScale d true : ℂ) hlaws)
    (Y := DW) B₀ μ₀ (loopScale d true : ℂ) hs (Complex.conj_ofReal _) rfl hm
    (chartSlices_gram M xfer roots conj keep positive d hpc)
  have hn := chartSlices_carrierPass_natural M xfer roots conj keep positive d lxfer hpc R
    (chartSlices_natural M xfer roots conj keep positive d lxfer hpc)
  have hnL := carrierPass_chart_natural R U₀ U₀ (placeSlice μ₀)
    (passReaderNatural_of_tensorHom (chart_regular_mul_hom M xfer roots conj keep positive d lxfer hpc hU hml))
  have hu := chart_regular_letter_unit M xfer roots conj keep positive d hpc hU hml hfl
  let v := fun y => bundleUnitVec M xfer roots conj keep positive d hpc Z₀ fl y ()
  refine ⟨chartPure (frobRegAlg R).unit v, liftChartStar (frobRegAlg R) Q₀ S₀,
    chart_step_whole_mul M xfer roots conj keep positive d lxfer hpc R x μ₀ hm, ?_, ?_, ?_,
    chart_regular_lift_apply (frobRegAlg R) (frobRegAlg_mul_unit R) Q₀ (frobRefPass_unit R U₀)
      (placeSlice μ₀) v hu⟩
  · exact balancedChart_star (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) Vp
      (passLeft_of_passMul _ _ (frobRefPass_productLaw R V₀)) (frobRefPass_unit R V₀)
      Q₀ B₀ hn rfl S₀ hB (fun _ => frobRegAlg_leftMulR_adj R _) G₀
      (pieceProj_herm M xfer roots conj keep positive d lxfer hpc R x)
  · exact liftChart_mul (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) Q₀
      (passLeft_of_passMul _ _ (frobRefPass_productLaw R U₀)) (frobRefPass_unit R U₀)
      Q₀ (placeSlice μ₀) hnL μ₀ (chart_regular_mul_seed M xfer roots conj keep positive d hpc hU hml)
  · exact liftChart_star (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) Q₀
      (passLeft_of_passMul _ _ (frobRefPass_productLaw R U₀)) (frobRefPass_unit R U₀) rfl
      Q₀ (placeSlice μ₀) hnL S₀ hL (fun _ => frobRegAlg_leftMulR_adj R _)

variable (T : Matrix (Fin k × (Z₀).L) (Fin k × (Z₀).L) ℂ) (ha : Tᴴ = T)

include hU hml ha in
/-- A Hermitian element of the left regular image commutes with the whole piece Gram. -/
theorem chart_piece_gram_comm_of_multiplier (ht : ∃ z, T = Act z) : Gr * T = T * Gr := by
  obtain ⟨u, s, hm, hs, hL, hS, hu⟩ :=
    chart_piece_regular_laws M xfer roots conj keep positive d lxfer hpc R x hU hml
  rw [← pieceChartWhole_gram]
  exact chart_gram_comm_of_multiplier Ch Act u Op s hm hs hL hS hu T ha ht

include hU hml ha in
/-- The one-sided product relation suffices to commute with the whole piece Gram. -/
theorem chart_piece_gram_comm_of_left (ht : ∀ a b, T *ᵥ Op a b = Op (T *ᵥ a) b) :
    Gr * T = T * Gr := by
  obtain ⟨u, s, hm, hs, hL, hS, hu⟩ :=
    chart_piece_regular_laws M xfer roots conj keep positive d lxfer hpc R x hU hml
  rw [← pieceChartWhole_gram]
  exact chart_gram_comm_of_left Ch Act u Op s hm hs hL hS hu T ha ht

include hU hml ha in
/-- Operator form of the same one-sided condition. -/
theorem chart_piece_gram_comm_of_left_op (ht : ∀ a, T * Act a = Act (T *ᵥ a)) :
    Gr * T = T * Gr := by
  obtain ⟨u, s, _, _, hL, _, hu⟩ :=
    chart_piece_regular_laws M xfer roots conj keep positive d lxfer hpc R x hU hml
  refine chart_piece_gram_comm_of_left M xfer roots conj keep positive d lxfer hpc R x hU hml T ha
    fun a b => ?_
  have hm := chart_left_regular_apply Act u Op hL hu
  rw [← hm, Matrix.mulVec_mulVec, ht, hm]

end SymPlGH.Paper.Section15Steps
