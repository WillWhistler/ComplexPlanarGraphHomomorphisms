module

public import SymPlGH.Paper.Section15PiecesChartWordMulSeed
public import SymPlGH.Paper.Section15PiecesChartDaggerSpecial
public import SymPlGH.Paper.Section15BundlesJointFamily
public import SymPlGH.Evaluation.Odd.Record.PassCupAdjoint

/-!
# Adjoint coefficients compatible with the doubled-wire passage

The lifted Frobenius code supplies the same cup for adjoints of chart slices
and for adjoints of the blocks of the passage.
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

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
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc
local notation "B₀" => chartSlices M xfer roots conj keep positive d hpc

local notation "ZUnit" => unitBundle M xfer roots conj keep positive d hpc

local notation "P₀" => bundlePassB M xfer roots conj keep positive d (Z₀) [false, true]

open SymPlGH.Evaluation.Odd.Codes (FrobCode FrobPassLaws)

private theorem chartWord_star_of_code (K : FrobCode) {Y : Type} [Fintype Y] [DecidableEq Y]
    (P : Matrix (Y × K.H) (K.H × Y) ℂ) (B : K.H → Matrix Y Y ℂ)
    (μ : Matrix K.H (K.H × K.H) ℂ) (s : ℂ) (hs : s ≠ 0) (hreal : star s = s)
    (hp : FrobPassLaws K P) (hm : K.m = s⁻¹ • μ)
    (hb : ∀ h l, B h * B l = ∑ j, μ j (h,l) • B j)
    (hg : ∑ h, B h * (B h)ᴴ = s^2 • (1 : Matrix Y Y ℂ)) :
    ∃ A : Matrix K.H K.H ℂ, (∀ h, (B h)ᴴ = ∑ j, A j h • B j) ∧
      ∀ y k, ∑ j, A j k • passageBlock P y j = ∑ x, A y x • (passageBlock P x k)ᴴ :=
  ⟨Matrix.of fun j h => K.cup h j, chart_dagger_of_scaled_code K B μ s hs hreal hm hb hg,
    fun y k => (hp.cup_adj_blocks k y).symm⟩

set_option maxHeartbeats 640000 in
include lxfer in
/-- The passage through a doubled wire respects the lifted chart code. -/
theorem chartWord_frob_pass
    {U : Matrix ((Z₀).L × (Z₀).L) ((Z₀).juxt (Z₀)).L ℂ}
    {ml : Matrix (Z₀).L ((Z₀).juxt (Z₀)).L ℂ}
    {fl : Matrix (Z₀).L (ZUnit).L ℂ}
    (hU : IsProductLift (Z₀).base (Z₀).base ((Z₀).juxt (Z₀)).base
      (1 : Matrix ((Z₀).X.Xo × (Z₀).X.Xo) ((Z₀).X.Xo × (Z₀).X.Xo) ℂ) U)
    (hml : IsLiftOf ((Z₀).juxt (Z₀)).base (Z₀).base (pairsMul₀ d true (Z₀).X.incl) ml)
    (hfl : IsLiftOf (ZUnit).base (Z₀).base (pairsUnit₀ d true (Z₀).X.incl) fl)
    (s : ℂ)
    (hlaws : SpecialDaggerFrobeniusMatrix (s⁻¹ • pairsMul₀ d true (Z₀).X.incl)
      (s • pairsUnit₀ d true (Z₀).X.incl) 1) :
    FrobPassLaws (chartLiftCode M xfer roots conj keep positive d hpc hU hml hfl s hlaws) P₀ := by
  have hp := bundlePassB_unitary M xfer roots conj keep positive d (Z₀) [false, true]
  refine ⟨hp.1, hp.2, one_kron_one_comm P₀, ?_, ?_⟩
  · have h := chartWord_mul_pass M xfer roots conj keep positive d lxfer hpc hU hml
    rw [successivePass_eq_cable] at h
    exact MatrixPassNatural.smul s⁻¹ h
  · have h : MatrixPassNatural unitCarrierPassage P₀ (bundleUnitVec M xfer roots conj keep positive d hpc (Z₀) fl) :=
      unitNatural_of_vec ((bundleUnit_passes M xfer roots conj keep positive d hpc lxfer (Z₀) (Z₀)
        (chartUnit_F0 M xfer roots conj keep positive d hpc) fl hfl).2.1 [false, true])
    exact MatrixPassNatural.smul s h

set_option maxHeartbeats 1200000 in
include lxfer in
/-- The cup, with its input index first, gives both the adjoint law of the
chart slices and the corresponding identity for the passage blocks. -/
theorem chartWord_star_seed :
    ∃ A : Matrix (Z₀).L (Z₀).L ℂ, (∀ h, (B₀ h)ᴴ = ∑ j, A j h • B₀ j) ∧
      ∀ y k, ∑ j, A j k • passageBlock P₀ y j = ∑ x, A y x • (passageBlock P₀ x k)ᴴ := by
  obtain ⟨U, ml, hU, hml⟩ := chartProductLift_exists M xfer roots conj keep positive d hpc
  obtain ⟨fl, hfl⟩ := chartUnitLift_exists M xfer roots conj keep positive d hpc
  have hs : (loopScale d true : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (loopProj_spec d true).1.ne'
  have hreal : star (loopScale d true : ℂ) = (loopScale d true : ℂ) := Complex.conj_ofReal _
  have hlaws := chart_pairs_laws d (Z₀).X.iso (chartInclusion_range M xfer roots conj keep positive d hpc)
  exact chartWord_star_of_code
    (chartLiftCode M xfer roots conj keep positive d hpc hU hml hfl (loopScale d true : ℂ) hlaws)
    (Y := strType q [false, true]) P₀ B₀ (ml * Uᴴ) (loopScale d true : ℂ) hs hreal
    (chartWord_frob_pass M xfer roots conj keep positive d lxfer hpc hU hml hfl (loopScale d true : ℂ) hlaws)
    rfl (chartSlices_mul M xfer roots conj keep positive d lxfer hpc hU hml)
    (chartSlices_gram M xfer roots conj keep positive d hpc)

end SymPlGH.Paper.Section15Steps
