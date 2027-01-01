module

public import SymPlGH.Paper.Section15PiecesChartMulLiftStep
public import SymPlGH.Paper.Section15PiecesChartMulAppendPast
public import SymPlGH.Paper.Section15Lemma1575StringProductMap
public import SymPlGH.Paper.Section15PiecesChartSignedSummand
public import SymPlGH.Paper.Section15PiecesChartProductLift

/-!
# Multiplication of a string in the calculus of the lifts

Multiplication factors as the crossing of the middle two factors followed
by the two multiplications. Each letter contributes the same nonzero
factor of realisability. At any cut the scalar can be removed in the
linear span of the maps.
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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordL M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "WT" => wordTensor M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "WA" => wordAppend M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "Sh" => chartMulShuffle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)
variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)
local notation "IK" => (1 : Matrix (Fin k) (Fin k) ℂ)
local notation "IW" => IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc
local notation "PW" => prodWord M xfer roots conj keep positive d hpc (Z₀)
local notation "SM" => strProdMat M xfer roots conj keep positive d hpc
local notation "Mu" => stringMul M xfer roots conj keep positive d hpc
local notation "Kc" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R

/-- The empty word multiplies by the identity on its one coordinate. -/
theorem chart_strProdMat_zero (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ) :
    SM μ 0 = (1 : Matrix (WL []) (WL []) ℂ) := by
  ext ⟨⟩ ⟨⟩
  change (1 : ℂ) = (1 : Matrix (WL []) (WL []) ℂ) () ()
  rw [Matrix.one_apply_eq]

variable (U : Matrix ((Z₀).L × (Z₀).L) ((Z₀).juxt (Z₀)).L ℂ)
    (ml : Matrix (Z₀).L ((Z₀).juxt (Z₀)).L ℂ)

/-- On a nonempty word, interchange the middle factors and multiply each pair. -/
theorem chart_strProdMat_succ (n : ℕ) :
    SM (ml * Uᴴ) (n+1) = WT (PW U ml) (SM (ml * Uᴴ) n) * Sh Z₀ (zw n) := by
  ext ⟨j,v⟩ ⟨a,p⟩
  obtain ⟨⟨w,b,u⟩,rfl⟩ := (WA (zw n) ([Z₀] ++ zw n)).symm.surjective p
  rw [chart_mul_shuffle_entry M xfer roots conj keep positive d hpc Z₀ (zw n)
    (PW U ml) (SM (ml * Uᴴ) n) j a b v w u]
  let F := WA (zw n) ([Z₀] ++ zw n)
  change Mu (ml * Uᴴ) (n+1) (j,v)
    ((a,(F (F.symm (w,b,u))).1), (F (F.symm (w,b,u))).2) = _
  rw [Equiv.apply_symm_apply, stringMul]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun m _ => ?_
  rw [chart_past_single M xfer roots conj keep positive d hpc n m z w b,
    prodWord_apply M xfer roots conj keep positive d hpc Z₀ U ml j a m]
  unfold strProdMat
  rw [Equiv.apply_symm_apply]

/-- The factor on the single-letter multiplication raises to the length of the string. -/
theorem chart_strProdMat_lift_pow (b : ℂ) (hb : IW (IK ⊗ₖ (b • PW U ml))) (n : ℕ) :
    IW (IK ⊗ₖ ((b ^ n) • SM (ml * Uᴴ) n)) := by
  induction n with
  | zero =>
    rw [pow_zero, one_smul, chart_strProdMat_zero]
    exact chart_mul_lift_id M xfer roots conj keep positive d lxfer hpc hper R []
  | succ n ih =>
    have ht := isWordLiftMap_one_kron_wordTensor M xfer roots conj keep positive d lxfer hpc hper R hb ih
    have h := isWordLiftMap_one_kron_mul M xfer roots conj keep positive d lxfer hpc hper R
      (chart_mul_shuffle_lift M xfer roots conj keep positive d lxfer hpc hper R Z₀ (zw n)) ht
    have hs : WT (b • PW U ml) ((b ^ n) • SM (ml * Uᴴ) n) =
        (b ^ (n+1)) • WT (PW U ml) (SM (ml * Uᴴ) n) := by
      unfold wordTensor
      rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, pow_succ']
      rfl
    rw [hs, Matrix.smul_mul, ← chart_strProdMat_succ M xfer roots conj keep positive d hpc U ml n] at h
    exact h

variable {U ml}
    (hU : IsProductLift (Z₀).base (Z₀).base ((Z₀).juxt (Z₀)).base
      (1 : Matrix ((Z₀).X.Xo × (Z₀).X.Xo) ((Z₀).X.Xo × (Z₀).X.Xo) ℂ) U)
    (hml : IsLiftOf ((Z₀).juxt (Z₀)).base (Z₀).base (pairsMul₀ d true (Z₀).X.incl) ml)

include hU hml in
/-- The uncut product is a map of the lifts up to the same nonzero factor per letter. -/
theorem chart_strProdMat_lift :
    ∃ b : ℂ, b ≠ 0 ∧ ∀ n : ℕ, IW (IK ⊗ₖ ((b ^ n) • SM (ml * Uᴴ) n)) := by
  obtain ⟨b,hb,h⟩ := prodWord_isWordLiftMap M xfer roots conj keep positive d lxfer hpc hper hU (cm := 1)
    one_ne_zero (by rw [one_smul]; exact chartProduct_F0 M xfer roots conj keep positive d hpc) hml R
  exact ⟨b,hb,chart_strProdMat_lift_pow M xfer roots conj keep positive d lxfer hpc hper R U ml b h⟩

include hU hml in
/-- At any cut the product itself belongs to the calculus of the lifts. -/
theorem chart_strProdMap_mem (e : Fin k → ℂ) (n : ℕ) :
    strProdMap M xfer roots conj keep positive d lxfer hpc R e (ml * Uᴴ) n ∈
      (Kc e).maps (zw n ++ zw n) (zw n) := by
  obtain ⟨b,hb,h⟩ := chart_strProdMat_lift M xfer roots conj keep positive d lxfer hpc hper R hU hml
  have hm : wordLeft M xfer roots conj keep positive d lxfer hpc R (zw n) e *
      (IK ⊗ₖ ((b ^ n) • SM (ml * Uᴴ) n)) ∈ (Kc e).maps (zw n ++ zw n) (zw n) :=
    Submodule.subset_span ⟨_,h n,rfl⟩
  have hscaled := Submodule.smul_mem _ (b ^ n)⁻¹ hm
  rw [Matrix.kronecker_smul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ (pow_ne_zero n hb),
    one_smul] at hscaled
  exact hscaled

end SymPlGH.Paper.Section15Steps
