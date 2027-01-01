module

public import SymPlGH.Paper.Section15PiecesChartStringSlicesStar
public import SymPlGH.Paper.Section15PiecesChartRegularNatural
public import SymPlGH.Paper.Section15PiecesChartRegularHalfBraid

/-!
# Joint adjoint coefficients for the regular and physical actions of a word

The cup of the lifted code gives adjoint coefficients for both actions.
The same crossing of the remaining word through the first letter then
extends both adjoint identities to all lengths.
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
open SymPlGH.Evaluation.Odd.Codes (FrobCode FrobPassLaws placeSlice)
open SymPlGH.Even.Record (PassReaderNatural)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

private theorem chart_regular_scaled_cup (K : FrobCode) (μ : Matrix K.H (K.H × K.H) ℂ)
    (s : ℂ) (hs : s ≠ 0) (hreal : star s = s) (hm : K.m = s⁻¹ • μ) (h : K.H) :
    (placeSlice μ h)ᴴ = ∑ j, K.cup h j • placeSlice μ j := by
  ext i j
  have he := K.star_m_eq_sum_cup j h i
  simp only [hm, Matrix.smul_apply, smul_eq_mul, star_mul', star_inv₀, hreal, mul_assoc, ← Finset.mul_sum] at he
  rw [Matrix.conjTranspose_apply, Matrix.sum_apply]
  change star (μ j (h, i)) = _
  rw [mul_left_cancel₀ (inv_ne_zero hs) he]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

private theorem chart_joint_cup (K : FrobCode) {Y : Type} [Fintype Y] [DecidableEq Y]
    (P : Matrix (Y × K.H) (K.H × Y) ℂ) (X : Matrix (K.H × K.H) (K.H × K.H) ℂ)
    (B : K.H → Matrix Y Y ℂ) (μ : Matrix K.H (K.H × K.H) ℂ)
    (s : ℂ) (hs : s ≠ 0) (hreal : star s = s) (hm : K.m = s⁻¹ • μ)
    (hp : FrobPassLaws K P) (hx : FrobPassLaws K X)
    (hb : ∀ h l, B h * B l = ∑ j, μ j (h, l) • B j)
    (hg : ∑ h, B h * (B h)ᴴ = s ^ 2 • (1 : Matrix Y Y ℂ)) :
    ∃ A : Matrix K.H K.H ℂ, (∀ h, (B h)ᴴ = ∑ j, A j h • B j) ∧
      (∀ h, (placeSlice μ h)ᴴ = ∑ j, A j h • placeSlice μ j) ∧
      (∀ y k, ∑ j, A j k • passageBlock P y j = ∑ x, A y x • (passageBlock P x k)ᴴ) ∧
      (∀ y k, ∑ j, A j k • passageBlock X y j = ∑ x, A y x • (passageBlock X x k)ᴴ) :=
  ⟨Matrix.of fun j h => K.cup h j, chart_dagger_of_scaled_code K B μ s hs hreal hm hb hg,
    chart_regular_scaled_cup K μ s hs hreal hm, fun y k => (hp.cup_adj_blocks k y).symm,
    fun y k => (hx.cup_adj_blocks k y).symm⟩

private theorem chart_joint_reindex {W T V : Type} [Fintype W]
    (ρ : W → Matrix T T ℂ) (f : V → T) (S : Matrix W W ℂ)
    (h : ∀ w, (ρ w)ᴴ = ∑ j, S j w • ρ j) (w : W) :
    ((ρ w).submatrix f f)ᴴ = ∑ j, S j w • (ρ j).submatrix f f := by
  rw [Matrix.conjTranspose_submatrix, h]
  ext a b
  simp only [Matrix.sum_apply, Matrix.submatrix_apply, Matrix.smul_apply]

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
set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "Wd" => fun n => wordL M xfer roots conj keep positive d hpc (zw n)
local notation "DW" => strType q [false, true]
local notation "PP" => bundlePassB M xfer roots conj keep positive d Z₀ [false, true]
local notation "QQ" => liftWordPassDW M xfer roots conj keep positive d hpc
local notation "XX" => wordPastZero M xfer roots conj keep positive d hpc
local notation "B₀" => chartSlices M xfer roots conj keep positive d hpc
local notation "ρw" => stringSlices M xfer roots conj keep positive d hpc

local notation "ZUnit" => unitBundle M xfer roots conj keep positive d hpc
local notation "CC" => bundleCross M xfer roots conj keep positive d Z₀ Z₀
local notation "MW" => stringMul M xfer roots conj keep positive d hpc

include lxfer

set_option maxHeartbeats 800000 in
private theorem chart_joint_star_pass (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ)
    (A : Matrix (Z₀).L (Z₀).L ℂ)
    (hB : ∀ h, (B₀ h)ᴴ = ∑ j, A j h • B₀ j)
    (hL : ∀ h, (placeSlice μ h)ᴴ = ∑ j, A j h • placeSlice μ j)
    (hP : ∀ y k, ∑ j, A j k • passageBlock PP y j = ∑ x, A y x • (passageBlock PP x k)ᴴ)
    (hX : ∀ y k, ∑ j, A j k • passageBlock CC y j = ∑ x, A y x • (passageBlock CC x k)ᴴ)
    (hyb : ProbeHalfBraid CC CC CC)
    (hnat : ∀ n, PassReaderNatural (XX n) (XX n) (placeSlice μ))
    (n : ℕ) :
    ∃ S : Matrix ((Wd) n) ((Wd) n) ℂ, (∀ w, (ρw n w)ᴴ = ∑ j, S j w • ρw n j) ∧
      (∀ w, (placeSlice (MW μ n) w)ᴴ = ∑ j, S j w • placeSlice (MW μ n) j) ∧
      (∀ y k, ∑ j, S j k • passageBlock (QQ (zw n)) y j =
        ∑ x, S y x • (passageBlock (QQ (zw n)) x k)ᴴ) ∧
      (∀ y k, ∑ j, S j k • passageBlock (XX n) y j = ∑ x, S y x • (passageBlock (XX n) x k)ᴴ) := by
  induction n with
  | zero =>
    refine ⟨fun _ _ => 1, ?_, ?_, ?_, ?_⟩
    · intro w
      change (1 : Matrix Unit Unit ℂ)ᴴ = ∑ _ : Unit, (1 : ℂ) • (1 : Matrix Unit Unit ℂ)
      simp
    · rw [chart_regular_slice_zero]
      intro w
      change (1 : Matrix Unit Unit ℂ)ᴴ = ∑ _ : Unit, (1 : ℂ) • (1 : Matrix Unit Unit ℂ)
      simp
    · intro y k
      change (∑ _ : Unit, (1 : ℂ) • (1 : Matrix DW DW ℂ)) =
        ∑ _ : Unit, (1 : ℂ) • (1 : Matrix DW DW ℂ)ᴴ
      simp
    · intro y k
      change (∑ _ : Unit, (1 : ℂ) • (1 : Matrix (Z₀).L (Z₀).L ℂ)) =
        ∑ _ : Unit, (1 : ℂ) • (1 : Matrix (Z₀).L (Z₀).L ℂ)ᴴ
      simp
  | succ n ih =>
    obtain ⟨S, hρ, hreg, hQ, hW⟩ := ih
    refine ⟨chartWordStar (XX n) A S, ?_, ?_, ?_, ?_⟩
    · exact chart_joint_reindex (wordSlice B₀ (QQ (zw n)) (ρw n))
        (strAppendEquiv [false, true] (doubledWord n)) (chartWordStar (XX n) A S)
        (chartWord_slice_star B₀ (QQ (zw n)) (ρw n) (XX n) A S
          (chartWord_pass_natural M xfer roots conj keep positive d lxfer hpc n) hB hρ hQ)
    · rw [chart_regular_slice_succ]
      exact chartWord_slice_star (placeSlice μ) (XX n) (placeSlice (MW μ n)) (XX n) A S
        (hnat n) hL hreg hW
    · exact chartWord_star_pass PP (QQ (zw n)) (QQ (zw (n + 1))) (XX n) A S (chartWordStar (XX n) A S)
        hP hQ (chartWord_cross M xfer roots conj keep positive d lxfer hpc n)
        (chartWord_pass_cons M xfer roots conj keep positive d hpc n) (fun _ _ => rfl)
    · exact chartWord_star_pass CC (XX n) (XX (n + 1)) (XX n) A S (chartWordStar (XX n) A S)
        hX hW (chart_regular_cross M xfer roots conj keep positive d hpc hyb n)
        (chart_regular_pass_cons M xfer roots conj keep positive d hpc n) (fun _ _ => rfl)

set_option maxHeartbeats 1400000 in
/-- The action on the doubled wires and left multiplication by the same word
have identical adjoint coefficients. -/
theorem chart_regular_star
    {U : Matrix ((Z₀).L × (Z₀).L) ((Z₀).juxt (Z₀)).L ℂ}
    {ml : Matrix (Z₀).L ((Z₀).juxt (Z₀)).L ℂ}
    {fl : Matrix (Z₀).L (ZUnit).L ℂ}
    (hU : IsProductLift (Z₀).base (Z₀).base ((Z₀).juxt (Z₀)).base
      (1 : Matrix ((Z₀).X.Xo × (Z₀).X.Xo) ((Z₀).X.Xo × (Z₀).X.Xo) ℂ) U)
    (hml : IsLiftOf ((Z₀).juxt (Z₀)).base (Z₀).base (pairsMul₀ d true (Z₀).X.incl) ml)
    (hfl : IsLiftOf (ZUnit).base (Z₀).base (pairsUnit₀ d true (Z₀).X.incl) fl) :
    ∃ Sw : (n : ℕ) → Matrix ((Wd) n) ((Wd) n) ℂ, ∀ n,
      (∀ w, (ρw n w)ᴴ = ∑ j, Sw n j w • ρw n j) ∧
      (∀ w, (placeSlice (MW (ml * Uᴴ) n) w)ᴴ = ∑ j, Sw n j w • placeSlice (MW (ml * Uᴴ) n) j) := by
  have hs : (loopScale d true : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (loopProj_spec d true).1.ne'
  have hreal : star (loopScale d true : ℂ) = (loopScale d true : ℂ) := Complex.conj_ofReal _
  have hlaws := chart_pairs_laws d (Z₀).X.iso (chartInclusion_range M xfer roots conj keep positive d hpc)
  obtain ⟨A, hB, hL, hP, hX⟩ := chart_joint_cup
    (chartLiftCode M xfer roots conj keep positive d hpc hU hml hfl (loopScale d true : ℂ) hlaws)
    (Y := DW) PP CC B₀ (ml * Uᴴ) (loopScale d true : ℂ) hs hreal rfl
    (chartWord_frob_pass M xfer roots conj keep positive d lxfer hpc hU hml hfl (loopScale d true : ℂ) hlaws)
    (chart_regular_cross_frob M xfer roots conj keep positive d lxfer hpc hU hml hfl (loopScale d true : ℂ) hlaws)
    (chartSlices_mul M xfer roots conj keep positive d lxfer hpc hU hml)
    (chartSlices_gram M xfer roots conj keep positive d hpc)
  choose Sw hSw using chart_joint_star_pass M xfer roots conj keep positive d lxfer hpc
    (ml * Uᴴ) A hB hL hP hX (chart_regular_cross_yb M xfer roots conj keep positive d lxfer hpc)
    (chart_regular_pass_natural M xfer roots conj keep positive d lxfer hpc hU hml)
  exact ⟨Sw, fun n => ⟨(hSw n).1, (hSw n).2.1⟩⟩

end SymPlGH.Paper.Section15Steps
