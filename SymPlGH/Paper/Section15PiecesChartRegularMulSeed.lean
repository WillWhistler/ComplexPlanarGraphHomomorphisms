module

public import SymPlGH.Paper.Section15PiecesChartRegularHalfBraid
public import SymPlGH.Paper.Section15PiecesChartRegularSlices
public import SymPlGH.Paper.Section15PiecesChartWordMulPass
public import SymPlGH.Paper.Section15PiecesChartAssoc
public import SymPlGH.Paper.Section15BundlesWithProductsLaws

/-!
# The left regular action of a word of chart bundles

The one-letter product is associative by the lift of the pair product.
The crossing between letters respects the lifted multiplication, so its
successive passages also carry the multiplication of every word.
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
open SymPlGH.Evaluation.Odd.Codes (placeSlice)
open SymPlGH.Even.Record (PassReaderNatural)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-- Read associativity as the multiplication law of the left regular action. -/
theorem chart_regular_of_assoc {H : Type} [Fintype H] [DecidableEq H]
    (m : Matrix H (H × H) ℂ)
    (ha : m * multiplyFirstPair m = m * ((1 : Matrix H H ℂ) ⊗ₖ m)) (a b : H) :
    placeSlice m a * placeSlice m b = ∑ t, m t (a,b) • placeSlice m t := by
  ext i j
  have h := congrFun (congrFun ha i) (a,b,j)
  simp only [Matrix.mul_apply, multiplyFirstPair, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.submatrix_apply, id, Fintype.sum_prod_type, Equiv.prodAssoc_symm_apply, mul_ite,
    mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at h
  rw [Finset.sum_comm] at h
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  simp only [placeSlice, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.submatrix_apply, id]
  rw [← h]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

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
local notation "XX" => wordPastZero M xfer roots conj keep positive d hpc
local notation "MW" => stringMul M xfer roots conj keep positive d hpc
local notation "CC" => bundleCross M xfer roots conj keep positive d Z₀ Z₀

set_option maxHeartbeats 640000 in
/-- The lifted multiplication on a single chart bundle acts by its own left slices. -/
theorem chart_regular_mul_seed
    {U : Matrix ((Z₀).L × (Z₀).L) ((Z₀).juxt (Z₀)).L ℂ}
    {ml : Matrix (Z₀).L ((Z₀).juxt (Z₀)).L ℂ}
    (hU : IsProductLift (Z₀).base (Z₀).base ((Z₀).juxt (Z₀)).base
        (1 : Matrix ((Z₀).X.Xo × (Z₀).X.Xo) ((Z₀).X.Xo × (Z₀).X.Xo) ℂ) U)
    (hml : IsLiftOf ((Z₀).juxt (Z₀)).base (Z₀).base (pairsMul₀ d true (Z₀).X.incl) ml) :
    let μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ := ml * Uᴴ
    ∀ a b, placeSlice μ a * placeSlice μ b = ∑ t, μ t (a,b) • placeSlice μ t := by
  obtain ⟨U₃, hU₃⟩ := BundleData.juxt_productLift M xfer roots conj keep positive d Z₀ ((Z₀).juxt (Z₀))
  exact chart_regular_of_assoc (ml * Uᴴ) (liftedProduct_assoc hU hml hpc hU₃
    (chart_pairsMul₀_assoc d (Z₀).X.iso (chartInclusion_range M xfer roots conj keep positive d hpc)))

variable (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ)

/-- Multiplication of a word passes through the chart bundle. -/
theorem chart_regular_mul_pass (hx : ProbeHalfBraid CC CC CC)
    (hp : MatrixPassNatural (successiveCablePassage CC CC) CC μ) :
    ∀ (n : ℕ) (t b u : (Wd) n),
      (∑ w₁, ∑ u₁, MW μ n t (w₁,u₁) • (passageBlock (XX n) w₁ b * passageBlock (XX n) u₁ u)) =
        ∑ s, MW μ n s (b,u) • passageBlock (XX n) t s := by
  intro n
  induction n with
  | zero =>
    intro t b u
    change (∑ _ : Unit, ∑ _ : Unit, (1 : ℂ) •
      ((1 : Matrix (Z₀).L (Z₀).L ℂ) * 1)) = ∑ _ : Unit, (1 : ℂ) • (1 : Matrix (Z₀).L (Z₀).L ℂ)
    simp
  | succ n ih =>
    rw [chartWord_mul_succ, chartWord_past_succ]
    exact chartWord_mul_pass_step CC (XX n) (XX n) μ (MW μ n)
      (chart_regular_halfBraid M xfer roots conj keep positive d hpc hx n)
      ((chartWord_mul_natural_iff _ _).mp hp) ih

/-- The slice law on one letter and the two crossing laws give the regular action on each word. -/
theorem chart_regular_mul_of_pass (hB : ∀ a b, placeSlice μ a * placeSlice μ b =
      ∑ j, μ j (a,b) • placeSlice μ j)
    (hx : ProbeHalfBraid CC CC CC)
    (hp : MatrixPassNatural (successiveCablePassage CC CC) CC μ)
    (hn : ∀ n, PassReaderNatural (XX n) (XX n) (placeSlice μ)) :
    ∀ n a b, placeSlice (MW μ n) a * placeSlice (MW μ n) b =
      ∑ j, MW μ n j (a,b) • placeSlice (MW μ n) j := by
  intro n
  induction n with
  | zero =>
    intro a b
    change (1 : Matrix Unit Unit ℂ) * (1 : Matrix Unit Unit ℂ) = ∑ _ : Unit, (1 : ℂ) • (1 : Matrix Unit Unit ℂ)
    simp
  | succ n ih =>
    rw [chart_regular_slice_succ, chartWord_mul_succ]
    exact wordSlice_mul (placeSlice μ) (XX n) (placeSlice (MW μ n)) (XX n) μ (MW μ n) hB ih (hn n)
      (chart_regular_mul_pass M xfer roots conj keep positive d hpc μ hx hp n)

end SymPlGH.Paper.Section15Steps
