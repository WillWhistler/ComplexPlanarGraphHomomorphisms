module

public import SymPlGH.Paper.Section15PiecesChartRegularSlices
public import SymPlGH.Paper.Section15PiecesChartWordPassNatural
public import SymPlGH.Paper.Section15PiecesChartActionStar
public import SymPlGH.Paper.Section15PiecesChartGramColumns

/-!
# Lemma 15.75 · The unit vector of a regular chart

On unit columns the balanced action reduces to the original slices. In a word
product, passage sends the unit of the first letter to itself, leaving the unit
of the tail to cancel against the regular slices of the remaining word.
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

/-- Evaluation at the tensor of the two units recovers every coefficient of the lift. -/
theorem chart_regular_lift_apply {Λ W : Type} [Fintype Λ] [DecidableEq Λ] [Fintype W] [DecidableEq W]
    (A : RegAlgebra Λ ℂ)
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0)
    (Q : RefPassage Λ W ℂ) (hq : Q.PassUnit A) (B : W → Matrix W W ℂ)
    (u : W → ℂ) (hu : ∀ h, B h *ᵥ u = Pi.single h 1) (v : Λ × W → ℂ) :
    liftChart A Q B v *ᵥ chartPure A.unit u = v := by
  have hunit : chartPure A.unit u = unitCols A *ᵥ u := by
    funext ⟨i,w⟩
    simp [chartPure, Matrix.mulVec, dotProduct, unitCols]
  rw [hunit, Matrix.mulVec_mulVec, liftChart, LinearMap.comp_apply, balancedCore_mul_unitCols A hmu Q hq]
  funext ⟨i,w⟩
  change ∑ y, (chartSliceSum A B v * unitCols (Y := W) A) (i,w) y * u y = v (i,w)
  simp only [chartSliceSum_unitCols A hmu, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  change ∑ l, v (i,l) * (B l *ᵥ u) w = v (i,w)
  simp [hu, Pi.single_apply]

/-- The scale of a Frobenius multiplication cancels the reciprocal scale of its unit. -/
theorem chart_regular_unscale {H : Type} [Fintype H] [DecidableEq H]
    (μ : Matrix H (H × H) ℂ) (u : Matrix H Unit ℂ) (s : ℂ) (hs : s ≠ 0)
    (hf : SpecialDaggerFrobeniusMatrix (s⁻¹ • μ) (s • u) 1) (h : H) :
    placeSlice μ h *ᵥ (fun y => u y ()) = Pi.single h 1 := by
  have hr := hf.rightUnit
  rw [SymPlGH.CopyPartition.insertRightUnit_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, inv_mul_cancel₀ hs, one_smul] at hr
  funext i
  have hv := congrFun (congrFun hr i) h
  simpa [placeSlice, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_prod_type,
    insertRightUnit, Matrix.kroneckerMap_apply, Matrix.one_apply, Pi.single_apply] using hv

private theorem chart_regular_kron {H W : Type} [Fintype H] [Fintype W]
    (A : Matrix H H ℂ) (B : Matrix W W ℂ) (u : H → ℂ) (v : W → ℂ) :
    (A ⊗ₖ B) *ᵥ chartPure u v = chartPure (A *ᵥ u) (B *ᵥ v) := by
  funext ⟨i,j⟩
  simp only [chartPure, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => mul_mul_mul_comm (A i x) (B j y) (u x) (v y)

/-- Right units compose under the word product when the passage preserves the head unit. -/
theorem chart_regular_word_unit {H W : Type} [Fintype H] [DecidableEq H] [Fintype W] [DecidableEq W]
    (B : H → Matrix H H ℂ) (X : Matrix (H × W) (W × H) ℂ) (C : W → Matrix W W ℂ)
    (u : H → ℂ) (v : W → ℂ)
    (hu : ∀ h, B h *ᵥ u = Pi.single h 1) (hv : ∀ w, C w *ᵥ v = Pi.single w 1)
    (hx : ∀ a b, passageBlock X a b *ᵥ u = if a = b then u else 0)
    (z : H × W) :
    wordSlice B X C z *ᵥ chartPure u v = Pi.single z 1 := by
  obtain ⟨h,w⟩ := z
  rw [wordSlice, Matrix.sum_mulVec, Finset.sum_eq_single w]
  · rw [chart_regular_kron, ← Matrix.mulVec_mulVec, hx, ite_eq_left rfl, hu, hv]
    funext ⟨i,a⟩
    by_cases e : i = h <;> simp [chartPure, Pi.single_apply, e]
  · intro b _ hb
    rw [chart_regular_kron, ← Matrix.mulVec_mulVec, hx, ite_eq_right hb, Matrix.mulVec_zero]
    ext
    simp [chartPure]
  · simp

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


local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc
local notation "XX" => wordPastZero M xfer roots conj keep positive d hpc
local notation "MW" => stringMul M xfer roots conj keep positive d hpc

local notation "ZW" => zeroWord M xfer roots conj keep positive d hpc
local notation "Wd" => fun n => wordL M xfer roots conj keep positive d hpc (ZW n)
local notation "SW" => stringUnitVec M xfer roots conj keep positive d hpc
local notation "XC" => bundleCross M xfer roots conj keep positive d Z₀ Z₀
local notation "ZUnit" => unitBundle M xfer roots conj keep positive d hpc

/-- The right unit of the lifted multiplication before tensoring the letters. -/
theorem chart_regular_letter_unit
    {U : Matrix ((Z₀).L × (Z₀).L) ((Z₀).juxt (Z₀)).L ℂ}
    {ml : Matrix (Z₀).L ((Z₀).juxt (Z₀)).L ℂ}
    {fl : Matrix (Z₀).L (ZUnit).L ℂ}
    (hU : IsProductLift (Z₀).base (Z₀).base ((Z₀).juxt (Z₀)).base
      (1 : Matrix ((Z₀).X.Xo × (Z₀).X.Xo) ((Z₀).X.Xo × (Z₀).X.Xo) ℂ) U)
    (hml : IsLiftOf ((Z₀).juxt (Z₀)).base (Z₀).base (pairsMul₀ d true (Z₀).X.incl) ml)
    (hfl : IsLiftOf (ZUnit).base (Z₀).base (pairsUnit₀ d true (Z₀).X.incl) fl) (h : (Z₀).L) :
    placeSlice (ml * Uᴴ) h *ᵥ (fun y => bundleUnitVec M xfer roots conj keep positive d hpc Z₀ fl y ()) =
      Pi.single h 1 := by
  have hs : (loopScale d true : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (loopProj_spec d true).1.ne'
  have hlaws := chart_pairs_laws d (Z₀).X.iso (chartInclusion_range M xfer roots conj keep positive d hpc)
  exact chart_regular_unscale _ _ (loopScale d true : ℂ) hs
    (chartLiftCode M xfer roots conj keep positive d hpc hU hml hfl _ hlaws).frob h

/-- A unit vector fixed by passing one letter is fixed by passing every word. -/
theorem chart_regular_unit_past (u : (Z₀).L → ℂ)
    (hx : ∀ a b, passageBlock XC a b *ᵥ u = if a = b then u else 0)
    (n : ℕ) (a b : (Wd) n) :
    passageBlock (XX n) a b *ᵥ u = if a = b then u else 0 := by
  induction n with
  | zero =>
    obtain ⟨⟩ := a
    obtain ⟨⟩ := b
    change (1 : Matrix (Z₀).L (Z₀).L ℂ) *ᵥ u = if () = () then u else 0
    rw [ite_eq_left rfl, Matrix.one_mulVec]
  | succ n ih =>
    obtain ⟨i,a⟩ := a
    obtain ⟨j,b⟩ := b
    rw [chartWord_past_succ, passageBlock_successiveCablePassage, ← Matrix.mulVec_mulVec, ih]
    change passageBlock XC i j *ᵥ (if a = b then u else 0) =
      if ((i,a) : (Z₀).L × (Wd) n) = (j,b) then u else 0
    by_cases e : a = b <;> simp [e, hx]

/-- The right unit of the word product is the tensor power of the head unit. -/
theorem chart_regular_string_unit (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ) (u : (Z₀).L → ℂ)
    (hu : ∀ h, placeSlice μ h *ᵥ u = Pi.single h 1)
    (hx : ∀ a b, passageBlock XC a b *ᵥ u = if a = b then u else 0)
    (n : ℕ) (h : (Wd) n) :
    placeSlice (MW μ n) h *ᵥ SW u n = Pi.single h 1 := by
  induction n with
  | zero =>
    rw [chart_regular_slice_zero, Matrix.one_mulVec]
    funext i
    simp [stringUnitVec, Pi.single_apply]
    exact Subsingleton.elim (α := Unit) i h
  | succ n ih =>
    rw [chart_regular_slice_succ]
    exact chart_regular_word_unit _ _ _ u (SW u n) hu ih
      (chart_regular_unit_past M xfer roots conj keep positive d hpc u hx n) h

end SymPlGH.Paper.Section15Steps
