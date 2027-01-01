module

public import SymPlGH.Paper.Section15PiecesChartRegularUnitCore
public import SymPlGH.Paper.Section15PiecesChartRegularCross

/-!
# Lemma 15.75 · The unit of the regular action on any word

The bundle crossing is involutive. Naturality of the lifted unit thus also
gives the block identities in the reverse direction needed for word products.
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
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
set_option maxHeartbeats 480000

private theorem chart_regular_reverse_unit {H : Type} [Fintype H] [DecidableEq H]
    (X : Matrix (H × H) (H × H) ℂ) (η : Matrix H Unit ℂ) (hinv : X * X = 1)
    (hn : MatrixPassNatural unitCarrierPassage X η) (a b : H) :
    passageBlock X a b *ᵥ (fun y => η y ()) = if a = b then (fun y => η y ()) else 0 := by
  unfold MatrixPassNatural at hn
  have k := congrArg (fun V => X * V) hn
  rw [← Matrix.mul_assoc, hinv, Matrix.one_mul, ← Matrix.mul_assoc] at k
  funext i
  have h := congrFun (congrFun k (i,a)) ((),b)
  by_cases e : a = b <;>
    simpa [passageBlock, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, unitCarrierPassage, Matrix.one_apply, e] using h.symm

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
local notation "MW" => stringMul M xfer roots conj keep positive d hpc

local notation "SW" => stringUnitVec M xfer roots conj keep positive d hpc
local notation "XC" => bundleCross M xfer roots conj keep positive d Z₀ Z₀
local notation "ZUnit" => unitBundle M xfer roots conj keep positive d hpc

include lxfer

/-- The chosen lifted unit works at every word length. -/
theorem chart_regular_unit_of_lift
    {U : Matrix ((Z₀).L × (Z₀).L) ((Z₀).juxt (Z₀)).L ℂ}
    {ml : Matrix (Z₀).L ((Z₀).juxt (Z₀)).L ℂ}
    {fl : Matrix (Z₀).L (ZUnit).L ℂ}
    (hU : IsProductLift (Z₀).base (Z₀).base ((Z₀).juxt (Z₀)).base
        (1 : Matrix ((Z₀).X.Xo × (Z₀).X.Xo) ((Z₀).X.Xo × (Z₀).X.Xo) ℂ) U)
    (hml : IsLiftOf ((Z₀).juxt (Z₀)).base (Z₀).base (pairsMul₀ d true (Z₀).X.incl) ml)
    (hfl : IsLiftOf (ZUnit).base (Z₀).base (pairsUnit₀ d true (Z₀).X.incl) fl)
    (n : ℕ) (h : (Wd) n) :
    placeSlice (MW (ml * Uᴴ) n) h *ᵥ
      SW (fun y => bundleUnitVec M xfer roots conj keep positive d hpc Z₀ fl y ()) n = Pi.single h 1 :=
  chart_regular_string_unit M xfer roots conj keep positive d hpc (ml * Uᴴ) _
    (chart_regular_letter_unit M xfer roots conj keep positive d hpc hU hml hfl)
    (chart_regular_reverse_unit XC _
      (Corner.bundleCross_inverse M xfer roots conj keep positive d Z₀ Z₀ lxfer)
      (chart_regular_cross_unit M xfer roots conj keep positive d lxfer hpc hfl)) n h

/-- The regular slices on each word have a common right unit, including the empty word. -/
theorem chart_regular_unit
    {U : Matrix ((Z₀).L × (Z₀).L) ((Z₀).juxt (Z₀)).L ℂ}
    {ml : Matrix (Z₀).L ((Z₀).juxt (Z₀)).L ℂ}
    (hU : IsProductLift (Z₀).base (Z₀).base ((Z₀).juxt (Z₀)).base
        (1 : Matrix ((Z₀).X.Xo × (Z₀).X.Xo) ((Z₀).X.Xo × (Z₀).X.Xo) ℂ) U)
    (hml : IsLiftOf ((Z₀).juxt (Z₀)).base (Z₀).base (pairsMul₀ d true (Z₀).X.incl) ml)
    (n : ℕ) :
    ∃ u : (Wd) n → ℂ, ∀ h, placeSlice (MW (ml * Uᴴ) n) h *ᵥ u = Pi.single h 1 := by
  obtain ⟨fl,hfl⟩ := chartUnitLift_exists M xfer roots conj keep positive d hpc
  exact ⟨SW (fun y => bundleUnitVec M xfer roots conj keep positive d hpc Z₀ fl y ()) n,
    chart_regular_unit_of_lift M xfer roots conj keep positive d lxfer hpc hU hml hfl n⟩

/-- Evaluating the regular lift of a word on the two unit vectors recovers its input. -/
theorem chart_regular_lift_unit
    {U : Matrix ((Z₀).L × (Z₀).L) ((Z₀).juxt (Z₀)).L ℂ}
    {ml : Matrix (Z₀).L ((Z₀).juxt (Z₀)).L ℂ}
    (hU : IsProductLift (Z₀).base (Z₀).base ((Z₀).juxt (Z₀)).base
        (1 : Matrix ((Z₀).X.Xo × (Z₀).X.Xo) ((Z₀).X.Xo × (Z₀).X.Xo) ℂ) U)
    (hml : IsLiftOf ((Z₀).juxt (Z₀)).base (Z₀).base (pairsMul₀ d true (Z₀).X.incl) ml)
    (n : ℕ) {Λ : Type} [Fintype Λ] [DecidableEq Λ] (A : RegAlgebra Λ ℂ)
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a,b) = if i = a then 1 else 0)
    (Q : RefPassage Λ ((Wd) n) ℂ) (hq : Q.PassUnit A) :
    ∃ u : (Wd) n → ℂ, ∀ v, liftChart A Q (placeSlice (MW (ml * Uᴴ) n)) v *ᵥ chartPure A.unit u = v := by
  obtain ⟨u,hu⟩ := chart_regular_unit M xfer roots conj keep positive d lxfer hpc hU hml n
  exact ⟨u, chart_regular_lift_apply A hmu Q hq _ u hu⟩

end SymPlGH.Paper.Section15Steps
