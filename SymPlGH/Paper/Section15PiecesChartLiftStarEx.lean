module

public import SymPlGH.Paper.Section15PiecesChartLiftStar

/-!
# Adjoint closure for any representation at the chart scale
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

private theorem chart_dagger_of_special_ex {H Y : Type} [Fintype H] [DecidableEq H]
    [Fintype Y] [DecidableEq Y] (B : H → Matrix Y Y ℂ)
    (μ : Matrix H (H × H) ℂ) (u : Matrix H Unit ℂ) (s : ℂ) (hs : s ≠ 0) (hreal : star s = s)
    (hf : SpecialDaggerFrobeniusMatrix (s⁻¹ • μ) (s • u) 1)
    (hb : ∀ h l, B h * B l = ∑ j, μ j (h,l) • B j)
    (hg : ∑ h, B h * (B h)ᴴ = s^2 • (1 : Matrix Y Y ℂ)) :
    ∃ A : Matrix H H ℂ, ∀ h, (B h)ᴴ = ∑ j, A j h • B j :=
  ⟨Matrix.of fun j h => (μᴴ * u) (h,j) (), chart_dagger_of_special B μ u s hs hreal hf hb hg⟩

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

set_option maxHeartbeats 640000 in
/-- A scaled representation of the lifted chart code has the cup as
its matrix of adjoint coefficients. -/
theorem chartLiftCode_star_exists
    {U : Matrix ((Z₀).L × (Z₀).L) ((Z₀).juxt (Z₀)).L ℂ}
    {ml : Matrix (Z₀).L ((Z₀).juxt (Z₀)).L ℂ}
    {fl : Matrix (Z₀).L (ZUnit).L ℂ}
    (hU : IsProductLift (Z₀).base (Z₀).base ((Z₀).juxt (Z₀)).base
      (1 : Matrix ((Z₀).X.Xo × (Z₀).X.Xo) ((Z₀).X.Xo × (Z₀).X.Xo) ℂ) U)
    (hml : IsLiftOf ((Z₀).juxt (Z₀)).base (Z₀).base (pairsMul₀ d true (Z₀).X.incl) ml)
    (hfl : IsLiftOf (ZUnit).base (Z₀).base (pairsUnit₀ d true (Z₀).X.incl) fl)
    (s : ℂ)
    (hlaws : SpecialDaggerFrobeniusMatrix (s⁻¹ • pairsMul₀ d true (Z₀).X.incl)
      (s • pairsUnit₀ d true (Z₀).X.incl) 1)
    {Y : Type} [Fintype Y] [DecidableEq Y] (B : (Z₀).L → Matrix Y Y ℂ)
    (hs : s ≠ 0) (hreal : star s = s)
    (hb : ∀ h l, B h * B l = ∑ j, (ml * Uᴴ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ) j (h,l) • B j)
    (hg : ∑ h, B h * (B h)ᴴ = s^2 • (1 : Matrix Y Y ℂ)) :
    ∃ A : Matrix (Z₀).L (Z₀).L ℂ, ∀ h, (B h)ᴴ = ∑ j, A j h • B j := by
  exact chart_dagger_of_special_ex B (ml * Uᴴ) (bundleUnitVec M xfer roots conj keep positive d hpc (Z₀) fl)
    s hs hreal (chartLiftCode M xfer roots conj keep positive d hpc hU hml hfl s hlaws).frob hb hg
end SymPlGH.Paper.Section15Steps

