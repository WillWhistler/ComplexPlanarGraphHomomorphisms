module

public import SymPlGH.Paper.Section15PiecesChartWordStarSeed
public import SymPlGH.Paper.Section15StepsBundlesProductNatural
public import SymPlGH.Paper.Section15StepsBundlesThreeYB
public import SymPlGH.Paper.Section15ZeroAlgSummandLift
public import SymPlGH.Core.ProbeHalfBraidMatrices

/-!
# The crossing of two copies of the regular chart

Multiplication is natural in each variable of the crossing, so it supplies
both the regular reader and the multiplication of the lifted Frobenius code.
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
set_option quotPrecheck false in
set_option hygiene false in
local notation "ZUnit" => unitBundle M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "X₀" => bundleCross M xfer roots conj keep positive d (Z₀) (Z₀)

open SymPlGH.Evaluation.Odd.Codes (FrobPassLaws placeSlice passReaderNatural_of_onePassHom)
open SymPlGH.Even.Record (PassReaderNatural)

variable
    {U : Matrix ((Z₀).L × (Z₀).L) ((Z₀).juxt (Z₀)).L ℂ}
    {ml : Matrix (Z₀).L ((Z₀).juxt (Z₀)).L ℂ}
    {fl : Matrix (Z₀).L (ZUnit).L ℂ}
    (hU : IsProductLift (Z₀).base (Z₀).base ((Z₀).juxt (Z₀)).base
      (1 : Matrix ((Z₀).X.Xo × (Z₀).X.Xo) ((Z₀).X.Xo × (Z₀).X.Xo) ℂ) U)
    (hml : IsLiftOf ((Z₀).juxt (Z₀)).base (Z₀).base (pairsMul₀ d true (Z₀).X.incl) ml)
    (hfl : IsLiftOf (ZUnit).base (Z₀).base (pairsUnit₀ d true (Z₀).X.incl) fl)

include lxfer

/-- The crossing satisfies the three-bundle Yang–Baxter equation. -/
theorem chart_regular_cross_yb : ProbeHalfBraid X₀ X₀ X₀ :=
  (probeHalfBraid_iff_matrices _ _ _).2
    (bundle_yb_three M xfer roots conj keep positive d (Z₀) (Z₀) (Z₀) lxfer).symm

include hU hml in
/-- Passing a product through the other bundle. -/
theorem chart_regular_cross_mul : MatrixPassNatural (successiveCablePassage X₀ X₀) X₀ (ml * Uᴴ) := by
  have h := bundleCross_productMap M xfer roots conj keep positive d (Z₀) (Z₀) (Z₀) (Z₀) lxfer hU
    (chartProduct_F0 M xfer roots conj keep positive d hpc) ml hml
  rw [successivePass_eq_cable] at h
  exact h

include hU hml in
/-- Passing the other bundle through a product gives the regular reader law. -/
theorem chart_regular_cross_natural : PassReaderNatural X₀ X₀ (placeSlice (ml * Uᴴ)) := by
  have h := bundleCross_productMap_onePass M xfer roots conj keep positive d lxfer (Z₀) (Z₀) hU
    ⟨1, one_ne_zero, by rw [one_smul]; exact chartProduct_F0 M xfer roots conj keep positive d hpc⟩ hml
  exact passReaderNatural_of_onePassHom (C := X₀) (Lz := X₀) (N := ml * Uᴴ) h

include hfl in
/-- The unit passes freely through the bundle. -/
theorem chart_regular_cross_unit : MatrixPassNatural unitCarrierPassage X₀
    (bundleUnitVec M xfer roots conj keep positive d hpc (Z₀) fl) :=
  unitNatural_of_vec ((bundleUnit_passes M xfer roots conj keep positive d hpc lxfer (Z₀) (Z₀)
    (chartUnit_F0 M xfer roots conj keep positive d hpc) fl hfl).2.2)

set_option maxHeartbeats 640000 in
/-- The self-crossing respects the Frobenius code of the chart. -/
theorem chart_regular_cross_frob
    (s : ℂ)
    (hlaws : SpecialDaggerFrobeniusMatrix (s⁻¹ • pairsMul₀ d true (Z₀).X.incl)
      (s • pairsUnit₀ d true (Z₀).X.incl) 1) :
    FrobPassLaws (chartLiftCode M xfer roots conj keep positive d hpc hU hml hfl s hlaws) X₀ := by
  have hx := Corner.bundleCross_unitary M xfer roots conj keep positive d (Z₀) (Z₀) lxfer
  refine ⟨hx.1, hx.2, one_kron_one_comm X₀, ?_, ?_⟩
  · exact MatrixPassNatural.smul s⁻¹
      (chart_regular_cross_mul M xfer roots conj keep positive d lxfer hpc hU hml)
  · exact MatrixPassNatural.smul s
      (chart_regular_cross_unit M xfer roots conj keep positive d lxfer hpc hfl)

end SymPlGH.Paper.Section15Steps

