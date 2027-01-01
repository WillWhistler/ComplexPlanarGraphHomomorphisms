module

public import SymPlGH.Paper.Section15PiecesChartRegularPairMulBlocks
public import SymPlGH.Paper.Section15PiecesChartReadsSwapCore
public import SymPlGH.Paper.Section15StepsBundlesProductCross

/-!
# Reading a lifted map through the padding of a bundle

The adjoint of the identification of a product recovers the composite
padding on all inputs, including those outside the equal-label range.
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps.ChartRegularPair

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
local notation "BO" => BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj)
      (keep := keep) (positive := positive) (d := d) hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "GH" => ((shoreFamily M).Tup bundleSort × strType q [false])

open scoped ComplexOrder in
private theorem recover {I J K : Type} [Fintype J] [Fintype K] [DecidableEq K]
    {H : Matrix I J ℂ} {T : Matrix I K ℂ} (V : Matrix J K ℂ)
    (hi : Vᴴ * V = 1) (ht : T = H * V) (hg : T * Tᴴ = H * Hᴴ) : T * Vᴴ = H := by
  have hv : (T * Vᴴ - H) * V = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, hi, Matrix.mul_one, ← ht, sub_self]
  have hh : (T * Vᴴ - H) * Hᴴ = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, ← Matrix.conjTranspose_mul, ← ht, hg, sub_self]
  apply sub_eq_zero.mp
  apply Matrix.self_mul_conjTranspose_eq_zero.mp
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_sub, ← Matrix.mul_assoc, hv, Matrix.zero_mul, hh, sub_self]

/-- A map of lifts intertwines the padding blocks. -/
theorem rel_lift (B B' : BO) {f : Matrix B'.X.Xo B.X.Xo ℂ} {m : Matrix B'.L B.L ℂ}
    (hm : IsLiftOf B.base B'.base f m) :
    Rel (psiBlk B.base.Λ.ψ) (psiBlk B'.base.Λ.ψ) f m := by
  intro y a
  rw [← psiBlk_mapL, ← psiBlk_mapX, hm.2.2]

/-- The identification of a product read in the reverse direction. -/
theorem rel_juxt (B B' : BO) {U : Matrix (B.base.Λ.L × B'.base.Λ.L) (B.juxt B').base.Λ.L ℂ}
    (hU : IsProductLift B.base B'.base (B.juxt B').base
      (1 : Matrix (B.X.Xo × B'.X.Xo) (B.X.Xo × B'.X.Xo) ℂ) U) :
    Rel (prod (psiBlk B.base.Λ.ψ) (psiBlk B'.base.Λ.ψ))
      (psiBlk (B.juxt B').base.Λ.ψ) 1 Uᴴ := by
  have hψ : (B.juxt B').base.Λ.ψ * (Uᴴ ⊗ₖ (1 : Matrix GH GH ℂ)) = prodPsi B.base B'.base := by
    have hi : (U ⊗ₖ (1 : Matrix GH GH ℂ))ᴴ * (U ⊗ₖ (1 : Matrix GH GH ℂ)) = 1 := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        hU.1, Matrix.one_mul, Matrix.one_kronecker_one]
    have he := recover _ hi (productLift_psi_one hU)
      ((B.juxt B').base.Λ.ψ_range.trans (prodPsi_mul_adj hpc).symm)
    rwa [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one] at he
  intro y a
  rw [← psiBlk_mapL, hψ, psiBlk_prodPsi]
  simp [Matrix.one_apply, ite_smul, prod]

include lxfer in
/-- A crossing read through both bundles. -/
theorem rel_cross (B B' : BO) :
    Rel (prod (psiBlk B.base.Λ.ψ) (psiBlk B'.base.Λ.ψ))
      (prod (psiBlk B'.base.Λ.ψ) (psiBlk B.base.Λ.ψ))
      (B.X.cross B'.X) (bundleCross M xfer roots conj keep positive d B B') := by
  obtain ⟨U, hu⟩ := BundleData.juxt_productLift M xfer roots conj keep positive d B B'
  obtain ⟨V, hv⟩ := BundleData.juxt_productLift M xfer roots conj keep positive d B' B
  obtain ⟨hm, he⟩ := chart_swap_lift M xfer roots conj keep positive d lxfer hpc B B' hu hv
  have h := (rel_lift M xfer roots conj keep positive d hpc (B.juxt B') (B'.juxt B) hm).comp
    (rel_juxt M xfer roots conj keep positive d hpc B B' hu)
  rw [Matrix.mul_one, he] at h
  exact (rel_juxt M xfer roots conj keep positive d hpc B' B hv).cancel h

/-- Two maps with the same reads into a bundle agree. -/
theorem rel_unique (B : BO) {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]
    {R : X → I → Matrix GH GH ℂ}
    {f : Matrix B.X.Xo X ℂ} {m n : Matrix B.L I ℂ}
    (hm : Rel R (psiBlk B.base.Λ.ψ) f m) (hn : Rel R (psiBlk B.base.Λ.ψ) f n) :
    m = n := by
  apply cancel_psi B.base.Λ.ψ (legSize M) (shore_size_ne_zero M) (lift_ptrR_psi hpc B.base)
  apply psiBlk_ext
  intro y a
  rw [psiBlk_mapL, psiBlk_mapL, hm, hn]

end SymPlGH.Paper.Section15Steps.ChartRegularPair
