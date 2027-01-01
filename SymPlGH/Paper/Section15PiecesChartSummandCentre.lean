module

public import SymPlGH.Paper.Section15PiecesChartReads
public import SymPlGH.Paper.Section15CentreMarginalSlices
public import SymPlGH.Paper.Section15PiecesChartDomain1572

/-!
# Reading the action of the included centre through the dual wire
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Lift

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : SymPlGH.Evaluation.Odd.Record.ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  {M : pair.ShoreMatrices C finite S.charts} {pc : CodeFamily.Tup (shoreFamily M) bundleSort → ℂ}
  {Xo Xo' : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Xo'] [DecidableEq Xo']
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T))) ℂ}
  {cX' : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T)) × Xo')
    (Xo' × (CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T))) ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort

/-- Contracting the read against a lift agrees with contracting the source read against the original map. -/
theorem chart_liftDualRead_map (hpc : IsPlace M bundleSort pc)
    {Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX}
    {Y' : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo' cX'} {f : Matrix Xo' Xo ℂ}
    {fl : Matrix Y'.Λ.L Y.Λ.L ℂ} (hf : IsLiftOf Y Y' f fl) (h : Y.Λ.L) (i : Xo') :
    ∑ a, fl a h • liftDualRead Y' a i = ∑ z, f i z • liftDualRead Y h z := by
  ext c p
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, liftDualRead, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset Xo))]
  refine Finset.sum_congr rfl fun g _ => ?_
  have he := congrFun (congrFun (liftPastDual_isLift hpc hf) ((g, (c, ())), i)) (h, (p, ()))
  rw [mul_kronOne_entry, oneKron_mul_entry_apply] at he
  rw [← he]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

end Lift

private theorem chart_slices_direct_through {Z L I X V : Type}
    [Fintype L] [Fintype I] [Fintype X] [DecidableEq X] [Fintype V]
    (f : Matrix X I ℂ) (fl : Matrix L Z ℂ) (m : Matrix X (X × X) ℂ) (ml : Matrix L (L × L) ℂ)
    (R : L → X → Matrix V V ℂ) (T : Z → I → Matrix V V ℂ)
    (h : Z) (l : L) (y : X)
    (hf : ∀ u, ∑ a, fl a h • R a u = ∑ z, f u z • T h z)
    (hm : ∀ a, ∑ b, ml b (a,l) • R b y = ∑ u, ∑ x, m y (u,x) • (R a u * R l x)) :
    ∑ b, (∑ a, fl a h * ml b (a,l)) • R b y =
      ∑ i, ∑ x, (m * (f ⊗ₖ (1 : Matrix X X ℂ))) y (i,x) • (T h i * R l x) := by
  simp only [Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.smul_sum, hm, mul_kronOne_entry]
  simp only [Finset.smul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  conv_rhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  calc
    _ = m y (u,x) • ((∑ a, fl a h • R a u) * R l x) := by
      simp only [Matrix.sum_mul, Matrix.smul_mul, Finset.smul_sum]
      exact Finset.sum_congr rfl fun a _ => smul_comm _ _ _
    _ = _ := by
      rw [hf]
      simp only [Matrix.sum_mul, Matrix.smul_mul, Finset.smul_sum, mul_smul]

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

local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc
local notation "ZB" => centreBundle M xfer roots conj keep positive d hpc

set_option maxHeartbeats 800000 in
/-- Reading left multiplication by the centre gives the physical product with the included centre. -/
theorem chart_direct_centre_product (h : (ZB).L) (l : (BA).L) (y : (BA).X.Xo) :
    ∑ b, placeSlice (centreZeroAlgActF M xfer roots conj keep positive d lxfer hpc) h b l •
        liftDualRead (BA).base b y =
      ∑ i, ∑ x, (zeroAlgMul M xfer roots conj keep positive d hpc *
          (zeroAlgIncl M xfer roots conj keep positive d hpc ⊗ₖ (1 : Matrix (BA).X.Xo (BA).X.Xo ℂ))) y (i,x) •
        (liftDualRead (ZB).base h i * liftDualRead (BA).base l x) := by
  kernel_exact chart_slices_direct_through (Z := (ZB).L) (L := (BA).L) (I := (ZB).X.Xo)
    (X := (BA).X.Xo) (V := Fin q)
    (zeroAlgIncl M xfer roots conj keep positive d hpc)
    (zeroAlgInclL M xfer roots conj keep positive d hpc)
    (zeroAlgMul M xfer roots conj keep positive d hpc)
    (zeroAlgMl M xfer roots conj keep positive d hpc * (zeroAlgU M xfer roots conj keep positive d hpc)ᴴ)
    (liftDualRead (BA).base) (liftDualRead (ZB).base) h l y
    (chart_liftDualRead_map hpc (zeroAlgInclL_spec M xfer roots conj keep positive d hpc) h)
    (fun a => chart_reads_product hpc (zeroAlgU_spec M xfer roots conj keep positive d hpc)
      (zeroAlgMl_spec M xfer roots conj keep positive d hpc) a l y)

end SymPlGH.Paper.Section15Steps
