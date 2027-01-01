module

public import SymPlGH.Paper.Section15PiecesChartReadsSwapCore
public import SymPlGH.Paper.Section15PiecesChartReads

/-! # Passing two bundled reads through one another -/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix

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

include lxfer in
/-- Crossing the two bundles on their reads gives the compressed crossing of the underlying objects. -/
theorem chart_reads_swap
    (B B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj)
      (keep := keep) (positive := positive) (d := d) hpc)
    (h : B.L) (h' : B'.L) (y : B'.X.Xo) (x : B.X.Xo) :
    ∑ t, ∑ j, bundleCross M xfer roots conj keep positive d B B' (j,t) (h,h') •
        (liftDualRead B'.base j y * liftDualRead B.base t x) =
      ∑ z, ∑ w, B.X.cross B'.X (y,x) (z,w) •
        (liftDualRead B.base h z * liftDualRead B'.base h' w) := by
  obtain ⟨U, hU⟩ := BundleData.juxt_productLift M xfer roots conj keep positive d B B'
  obtain ⟨V, hV⟩ := BundleData.juxt_productLift M xfer roots conj keep positive d B' B
  obtain ⟨hml, he⟩ := chart_swap_lift M xfer roots conj keep positive d lxfer hpc B B' hU hV
  have hx := chart_reads_product hpc hU hml h h' (y,x)
  erw [he] at hx
  refine Eq.trans ?_ hx
  exact chart_swap_contract V (bundleCross M xfer roots conj keep positive d B B')
    (fun g => liftDualRead (B'.juxt B).base g (y,x))
    (fun j t y' x' => liftDualRead B'.base j y' * liftDualRead B.base t x')
    (h,h') y x (fun j t => chart_reads_product hpc hV (isLiftOf_one_lift (B'.juxt B).base) j t (y,x))

end SymPlGH.Paper.Section15Steps

