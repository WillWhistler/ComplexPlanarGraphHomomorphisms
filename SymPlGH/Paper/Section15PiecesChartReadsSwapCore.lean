module

public import SymPlGH.Paper.Section15StepsBundlesEqualLabelsLemma
public import SymPlGH.Paper.Section15BundlesLabelsActMul

/-!
# Reading a crossing on the equal-label subspace

The identification of a product of lifts is an isometry onto the
equal-label subspace. After taking its adjoint on the output, the full
bundle crossing and the crossing at one place give the same read.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix

private theorem chart_swap_ranges {L L' W W' : Type}
    [Fintype L] [Fintype L'] [Fintype W] [Fintype W'] [DecidableEq W']
    {U : Matrix L W ℂ} {V : Matrix L' W' ℂ}
    {E : Matrix L L ℂ} {E' : Matrix L' L' ℂ} {R c : Matrix L' L ℂ}
    (hi : Vᴴ * V = 1) (hu : U * Uᴴ = E) (hv : V * Vᴴ = E')
    (hr : R * E = c) (hl : E' * R = c) :
    Vᴴ * c = Vᴴ * R ∧ (Vᴴ * R * U) * Uᴴ = Vᴴ * R := by
  have hc : Vᴴ * c = Vᴴ * R := by
    rw [← hl, ← hv, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hi, Matrix.one_mul]
  refine ⟨hc, ?_⟩
  rw [Matrix.mul_assoc, hu, Matrix.mul_assoc, hr, hc]

/-- A matrix-valued read of the identity map on a reverse product,
contracted with one column of the crossing. -/
theorem chart_swap_contract {J T G X Y K : Type} [Fintype J] [Fintype T]
    [Fintype G] [DecidableEq G] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (V : Matrix (J × T) G ℂ) (R : Matrix (J × T) (T × J) ℂ)
    (F : G → Matrix K K ℂ) (D : J → T → Y → X → Matrix K K ℂ)
    (p : T × J) (y : Y) (x : X)
    (hd : ∀ j t, ∑ g, ((1 : Matrix G G ℂ) * Vᴴ) g (j,t) • F g =
      ∑ y', ∑ x', (1 : Matrix (Y × X) (Y × X) ℂ) (y,x) (y',x') • D j t y' x') :
    ∑ t, ∑ j, R (j,t) p • D j t y x = ∑ g, (Vᴴ * R) g p • F g := by
  have hid (j : J) (t : T) : ∑ g, Vᴴ g (j,t) • F g = D j t y x := by
    simpa [Matrix.one_apply, ite_and, ite_smul] using hd j t
  calc
    _ = ∑ b : J × T, R b p • ∑ g, Vᴴ g b • F g := by
      rw [Finset.sum_comm, Fintype.sum_prod_type]
      simp only [hid]
    _ = _ := by
      simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun b _ => by rw [mul_comm]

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
/-- The lift of the compressed string crossing and its action after
extending along the adjoint of the product isometry. -/
theorem chart_swap_lift
    (B B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj)
      (keep := keep) (positive := positive) (d := d) hpc)
    {U : Matrix (B.L × B'.L) (B.juxt B').L ℂ}
    {V : Matrix (B'.L × B.L) (B'.juxt B).L ℂ}
    (hU : IsProductLift B.base B'.base (B.juxt B').base
      (1 : Matrix (B.X.Xo × B'.X.Xo) (B.X.Xo × B'.X.Xo) ℂ) U)
    (hV : IsProductLift B'.base B.base (B'.juxt B).base
      (1 : Matrix (B'.X.Xo × B.X.Xo) (B'.X.Xo × B.X.Xo) ℂ) V) :
    IsLiftOf (B.juxt B').base (B'.juxt B).base (B.X.cross B'.X)
        (Vᴴ * bundleCross M xfer roots conj keep positive d B B' * U) ∧
      (Vᴴ * bundleCross M xfer roots conj keep positive d B B' * U) * Uᴴ =
        Vᴴ * bundleCross M xfer roots conj keep positive d B B' := by
  have hc := bundle_oneCross_isLift M xfer roots conj keep positive d hpc lxfer B B' hU hV
  rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at hc
  obtain ⟨hr,hl⟩ := Corner.bundleCross_equalLabels M xfer roots conj keep positive d B B' lxfer
  obtain ⟨hs,he⟩ := chart_swap_ranges hV.1 hU.2.1 hV.2.1 hr hl
  refine ⟨?_, he⟩
  erw [← hs]
  exact hc

end SymPlGH.Paper.Section15Steps

