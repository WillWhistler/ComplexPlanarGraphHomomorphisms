module

public import SymPlGH.Paper.Section15PiecesChart1572
public import SymPlGH.Paper.Section15BundlesLabelsActUnit
public import SymPlGH.Paper.Section15StepsLiftsLiftedVectorExists
public import SymPlGH.Paper.Section15LoopsProjectionShore
public import SymPlGH.Paper.Section15PiecesChartLaws

/-!
# The unit acting on the doubled wire in the unscaled chart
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

private theorem chart_juxt_ones {I J W : Type} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] [Fintype W] [DecidableEq W] (e : W ≃ I × I) (R : Matrix I J ℂ)
    (hp : ∀ i, ∑ j, (R * Rᴴ) i j = 1) :
    ((R ⊗ₖ R).submatrix e id * ((R ⊗ₖ R).submatrix e id)ᴴ) *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := by
  rw [juxt_incl_proj]
  funext y
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, mul_one]
  rw [Fintype.sum_equiv e _
    (fun p => (R * Rᴴ) (e y).1 p.1 * (R * Rᴴ) (e y).2 p.2) (fun _ => rfl), Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, hp, mul_one]

private theorem chart_submatrix_unit {L I W : Type} [Fintype L] [DecidableEq I] [DecidableEq W]
    (e : W ≃ I) (u : L → ℂ) (B : L → Matrix I I ℂ) (h : ∑ l, u l • B l = 1) :
    ∑ l, u l • (B l).submatrix e e = 1 := by
  have k := congrArg (fun T => T.submatrix e e) h
  rw [Matrix.submatrix_one_equiv] at k
  rw [← k]
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.submatrix_apply]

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
local notation "B₀" => chartSlices M xfer roots conj keep positive d hpc


omit [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
private theorem pairHatAct_unit_vec {Xo : Type} [Fintype Xo]
    (ι : Matrix (stringWire d (pairWord true)) Xo ℂ)
    (hfix : (ι * ιᴴ) *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1) :
    ∑ x, (ιᴴ *ᵥ fun _ => (1 : ℂ)) x • pairHatAct d true ι x = 1 := by
  have h := pairHatAct_unit d true ι hfix
  simpa only [Matrix.mul_apply, pairOnes, Matrix.of_apply, Matrix.mulVec, dotProduct] using h

include hpc in
private theorem liftPairAct_unit_unscaled {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX)
    (ι : Matrix (stringWire d (pairWord true)) Xo ℂ)
    {u : Matrix Y.Λ.L ((shoreFamily M).Tup bundleSort) ℂ}
    (hu : IsLiftedVector Y (ιᴴ *ᵥ fun _ => (1 : ℂ)) u)
    (hfix : (ι * ιᴴ) *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1) :
    ∑ l, (u *ᵥ fun _ => (1 : ℂ)) l •
      (Codes.placeSlice (liftPairAct Y (pairHatAct d true ι)) l).submatrix doubledEquiv doubledEquiv = 1 := by
  have he := liftPairAct_liftedVector hpc Y hu (pairHatAct d true ι)
  exact chart_submatrix_unit doubledEquiv _ _ (he.trans (pairHatAct_unit_vec M d ι hfix))

/-- For the unscaled action the correct unit is the lifted vector of the
all-ones function on the two grade-zero factors. -/
theorem chartSlices_of_lifted_unit
    {u : Matrix (Z₀).L ((shoreFamily M).Tup bundleSort) ℂ}
    (hu : IsLiftedVector (Z₀).base ((Z₀).X.inclᴴ *ᵥ fun _ => (1 : ℂ)) u)
    (hfix : ((Z₀).X.incl * (Z₀).X.inclᴴ) *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1) :
    ∑ l, (u *ᵥ fun _ => (1 : ℂ)) l • B₀ l = 1 := by
  exact liftPairAct_unit_unscaled M d hpc (Z₀).base (Z₀).X.incl hu hfix

/-- The ordinary chart slices admit an actual unit on the whole doubled wire. -/
theorem chartSlices_unit_exists :
    ∃ u : Matrix (Z₀).L ((shoreFamily M).Tup bundleSort) ℂ,
      IsLiftedVector (Z₀).base ((Z₀).X.inclᴴ *ᵥ fun _ => (1 : ℂ)) u ∧
      ∑ l, (u *ᵥ fun _ => (1 : ℂ)) l • B₀ l = 1 := by
  obtain ⟨u, hu⟩ := liftedObject_unit_exists xfer conj keep hpc
    (Corner.finePasses39_bothSides M xfer roots conj keep positive d
      (Corner.pair_hR M xfer roots conj keep positive) (Corner.pair_hC M xfer roots conj keep positive)
      bundleSort hpc) (X := (Z₀).X) (Z₀).base
  refine ⟨u, hu, chartSlices_of_lifted_unit M xfer roots conj keep positive d hpc hu ?_⟩
  let AA := gradeZeroAlgBundle M xfer roots conj keep positive d hpc
  let w : List FineLetter := [(true, false), (false, false)]
  have hp : AA.X.incl * AA.X.inclᴴ = gradeZeroProj d w :=
    (SymPlGH.Decision.Spaces.Pair.isoMat_spec (gradeZeroProj_herm d _) (gradeZeroProj_idem d _)).2
  exact chart_juxt_ones (stringAppendEquiv d w w) AA.X.incl (by rw [hp]; exact gradeZeroProj_row_sum d w)

end SymPlGH.Paper.Section15Steps

