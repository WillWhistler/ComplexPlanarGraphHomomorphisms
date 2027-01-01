module

public import SymPlGH.Paper.Section15PiecesChartReadsSwap
public import SymPlGH.Paper.Section15PiecesChartCoiso
public import SymPlGH.Paper.Section15PiecesChartDomain1572

/-!
# The two separate actions on the doubled wire

Before the projection to the bundle of the pair, a slice with two
indices acts by a product. The first loop acts on the dual leg. The
second crosses the dual leg before acting on the other leg.
-/

@[expose] public section
noncomputable section

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Codes (placeSlice sum_kronecker_place kronecker_sum_place)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

section

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-- The loop matrix at a basis vector of the included space. -/
def chartLoopRead {J : Type} (ι : Matrix (stringWire d (loopWord true)) J ℂ) (x : J) :
    Matrix (Fin q) (Fin q) ℂ := ∑ a, ι a x • loopHat d true a

theorem chart_pair_read {J : Type} [Fintype J] (ι : Matrix (stringWire d (loopWord true)) J ℂ)
    (x y : J) :
    pairHatAct d true ((ι ⊗ₖ ι).submatrix (pairSplit d true) id) (x,y) =
      (chartLoopRead d ι x)ᵀ ⊗ₖ chartLoopRead d ι y := by
  rw [pairHatAct_eq_sum, ← (pairSplit d true).symm.sum_comp, Fintype.sum_prod_type]
  simp only [pairCoordHat, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.apply_symm_apply,
    id_eq, chartLoopRead, Matrix.transpose_sum, Matrix.transpose_smul, sum_kronecker_place]
  simp only [kronecker_sum_place, Matrix.smul_kronecker, Matrix.kronecker_smul, Finset.smul_sum, smul_smul]

end

private theorem chart_slices_contract {L J V : Type} [Fintype L] [Fintype J] [Fintype V]
    [DecidableEq V] (H T S : J → Matrix V V ℂ)
    (A : J × J → Matrix (V × V) (V × V) ℂ) (B : L → Matrix (V × V) (V × V) ℂ)
    (R : L → J × J → Matrix V V ℂ) (u : L → ℂ)
    (ha : ∀ x y, A (x,y) = (H x)ᵀ ⊗ₖ H y)
    (hb : ∀ l, B l = ∑ p, A p * (R l p ⊗ₖ (1 : Matrix V V ℂ)))
    (hr : ∀ x y, ∑ l, u l • R l (x,y) = T x * S y) :
    ∑ l, u l • B l =
      ((∑ x, (H x)ᵀ * T x) ⊗ₖ (1 : Matrix V V ℂ)) * ∑ y, S y ⊗ₖ H y := by
  simp only [hb, Fintype.sum_prod_type, Finset.smul_sum, sum_kronecker_place, Matrix.sum_mul, Matrix.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc, ← hr x y, ha]
  simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_sum, Matrix.mul_smul, sum_kronecker_place, Matrix.smul_kronecker]

private theorem chart_reads_one {L J H V : Type} [Fintype L] [DecidableEq L] [Fintype J] [DecidableEq J] [Fintype V]
    (R : L → J × J → Matrix V V ℂ) (U : Matrix H L ℂ) (T S : J → Matrix V V ℂ)
    (p : H) (x y : J)
    (h : ∑ l, ((1 : Matrix L L ℂ) * Uᴴ) l p • R l (x,y) =
       ∑ x', ∑ y', (1 : Matrix (J × J) (J × J) ℂ) (x,y) (x',y') • (T x' * S y')) :
    ∑ l, Uᴴ l p • R l (x,y) = T x * S y := by
  simpa only [Matrix.one_mul, Matrix.one_apply, Prod.mk.injEq, ite_and, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero] using h

private theorem chart_slices_reindex {V D L : Type} [Fintype V] [Fintype D] [Fintype L]
    (e : D ≃ V) (X Y : Matrix V V ℂ) (u : L → ℂ) (B : L → Matrix V V ℂ)
    (h : ∑ l, u l • B l = X * Y) :
    ∑ l, u l • (B l).submatrix e e = X.submatrix e e * Y.submatrix e e := by
  rw [Matrix.submatrix_mul_equiv, ← h]
  ext a b
  simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply]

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
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "mH" => chartLoopRead d (BA).X.incl
set_option quotPrecheck false in
set_option hygiene false in
local notation "T" => liftDualRead (BA).base
local notation "DW" => strType q [false, true]
local notation "uu" => zeroAlgU M xfer roots conj keep positive d hpc

/-- The action through the dual leg of a lifted loop. -/
def chartDualFactor (h : (BA).L) : Matrix DW DW ℂ :=
  (((∑ x, (mH x)ᵀ * T h x) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))).submatrix doubledEquiv doubledEquiv

/-- The action through the other leg, carried past the dual leg. -/
def chartWireFactor (h : (BA).L) : Matrix DW DW ℂ :=
  (∑ y, T h y ⊗ₖ mH y).submatrix doubledEquiv doubledEquiv

set_option maxHeartbeats 640000 in
/-- The ordinary chart on the mixed product lift is the product of the two leg actions. -/
theorem chart_slices_direct (h k : (BA).L) :
    ∑ l, (uu)ᴴ l (h,k) • chartSlices M xfer roots conj keep positive d hpc l =
    chartDualFactor M xfer roots conj keep positive d hpc h *
      chartWireFactor M xfer roots conj keep positive d hpc k := by
  let A := pairHatAct d true (Z₀).X.incl
  let B := placeSlice (liftPairAct (Z₀).base A)
  have hr (x y : (BA).X.Xo) :
      ∑ l, (uu)ᴴ l (h,k) • liftDualRead (Z₀).base l (x,y) = T h x * T k y := by
    have hr := chart_reads_product hpc (zeroAlgU_spec M xfer roots conj keep positive d hpc)
      (isLiftOf_one_lift (Z₀).base) h k (x,y)
    exact chart_reads_one (liftDualRead (Z₀).base) uu (T h) (T k) (h,k) x y hr
  exact chart_slices_reindex doubledEquiv _ _ (fun l => (uu)ᴴ l (h,k)) B
    (chart_slices_contract mH (T h) (T k) A B (liftDualRead (Z₀).base) _
      (chart_pair_read d (BA).X.incl) (placeSlice_liftPairAct (Z₀).base A) hr)

end SymPlGH.Paper.Section15Steps
