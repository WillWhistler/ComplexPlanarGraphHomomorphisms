module

public import SymPlGH.Paper.Section15PiecesChartUncutSucc

/-!
# Single columns of the uncut action on a string

Fixing the word coordinate of the tail selects one summand in the
one-step action. The sum over first letters then recovers the full
first-letter chart by linearity.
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

open SymPlGH.Evaluation.Odd.Codes
open scoped ComplexOrder

private theorem chart_column_sum {I L W X T : Type} [Fintype L] [DecidableEq L]
    [Fintype W] [DecidableEq W] [Fintype X] [Fintype T] [DecidableEq T]
    (A : (I × L → ℂ) →ₗ[ℂ] Matrix X X ℂ) (K : W → Matrix (X × T) (X × T) ℂ)
    (a : I × L → ℂ) (w : W) :
    (∑ l, ∑ b, (A (fun p => if p.2 = l then (if b = w then a (p.1,l) else 0) else 0) ⊗ₖ
      (1 : Matrix T T ℂ)) * K b) = (A a ⊗ₖ (1 : Matrix T T ℂ)) * K w := by
  have ha : ∑ l, A (fun p => if p.2 = l then a (p.1,l) else 0) = A a := by
    rw [← map_sum]
    refine congrArg A ?_
    funext p
    simp
  calc
    _ = ∑ l, (A (fun p => if p.2 = l then a (p.1,l) else 0) ⊗ₖ (1 : Matrix T T ℂ)) * K w := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_eq_single_of_mem w (Finset.mem_univ _) ?_]
      · simp
      intro b _ hb
      have hz : (fun p : I × L => if p.2 = l then (if b = w then a (p.1,l) else 0) else 0) = 0 := by
        funext p
        simp [hb]
      rw [hz, map_zero, Matrix.zero_kronecker, Matrix.zero_mul]
    _ = _ := by rw [← Matrix.sum_mul, ← sum_kronecker', ha]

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
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)
set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "B₀" => chartSlices M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "DW" => strType q [false, true]

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "U₀" => bundleJointCarrier lxfer Wc Z₀
set_option quotPrecheck false in
set_option hygiene false in
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc


set_option quotPrecheck false in
set_option hygiene false in
local notation "Wd" => fun n => wordL M xfer roots conj keep positive d hpc (zeroWord M xfer roots conj keep positive d hpc n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Tn" => fun n => strType q (doubledWord n)

/-- An arbitrary first-letter chart followed by one passed tail coordinate
is the uncut chart of a vector supported at that coordinate. -/
theorem chart_uncut_column (n : ℕ) (a : Fin k × (Z₀).L → ℂ) (w : (Wd) n) :
    ∃ v : liftL M xfer roots conj keep positive d hpc k (Zw (n + 1)) → ℂ,
      stringChartU M xfer roots conj keep positive d lxfer hpc R (n + 1) v =
        ((liftChart (frobRegAlg R) (frobRefPass R (V₀)) B₀ a ⊗ₖ (1 : Matrix ((Tn) n) ((Tn) n) ℂ)) *
          afterP (R.carrierPass (V₀)) (liftWordPassDW M xfer roots conj keep positive d hpc (Zw n)) w
            (fun j => stringChartU M xfer roots conj keep positive d lxfer hpc R n
              (unitVecW M xfer roots conj keep positive d lxfer hpc R (Zw n) j))).submatrix
          (doubledSplit n) (doubledSplit n) := by
  let v : Fin k × ((Z₀).L × (Wd) n) → ℂ := fun p => if p.2.2 = w then a (p.1,p.2.1) else 0
  refine ⟨v, ?_⟩
  rw [chart_uncut_succ]
  have h := chart_column_sum (I := Fin k) (L := (Z₀).L) (W := (Wd) n) (X := Fin k × DW) (T := (Tn) n)
    (liftChart (frobRegAlg R) (frobRefPass R (V₀)) B₀)
    (fun b => afterP (R.carrierPass (V₀)) (liftWordPassDW M xfer roots conj keep positive d hpc (Zw n)) b
      (fun j => stringChartU M xfer roots conj keep positive d lxfer hpc R n
        (unitVecW M xfer roots conj keep positive d lxfer hpc R (Zw n) j))) a w
  exact congrArg (fun X => X.submatrix (doubledSplit n) (doubledSplit n)) h

end SymPlGH.Paper.Section15Steps
