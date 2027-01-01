module

public import SymPlGH.Paper.Section15PiecesChartWordPassNatural
public import SymPlGH.Evaluation.Frames.CableBraid

/-!
# Cabling the half-braid of the chart bundle with itself
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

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
set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "Wd" => fun n => wordL M xfer roots conj keep positive d hpc (zw n)
local notation "XX" => wordPastZero M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "CC" => bundleCross M xfer roots conj keep positive d Z₀ Z₀

/-- On a nonempty word the first passage block multiplies the tail block on the left. -/
theorem chart_regular_pass_cons (n : ℕ) (l : (Z₀).L) (t : (Wd) n) (m : (Z₀).L) (s : (Wd) n) :
    passageBlock (XX (n + 1)) (l,t) (m,s) =
      passageBlock CC l m * passageBlock (XX n) t s := by
  rw [chartWord_past_succ]
  rfl

variable (h0 : ProbeHalfBraid CC CC CC)
include h0

/-- The half-braid of a word with a single bundle on the chart bundle. -/
theorem chart_regular_halfBraid (n : ℕ) : ProbeHalfBraid (XX n) (XX n) CC := by
  induction n with
  | zero =>
    intro b t a j
    change (∑ i : Unit × (Z₀).L, (if j = i.2 then (1 : ℂ) else 0) •
        ((1 : Matrix (Z₀).L (Z₀).L ℂ) * passageBlock CC i.2 a)) =
      ∑ i : (Z₀).L × Unit, (if i.1 = a then (1 : ℂ) else 0) •
        (passageBlock CC j i.1 * (1 : Matrix (Z₀).L (Z₀).L ℂ))
    simp [Fintype.sum_prod_type, ite_smul]
  | succ n ih =>
    rw [chartWord_past_succ]
    exact SymPlGH.Evaluation.Frames.ProbeHalfBraid.jointPass h0 ih

/-- The cabled Yang–Baxter equation in the summation order for string multiplication. -/
theorem chart_regular_cross (n : ℕ) (j : (Z₀).L) (t b : (Wd) n) (a : (Z₀).L) :
    (∑ i, ∑ k, XX n (j,t) (i,k) • (passageBlock (XX n) i b * passageBlock CC k a)) =
      ∑ s, ∑ l, XX n (l,s) (b,a) • (passageBlock CC j l * passageBlock (XX n) t s) := by
  have h := chart_regular_halfBraid M xfer roots conj keep positive d hpc h0 n b t a j
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  exact h.trans Finset.sum_comm

end SymPlGH.Paper.Section15Steps
