module

public import SymPlGH.Paper.Section15PiecesChartWordPassNatural
public import SymPlGH.Paper.Section15StepsBundlesPairF2
public import SymPlGH.Evaluation.Frames.CableBraid

/-!
# The crossing of a word of chart bundles through one chart bundle

The crossing satisfies the half-braid on the doubled wire. The recursive
crossing and the recursive passage both cable a new letter on the left.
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
  (lxfer : LocalToFine D period M.X hl hr)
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
local notation "DW" => strType q [false, true]
local notation "PP" => bundlePassB M xfer roots conj keep positive d Z₀ [false, true]
local notation "QQ" => liftWordPassDW M xfer roots conj keep positive d hpc
local notation "XX" => wordPastZero M xfer roots conj keep positive d hpc
local notation "CC" => bundleCross M xfer roots conj keep positive d Z₀ Z₀

/-- On a nonempty word the first passage block multiplies the tail block on the left. -/
theorem chartWord_pass_cons (n : ℕ) (l : (Z₀).L) (t : (Wd) n) (m : (Z₀).L) (s : (Wd) n) :
    passageBlock (QQ (zw (n + 1))) (l,t) (m,s) =
      passageBlock PP l m * passageBlock (QQ (zw n)) t s := by
  rw [chartWord_pass_succ]
  rfl

include lxfer

/-- The half-braid of a word with a single bundle on the doubled wire. -/
theorem chartWord_halfBraid (n : ℕ) : ProbeHalfBraid (XX n) (QQ (zw n)) PP := by
  induction n with
  | zero =>
    intro b t a j
    change (∑ i : Unit × (Z₀).L, (if j = i.2 then (1 : ℂ) else 0) •
        ((1 : Matrix DW DW ℂ) * passageBlock PP i.2 a)) =
      ∑ i : (Z₀).L × Unit, (if i.1 = a then (1 : ℂ) else 0) •
        (passageBlock PP j i.1 * (1 : Matrix DW DW ℂ))
    simp [Fintype.sum_prod_type, ite_smul]
  | succ n ih =>
    have h₁ : ProbeHalfBraid CC PP PP :=
      (probeHalfBraid_iff_matrices _ _ _).2
        (bundle_yb M xfer roots conj keep positive d Z₀ Z₀ lxfer [false, true]).symm
    rw [chartWord_pass_succ, chartWord_past_succ]
    exact SymPlGH.Evaluation.Frames.ProbeHalfBraid.jointPass h₁ ih

/-- The cabled Yang–Baxter equation in the summation order for string multiplication. -/
theorem chartWord_cross (n : ℕ) (j : (Z₀).L) (t b : (Wd) n) (a : (Z₀).L) :
    (∑ i, ∑ k, XX n (j,t) (i,k) • (passageBlock (QQ (zw n)) i b * passageBlock PP k a)) =
      ∑ s, ∑ l, XX n (l,s) (b,a) • (passageBlock PP j l * passageBlock (QQ (zw n)) t s) := by
  have h := chartWord_halfBraid M xfer roots conj keep positive d lxfer hpc n b t a j
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  exact h.trans Finset.sum_comm

end SymPlGH.Paper.Section15Steps
