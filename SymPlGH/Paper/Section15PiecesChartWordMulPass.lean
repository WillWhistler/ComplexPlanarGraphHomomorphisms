module

public import SymPlGH.Paper.Section15PiecesChartWordCross
public import SymPlGH.Paper.Section15PiecesChartWordMulPassStep
public import SymPlGH.Paper.Section15PiecesChartWordMulSeed

/-!
# Multiplication passes the doubled wire at every word length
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
local notation "MW" => stringMul M xfer roots conj keep positive d hpc

variable (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ)

/-- The recursion for the product uses the crossing of the tail with the new letter. -/
theorem chartWord_mul_succ (n : ℕ) :
    MW μ (n + 1) = wordMul (XX n) μ (MW μ n) :=
  stringMul.eq_2 M xfer roots conj keep positive d hpc μ n

include lxfer in
/-- The single-letter multiplication law in passage blocks extends to the product of
the entire word on the doubled wire. -/
theorem chartWord_mul_pass_all
    (hp : ∀ t b u, (∑ w₁, ∑ u₁, μ t (w₁,u₁) • (passageBlock PP w₁ b * passageBlock PP u₁ u)) =
      ∑ s, μ s (b,u) • passageBlock PP t s) :
    ∀ (n : ℕ) (t b u : (Wd) n),
      (∑ w₁, ∑ u₁, MW μ n t (w₁,u₁) • (passageBlock (QQ (zw n)) w₁ b * passageBlock (QQ (zw n)) u₁ u)) =
        ∑ s, MW μ n s (b,u) • passageBlock (QQ (zw n)) t s := by
  intro n
  induction n with
  | zero =>
    intro t b u
    change (∑ _ : Unit, ∑ _ : Unit, (1 : ℂ) • ((1 : Matrix DW DW ℂ) * 1)) =
      ∑ _ : Unit, (1 : ℂ) • (1 : Matrix DW DW ℂ)
    simp
  | succ n ih =>
    rw [chartWord_mul_succ, chartWord_pass_succ]
    exact chartWord_mul_pass_step PP (QQ (zw n)) (XX n) μ (MW μ n)
      (chartWord_halfBraid M xfer roots conj keep positive d lxfer hpc n) hp ih

end SymPlGH.Paper.Section15Steps
