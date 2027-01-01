module

public import SymPlGH.Paper.Section15PiecesChartWordMulSeed
public import SymPlGH.Paper.Section15PiecesChartWordMulPass
public import SymPlGH.Paper.Section15PiecesChartWordPassNatural
public import SymPlGH.Paper.Section15PiecesT2_1572StringChartWord

/-!
# Multiplication of the slices on a string of doubled wires

The product of any two slices is given by the lifted multiplication on
each letter, using the crossing of the remaining word with the next letter.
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

private theorem chartString_mul_reindex {W T V : Type} [Fintype W] [Fintype T] [Fintype V]
    (ρ : W → Matrix T T ℂ) (f : V ≃ T) (μ : Matrix W (W × W) ℂ)
    (h : ∀ a b, ρ a * ρ b = ∑ j, μ j (a,b) • ρ j) (a b : W) :
    (ρ a).submatrix f f * (ρ b).submatrix f f = ∑ j, μ j (a,b) • (ρ j).submatrix f f := by
  rw [Matrix.submatrix_mul_equiv, h]
  ext i j
  simp only [Matrix.sum_apply, Matrix.submatrix_apply, Matrix.smul_apply]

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
local notation "QQ" => liftWordPassDW M xfer roots conj keep positive d hpc
local notation "XX" => wordPastZero M xfer roots conj keep positive d hpc
local notation "B₀" => chartSlices M xfer roots conj keep positive d hpc
local notation "ρw" => stringSlices M xfer roots conj keep positive d hpc
local notation "μw" => stringMul M xfer roots conj keep positive d hpc

include lxfer

/-- Multiplication of slices at every length follows from the single-letter
action law and compatibility of word multiplication with the passage. -/
theorem chart_string_slices_mul_of_pass (μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ)
    (hB : ∀ a b, B₀ a * B₀ b = ∑ j, μ j (a,b) • B₀ j)
    (hp : ∀ (n : ℕ) (t b u : (Wd) n), ∑ w₁, ∑ u₁, μw μ n t (w₁,u₁) •
      (passageBlock (QQ (zw n)) w₁ b * passageBlock (QQ (zw n)) u₁ u) =
        ∑ s, μw μ n s (b,u) • passageBlock (QQ (zw n)) t s) :
    ∀ n a b, ρw n a * ρw n b = ∑ j, μw μ n j (a,b) • ρw n j := by
  intro n
  induction n with
  | zero =>
    intro a b
    change (1 : Matrix Unit Unit ℂ) * (1 : Matrix Unit Unit ℂ) = ∑ _ : Unit, (1 : ℂ) • (1 : Matrix Unit Unit ℂ)
    simp
  | succ n ih =>
    exact chartString_mul_reindex (wordSlice B₀ (QQ (zw n)) (ρw n))
      (strAppendEquiv [false, true] (doubledWord n)) (wordMul (XX n) μ (μw μ n))
      (wordSlice_mul B₀ (QQ (zw n)) (ρw n) (XX n) μ (μw μ n) hB ih
        (chartWord_pass_natural M xfer roots conj keep positive d lxfer hpc n) (hp n))

/-- A single lifted product acts on the chart slices and induces the
multiplication of the string slices at every length. -/
theorem chart_string_slices_mul :
    ∃ μ : Matrix (Z₀).L ((Z₀).L × (Z₀).L) ℂ,
      (∀ a b, B₀ a * B₀ b = ∑ j, μ j (a,b) • B₀ j) ∧
      ∀ n a b, ρw n a * ρw n b = ∑ j, μw μ n j (a,b) • ρw n j := by
  obtain ⟨μ, hB, hp⟩ := chartWord_mul_seed M xfer roots conj keep positive d lxfer hpc
  exact ⟨μ, hB, chart_string_slices_mul_of_pass M xfer roots conj keep positive d lxfer hpc μ hB
    (chartWord_mul_pass_all M xfer roots conj keep positive d lxfer hpc μ hp)⟩

end SymPlGH.Paper.Section15Steps
