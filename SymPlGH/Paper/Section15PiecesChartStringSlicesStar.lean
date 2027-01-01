module

public import SymPlGH.Paper.Section15PiecesChartWordStarSeed
public import SymPlGH.Paper.Section15PiecesChartWordStarStep
public import SymPlGH.Paper.Section15PiecesChartWordStarPass
public import SymPlGH.Paper.Section15PiecesChartWordCross

/-!
# Adjoint coefficients for the action of a word on a string of doubled wires

A single coefficient matrix handles both the adjoints of the slices and
the passage of the adjoint through a doubled wire. Both laws extend by
crossing the remaining word through the first letter.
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

private theorem chartString_star_reindex {W T V : Type} [Fintype W]
    (ρ : W → Matrix T T ℂ) (f : V → T) (S : Matrix W W ℂ)
    (h : ∀ w, (ρ w)ᴴ = ∑ j, S j w • ρ j) (w : W) :
    ((ρ w).submatrix f f)ᴴ = ∑ j, S j w • (ρ j).submatrix f f := by
  rw [Matrix.conjTranspose_submatrix, h]
  ext a b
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
local notation "DW" => strType q [false, true]
local notation "PP" => bundlePassB M xfer roots conj keep positive d Z₀ [false, true]
local notation "QQ" => liftWordPassDW M xfer roots conj keep positive d hpc
local notation "XX" => wordPastZero M xfer roots conj keep positive d hpc
local notation "B₀" => chartSlices M xfer roots conj keep positive d hpc
local notation "ρw" => stringSlices M xfer roots conj keep positive d hpc

include lxfer

/-- At each length the slice adjoint coefficients also intertwine the passage blocks with their adjoints. -/
theorem chart_string_slices_star_pass (n : ℕ) :
    ∃ S : Matrix ((Wd) n) ((Wd) n) ℂ, (∀ w, (ρw n w)ᴴ = ∑ j, S j w • ρw n j) ∧
      ∀ y k, ∑ j, S j k • passageBlock (QQ (zw n)) y j =
        ∑ x, S y x • (passageBlock (QQ (zw n)) x k)ᴴ := by
  induction n with
  | zero =>
    refine ⟨fun _ _ => 1, ?_, ?_⟩
    · intro w
      change (1 : Matrix Unit Unit ℂ)ᴴ = ∑ _ : Unit, (1 : ℂ) • (1 : Matrix Unit Unit ℂ)
      simp
    · intro y k
      change (∑ _ : Unit, (1 : ℂ) • (1 : Matrix DW DW ℂ)) =
        ∑ _ : Unit, (1 : ℂ) • (1 : Matrix DW DW ℂ)ᴴ
      simp
  | succ n ih =>
    obtain ⟨A, hB, hP⟩ := chartWord_star_seed M xfer roots conj keep positive d lxfer hpc
    obtain ⟨S, hρ, hQ⟩ := ih
    refine ⟨chartWordStar (XX n) A S, ?_, ?_⟩
    · exact chartString_star_reindex (wordSlice B₀ (QQ (zw n)) (ρw n))
        (strAppendEquiv [false, true] (doubledWord n)) (chartWordStar (XX n) A S)
        (chartWord_slice_star B₀ (QQ (zw n)) (ρw n) (XX n) A S
          (chartWord_pass_natural M xfer roots conj keep positive d lxfer hpc n) hB hρ hQ)
    · exact chartWord_star_pass PP (QQ (zw n)) (QQ (zw (n + 1))) (XX n) A S (chartWordStar (XX n) A S)
        hP hQ (chartWord_cross M xfer roots conj keep positive d lxfer hpc n)
        (chartWord_pass_cons M xfer roots conj keep positive d hpc n) (fun _ _ => rfl)

/-- The slices of the action on each string span a space closed under adjoints. -/
theorem chart_string_slices_star :
    ∃ Sw : (n : ℕ) → Matrix ((Wd) n) ((Wd) n) ℂ,
      ∀ n w, (ρw n w)ᴴ = ∑ j, Sw n j w • ρw n j := by
  choose Sw hS using chart_string_slices_star_pass M xfer roots conj keep positive d lxfer hpc
  exact ⟨Sw, fun n => (hS n).1⟩

end SymPlGH.Paper.Section15Steps

