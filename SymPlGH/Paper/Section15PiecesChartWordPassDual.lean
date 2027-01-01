module

public import SymPlGH.Paper.Section15PiecesChartWordStarSeed
public import SymPlGH.Paper.Section15PiecesChartWordPassNatural
public import SymPlGH.Evaluation.Odd.Codes.FrobCommLiteral

/-!
# A left inverse for the transposed passage blocks of the chart word

The Frobenius cup passes the doubled wire. Contracting one side with the
conjugate cup gives the required inverse by the snake equation. On a word,
the inverse blocks of the tail precede the inverse blocks of the head.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Codes (FrobCode FrobPassLaws)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-- Bending the passage of a full code by its cup gives the dual blocks. -/
theorem chartWord_dual_of_code (K : FrobCode) (hK : K.P = 1) {Y : Type} [Fintype Y] [DecidableEq Y]
    (P : Matrix (Y × K.H) (K.H × Y) ℂ) (hp : FrobPassLaws K P) :
    ∃ U : K.H → K.H → Matrix Y Y ℂ, ∀ k j,
      (∑ w, U k w * passageBlock P j w) = if k = j then 1 else 0 := by
  refine ⟨fun k w => ∑ i, star (K.cup k i) • ∑ a, K.cup a w • passageBlock P i a, ?_⟩
  intro k j
  have h := congrArg star (K.sum_cup_mul_star_cup_snake hK k j)
  simp only [star_sum, star_mul', star_star, star_ite, star_one, star_zero] at h
  calc
    _ = ∑ i, star (K.cup k i) • ∑ w : K.H × K.H,
        K.cup w.1 w.2 • (passageBlock P i w.1 * passageBlock P j w.2) := by
      simp only [Matrix.sum_mul, Matrix.smul_mul, Fintype.sum_prod_type, Finset.smul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = (∑ i, star (K.cup k i) * K.cup i j) • (1 : Matrix Y Y ℂ) := by
      simp only [hp.cup_blocks, smul_smul, Finset.sum_smul]
    _ = _ := by rw [h]; split <;> simp

/-- Left inverses for the transposed blocks compose in reverse order. -/
theorem chartWord_dual_cons {Y H W : Type} [Fintype Y] [DecidableEq Y] [Fintype H] [DecidableEq H]
    [Fintype W] [DecidableEq W] (P : Matrix (Y × H) (H × Y) ℂ) (Q : Matrix (Y × W) (W × Y) ℂ)
    (hp : ∃ U : H → H → Matrix Y Y ℂ, ∀ k j, (∑ w, U k w * passageBlock P j w) = if k = j then 1 else 0)
    (hq : ∃ V : W → W → Matrix Y Y ℂ, ∀ k j, (∑ w, V k w * passageBlock Q j w) = if k = j then 1 else 0) :
    ∃ U : (H × W) → (H × W) → Matrix Y Y ℂ, ∀ k j,
      (∑ w, U k w * passageBlock (successiveCablePassage P Q) j w) = if k = j then 1 else 0 := by
  obtain ⟨U, hu⟩ := hp
  obtain ⟨V, hv⟩ := hq
  refine ⟨fun k w => V k.2 w.2 * U k.1 w.1, ?_⟩
  rintro ⟨k,t⟩ ⟨j,s⟩
  calc
    _ = ∑ b, V t b * (∑ a, U k a * passageBlock P j a) * passageBlock Q s b := by
      simp only [Fintype.sum_prod_type, passageBlock_successiveCablePassage, Matrix.mul_sum,
        Matrix.sum_mul, Matrix.mul_assoc]
      exact Finset.sum_comm
    _ = _ := by
      rw [hu]
      by_cases h : k = j <;> simp [h, hv]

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

include lxfer

/-- The single chart bundle passes the doubled wire with dual blocks. -/
theorem chartWord_dual_letter :
    ∃ U : (Z₀).L → (Z₀).L → Matrix DW DW ℂ, ∀ k j,
      (∑ w, U k w * passageBlock PP j w) = if k = j then 1 else 0 := by
  obtain ⟨U, ml, hU, hml⟩ := chartProductLift_exists M xfer roots conj keep positive d hpc
  obtain ⟨fl, hfl⟩ := chartUnitLift_exists M xfer roots conj keep positive d hpc
  have hlaws := chart_pairs_laws d (Z₀).X.iso (chartInclusion_range M xfer roots conj keep positive d hpc)
  exact chartWord_dual_of_code
    (chartLiftCode M xfer roots conj keep positive d hpc hU hml hfl (loopScale d true : ℂ) hlaws)
    rfl PP (chartWord_frob_pass M xfer roots conj keep positive d lxfer hpc hU hml hfl (loopScale d true : ℂ) hlaws)

/-- Every word has a left inverse for the transpose in its bundle indices. -/
theorem chartWord_pass_dual (n : ℕ) :
    ∃ U : (Wd) n → (Wd) n → Matrix DW DW ℂ, ∀ k j,
      (∑ w, U k w * passageBlock (QQ (zw n)) j w) = if k = j then 1 else 0 := by
  induction n with
  | zero =>
    refine ⟨fun _ _ => 1, ?_⟩
    rintro ⟨⟩ ⟨⟩
    change (∑ _ : Unit, (1 : Matrix DW DW ℂ) * 1) = 1
    simp
  | succ n ih =>
    rw [chartWord_pass_succ]
    exact chartWord_dual_cons PP (QQ (zw n))
      (chartWord_dual_letter M xfer roots conj keep positive d lxfer hpc) ih

end SymPlGH.Paper.Section15Steps
