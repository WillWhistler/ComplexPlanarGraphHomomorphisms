module

public import SymPlGH.Paper.Section15PiecesT3_1572InsComm
public import SymPlGH.Paper.Section15PiecesT3_1572Targets
public import SymPlGH.Paper.Section15PiecesChartUncutLaws

/-!
# Lemma 15.76 ((T3) insertion) at the family of Lemma 15.67(a): the chart of `ι x` times the placed projection

* `insertProduct_holds`: **for a string `T₁ T_I T₂` of pieces from a cut `e`, the chart of `ι x` (the unit of `𝖠₀`
  on `T_I`) followed by `1_{T₁} ⊗ E ⊗ 1_{T₂}`, `E = ch_ẽ(z)` passed by the word of `T₂`, is the chart of
  `(1 ⊗ x′ ⊗ 1) x`**, for the vector `x′` of `T_I` at `e` whose placement in the gap has the chart
  `(L_e ⊗ 1) T (1 ⊗ E ⊗ 1)` ((T2e) carried along `T₁`).

The uncut action of `ι x` is `∑_d X_d A_d` and that of `(1 ⊗ x′ ⊗ 1) x` is `∑_d X_d Ŷ A_d`, `Ŷ` the uncut action of the
placement of `x′`; the factors `A_d` (the coordinates of `T₂`) commute with `1 ⊗ E ⊗ 1` by (15.arcpass), and the
placement of `x′` is read through the cut.

Paper: Lemma 15.76, the proof.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc


variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "cP" => R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "SC" => stringChartCore M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LC" => letterChart M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "UC" => stringChartU M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "B₀" => chartSlices M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Sl" => stringSlices M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "PBw" => passBlockDW M xfer roots conj keep positive d hpc


set_option quotPrecheck false in
set_option hygiene false in
local notation "Tn" => fun (n : ℕ) => strType q (doubledWord n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "W3" => wsplit3 M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Su" => stringUnitVec M xfer roots conj keep positive d hpc u

set_option quotPrecheck false in
set_option hygiene false in
local notation "PS" => pieceString M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "CH" => pieceStringChart M xfer roots conj keep positive d lxfer hpc R

omit [NeZero period] [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
/-- **The step of the chain**: in a ring, `L X A P Q = L X (Y A) P` when `L` commutes with `X`, `P` with `A`, `A`
with `Q`, and `L P Q = L Y P`. -/
theorem chain_step {Rg : Type} [Ring Rg] {L X A P Q Y : Rg} (hLX : L * X = X * L) (hPA : P * A = A * P)
    (hAQ : A * Q = Q * A) (hT : L * P * Q = L * Y * P) :
    L * X * A * P * Q = L * X * (Y * A) * P := by
  calc L * X * A * P * Q = X * L * (A * P) * Q := by rw [hLX]; simp only [mul_assoc]
    _ = X * (L * P) * (A * Q) := by rw [← hPA]; simp only [mul_assoc]
    _ = X * (L * P * Q) * A := by rw [hAQ]; simp only [mul_assoc]
    _ = X * (L * Y * P) * A := by rw [hT]
    _ = L * X * Y * (P * A) := by simp only [mul_assoc]; rw [← mul_assoc X L, ← hLX]; simp only [mul_assoc]
    _ = L * X * (Y * A) * P := by rw [hPA]; simp only [mul_assoc]

variable {u : (Z₀).L → ℂ}

/-- The coordinate `d` of `T₂` with the unit on `T₁ T_I` is the uncut action of a vector with the unit of `𝒩`. -/
theorem unitHeadOp_eq_chartPure {ι : Type} (T₁ TI T₂ : List ι) (dd : WL (zw T₂.length)) :
    unitHeadOp M xfer roots conj keep positive d lxfer hpc R u T₁ TI T₂ dd =
      UC (T₁ ++ (TI ++ T₂)).length (chartPure (frobRegAlg R).unit fun V =>
        if ((W3 T₁ TI T₂).symm V).2 = dd then Su T₁.length ((W3 T₁ TI T₂).symm V).1.1 *
          Su TI.length ((W3 T₁ TI T₂).symm V).1.2 else 0) := by
  rw [stringChartU_chartPure_unit]
  unfold unitHeadOp unitHeadSlice
  congr 1
  rw [sum_wsplit3]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  simp only [Equiv.symm_apply_apply, ite_smul, zero_smul]
  rw [Finset.sum_ite_eq']
  simp

/-- **Lemma 15.76, the product with the placed projection**: the chart at `e` of `ι x` followed by
`1_{T₁} ⊗ E ⊗ 1_{T₂}`, `E = ch_ẽ(z)`, is the chart at `e` of `(1 ⊗ x′ ⊗ 1) x`, for the unit `u` of `𝖠₀` passing
`Vᵛ V`, a cut `e` acting equally on the two sides of the lift of `𝖠₀`, the vector `x′` of `T_I` whose placement in
the gap has the chart `(L_e ⊗ 1) T (1 ⊗ E ⊗ 1)`, and `E` passed by the word of `T₂`. -/
theorem insertProduct_holds : InsertProductTarget M xfer roots conj keep positive d lxfer hpc R (u := u) := by
  intro hu hB e et hce hee hcet T₁ TI T₂ hcut x z x' hT hEL hE
  have hT' : (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((Tn) (T₁ ++ (TI ++ T₂)).length) ((Tn) (T₁ ++ (TI ++ T₂)).length) ℂ)) *
        PS (T₁ ++ (TI ++ T₂)) * placeBetween (cP) T₁ TI TI T₂ (CH et TI z) =
      (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((Tn) (T₁ ++ (TI ++ T₂)).length) ((Tn) (T₁ ++ (TI ++ T₂)).length) ℂ)) *
        UC (T₁ ++ (TI ++ T₂)).length (insVec M xfer roots conj keep positive d lxfer hpc R T₁ TI T₂
          (chartPure (frobRegAlg R).unit (Su (T₁ ++ T₂).length)) x') * PS (T₁ ++ (TI ++ T₂)) :=
    hT.symm.trans (chart_eq_cut_uncut_pieces M xfer roots conj keep positive d lxfer hpc R e _ _)
  have hLU := chart_uncut_comm_e M xfer roots conj keep positive d lxfer hpc R hce hee (T₁ ++ (TI ++ T₂)).length
  have hPU := chart_uncut_piece_comm M xfer roots conj keep positive d lxfer hpc R (T₁ ++ (TI ++ T₂))
  have hD2 := stringChartU_insVec_split M xfer roots conj keep positive d lxfer hpc R hu hB T₁ TI T₂ x x'
  simp only [insGapOp_factor M xfer roots conj keep positive d lxfer hpc R hu hB,
    ← stringChartU_insVec_unit M xfer roots conj keep positive d lxfer hpc R hu hB] at hD2
  rw [chart_eq_cut_uncut_pieces M xfer roots conj keep positive d lxfer hpc R e (T₁ ++ (TI ++ T₂))
      (insUnit M xfer roots conj keep positive d hpc u T₁ TI T₂ x),
    chart_eq_cut_uncut_pieces M xfer roots conj keep positive d lxfer hpc R e (T₁ ++ (TI ++ T₂))
      (insVec M xfer roots conj keep positive d lxfer hpc R T₁ TI T₂ x x'),
    stringChartU_insUnit_split M xfer roots conj keep positive d lxfer hpc R hu hB, hD2]
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun dd _ => ?_
  have hPA : PS (T₁ ++ (TI ++ T₂)) * unitHeadOp M xfer roots conj keep positive d lxfer hpc R u T₁ TI T₂ dd =
      unitHeadOp M xfer roots conj keep positive d lxfer hpc R u T₁ TI T₂ dd * PS (T₁ ++ (TI ++ T₂)) := by
    rw [unitHeadOp_eq_chartPure]
    exact hPU _
  have hAQ := unitHeadOp_comm_placeBetween M xfer roots conj keep positive d lxfer hpc R hu hB T₁ TI T₂ (CH et TI z)
    hE dd
  rw [← Matrix.mul_assoc _ (UC (T₁ ++ (TI ++ T₂)).length _), ← Matrix.mul_assoc]
  exact chain_step (hLU _) hPA hAQ hT'

end SymPlGH.Paper.Section15Steps
