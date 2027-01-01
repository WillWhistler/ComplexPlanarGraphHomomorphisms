module

public import SymPlGH.Paper.Section15PiecesChartStringDomainMem
public import SymPlGH.Paper.Section15Lemma1572WholeListPrinted

/-!
# Lemma 15.75 · The domain of a string as a cut of the domain at the unit
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Obj" => LiftObj M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "sL" => chartSingleLift M xfer roots conj keep positive d hpc k

set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc

local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "Br" => zeroAlgU M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "Qp" => zeroAlgSummand M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "CD" => chartDomainProj M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "StP" => stringDomainProj M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "Lf" => wordLeft M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "Rt" => wordRight M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "PairMid" => pairWordMid M xfer roots conj keep positive d lxfer hpc R (BA)
set_option quotPrecheck false in
set_option hygiene false in
local notation "PairUncut" => pairWordLift M xfer roots conj keep positive d lxfer hpc R (BA) (Br) 1 1

private theorem chart_fixed_unit_left (W : List Obj) :
    Lf W (frobRegAlg R).unit = 1 := by
  unfold wordLeft
  rw [leftMulR_unit', Matrix.one_kronecker_one]

private theorem chart_fixed_pair_eq (e : Fin k → ℂ) (i j : Cs.X centreSortJ) :
    (CD e i j).submatrix (sL (Z₀)) (sL (Z₀)) =
      Lf [Z₀] e * PairUncut (Qp i) (Qp j) := by
  have h := cut_pairWordLift_eq M xfer roots conj keep positive d lxfer hpc R (BA) (Br) e
    (show (1 : ℂ) * 1 ≠ 0 by simp) (Qp i) (Qp j)
  rw [one_mul, inv_one, one_smul] at h
  exact h

private theorem chart_fixed_mid_right (i j : Cs.X centreSortJ) (w : Fin k → ℂ) :
    PairMid (Qp i) (Qp j) * Rt [BA, BA] w = Rt [BA, BA] w * PairMid (Qp i) (Qp j) := by
  have hR (a : Cs.X centreSortJ) (z : Fin k → ℂ) :
      (Qp a).submatrix (sL (BA)) (sL (BA)) * Rt [BA] z =
        Rt [BA] z * (Qp a).submatrix (sL (BA)) (sL (BA)) := by
    rw [chartSingle_right, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      zeroAlgSummand_liftRight]
  have hL (z : Fin k → ℂ) :
      (Qp j).submatrix (sL (BA)) (sL (BA)) * Lf [BA] z =
        Lf [BA] z * (Qp j).submatrix (sL (BA)) (sL (BA)) := by
    rw [chartSingle_left, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      zeroAlgSummand_liftLeft]
  unfold pairWordMid
  rw [← liftWordProd_split]
  exact liftWordProd_wordRight M xfer roots conj keep positive d lxfer hpc R (hR i) hL (hR j) w

private theorem chart_fixed_juxt_right (B : Obj) (U : Matrix (B.L × B.L) (B.juxt B).L ℂ)
    (hU : IsProductLift B.base B.base (B.juxt B).base
      (1 : Matrix (B.X.Xo × B.X.Xo) (B.X.Xo × B.X.Xo) ℂ) U)
    (X Y : Matrix (Fin k × B.L) (Fin k × B.L) ℂ) (w : Fin k → ℂ)
    (hmid : pairWordMid M xfer roots conj keep positive d lxfer hpc R B X Y * Rt [B, B] w =
      Rt [B, B] w * pairWordMid M xfer roots conj keep positive d lxfer hpc R B X Y) :
    pairWordLift M xfer roots conj keep positive d lxfer hpc R B U 1 1 X Y * Rt [B.juxt B] w =
      Rt [B.juxt B] w * pairWordLift M xfer roots conj keep positive d lxfer hpc R B U 1 1 X Y := by
  have h :
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ juxtWordMap M xfer roots conj keep positive d hpc B B U) *
        Rt [B.juxt B] w = Rt [B, B] w *
          ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ juxtWordMap M xfer roots conj keep positive d hpc B B U) :=
    one_kron_hom_numberedRightAct M xfer roots conj keep positive d lxfer hpc R
      (juxtWordMap_carrierHom M xfer roots conj keep positive d lxfer hpc B B hU) w
  have ha :
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ juxtWordMapAdj M xfer roots conj keep positive d hpc B B U) *
        Rt [B, B] w = Rt [B.juxt B] w *
          ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ juxtWordMapAdj M xfer roots conj keep positive d hpc B B U) :=
    one_kron_hom_numberedRightAct M xfer roots conj keep positive d lxfer hpc R
      (juxtWordMapAdj_carrierHom M xfer roots conj keep positive d lxfer hpc B B hU) w
  unfold pairWordLift
  rw [one_smul, one_smul, Matrix.mul_assoc, h, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (pairWordMid M xfer roots conj keep positive d lxfer hpc R B X Y), hmid,
    ← Matrix.mul_assoc, ha]
  simp only [Matrix.mul_assoc]

private theorem chart_fixed_pair_right (i j : Cs.X centreSortJ) (w : Fin k → ℂ) :
    PairUncut (Qp i) (Qp j) * Rt [Z₀] w = Rt [Z₀] w * PairUncut (Qp i) (Qp j) :=
  chart_fixed_juxt_right M xfer roots conj keep positive d lxfer hpc R (BA) (Br)
    (zeroAlgU_spec M xfer roots conj keep positive d hpc) (Qp i) (Qp j) w
    (chart_fixed_mid_right M xfer roots conj keep positive d lxfer hpc R i j w)

/-- Restricting the two summands of a letter to a numbered cut
amounts to left multiplication on the lift of the uncut letter. -/
theorem chart_domain_unit_cut (e : Fin k → ℂ) (i j : Cs.X centreSortJ) :
    (CD e i j).submatrix (sL (Z₀)) (sL (Z₀)) =
      Lf [Z₀] e * (CD (frobRegAlg R).unit i j).submatrix (sL (Z₀)) (sL (Z₀)) := by
  rw [chart_fixed_pair_eq, chart_fixed_pair_eq, chart_fixed_unit_left, Matrix.one_mul]

/-- The cut on every letter of the balanced product is a single left cut on the entire word. -/
theorem chart_string_domain_unit_cut (O : OuterOpening (shoreFamily M)) {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hC : InNumberedC M xfer roots conj keep positive d lxfer Wc R O e)
    (n : ℕ) (p : Fin n → Cs.X centreSortJ × Cs.X centreSortJ) :
    StP e n p = Lf (zw n) e * StP (frobRegAlg R).unit n p := by
  induction n with
  | zero =>
    rw [stringDomainProj, stringDomainProj, chart_fixed_unit_left, Matrix.mul_one]
    rfl
  | succ n ih =>
    rw [stringDomainProj, stringDomainProj, chart_fixed_pair_eq, chart_fixed_pair_eq,
      chart_fixed_unit_left, Matrix.one_mul, ih]
    exact liftWordProd_cut M xfer roots conj keep positive d lxfer hpc R hc.2.1 hc.1
      (chart_word_agree_of_inNumberedC M xfer roots conj keep positive d lxfer hpc R O hC)
      (chart_fixed_pair_right M xfer roots conj keep positive d lxfer hpc R (p 0).1 (p 0).2)

end SymPlGH.Paper.Section15Steps
