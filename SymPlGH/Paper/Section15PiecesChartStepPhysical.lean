module

public import SymPlGH.Paper.Section15PiecesChartStepDefs
public import SymPlGH.Paper.Section15PiecesChartStringIso
public import SymPlGH.Paper.Section15PiecesChartGramFrame

/-!
# Lemma 15.75 · The physical Gram of a string chart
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

private theorem chart_gram_two_cuts {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ}
    {C : F.Coords} {k : ℕ} (R : C.FrameResolution k)
    {Y : Type} [Fintype Y] [DecidableEq Y] (V : F.Carrier Y)
    {H : Type} [Fintype H] [DecidableEq H] (B : H → Matrix Y Y ℂ)
    (E S : Matrix (Fin k × Y) (Fin k × Y) ℂ)
    (hEr : RightLin (frobRegAlg R) (frobRefPass R V) (frobRefPass R V) E)
    (hSr : RightLin (frobRegAlg R) (frobRefPass R V) (frobRefPass R V) S)
    (hiE : E * E = E) (hiS : S * S = S) (haE : Eᴴ = E) (haS : Sᴴ = S)
    (hSE : S * E = E * S)
    (hEU : ∀ v, E * liftChart (frobRegAlg R) (frobRefPass R V) B v =
      liftChart (frobRegAlg R) (frobRefPass R V) B v * E)
    (hSU : ∀ v, S * liftChart (frobRegAlg R) (frobRefPass R V) B v =
      liftChart (frobRegAlg R) (frobRefPass R V) B v * S)
    (ch : (Fin k × H → ℂ) → Matrix (Fin k × Y) (Fin k × Y) ℂ)
    (hch : ∀ v, ch v = E * (S * liftChart (frobRegAlg R) (frobRefPass R V) B v * S))
    (a b : Fin k × H) :
    Matrix.trace ((ch (Pi.single a 1))ᴴ * ch (Pi.single b 1)) =
      chartClosedGram (chartSliceArray B) (E * S) a b := by
  have hid : E * S * (E * S) = E * S := by
    rw [Matrix.mul_assoc E S, ← Matrix.mul_assoc S E S, hSE, Matrix.mul_assoc E S S, hiS,
      ← Matrix.mul_assoc, hiE]
  have hadj : (E * S)ᴴ = E * S := by
    rw [Matrix.conjTranspose_mul, haS, haE, hSE]
  have hcomm (v) : E * S * liftChart (frobRegAlg R) (frobRefPass R V) B v =
      liftChart (frobRegAlg R) (frobRefPass R V) B v * (E * S) := by
    rw [Matrix.mul_assoc, hSU v, ← Matrix.mul_assoc, hEU v, Matrix.mul_assoc]
  have hbal (v) : ch v = balancedChart (frobRegAlg R) (frobRefPass R V) B (E * S) v := by
    change ch v = E * S * liftChart (frobRegAlg R) (frobRefPass R V) B v * (E * S)
    rw [Matrix.mul_assoc, ← hcomm v, ← Matrix.mul_assoc, hid, hch,
      Matrix.mul_assoc S, ← hSU v, ← Matrix.mul_assoc S S, hiS, Matrix.mul_assoc]
  rw [hbal, hbal]
  exact chart_gram_basis (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R)
    (chart_trace_leftMul R) (frobRefPass R V) rfl (frobRefPass_unit R V)
    (chart_right_star R V) (chartSliceArray B) (E * S) (hEr.mul hSr) hid hadj hcomm a b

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
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "U₀" => bundleJointCarrier lxfer Wc Z₀

variable {Cs : (jointFamily lxfer Wc).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "PS" => pieceString M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "Ch" => pieceStringChart M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "Sl" => stringSlices M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "SC" => stringCarrier M xfer roots conj keep positive d lxfer hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "Tn" => fun n => strType q (doubledWord n)

/-- The physical chart on a string is linear in the entire coefficient vector. -/
def pieceStringChartLinear (e : Fin k → ℂ) (xs : List (Cs.X pieceSort)) :
    (LL k (zw xs.length) → ℂ) →ₗ[ℂ]
      Matrix (Fin k × (Tn) xs.length) (Fin k × (Tn) xs.length) ℂ where
  toFun := Ch e xs
  map_add' v w := by
    rw [chart_string_eq_uncut, chart_string_eq_uncut, chart_string_eq_uncut, map_add,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_add]
  map_smul' r v := by
    rw [chart_string_eq_uncut, chart_string_eq_uncut, map_smul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, RingHom.id_apply]

theorem pieceStringChartLinear_apply (e : Fin k → ℂ) (xs : List (Cs.X pieceSort))
    (v : LL k (zw xs.length) → ℂ) :
    pieceStringChartLinear M xfer roots conj keep positive d lxfer hpc R e xs v = Ch e xs v := rfl

set_option maxHeartbeats 1200000 in
/-- The physical trace pairing on basis elements is the closure of the string slices
against the joint projection for the numbered cut and the selected pieces. -/
theorem chart_string_gram_basis {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (he : leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (Z₀).L (Z₀).L ℂ) =
      SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R (U₀)) e)
    (xs : List (Cs.X pieceSort)) (a b : LL k (zw xs.length)) :
    Matrix.trace ((Ch e xs (Pi.single a 1))ᴴ * Ch e xs (Pi.single b 1)) =
      chartClosedGram (chartSliceArray (Sl xs.length))
        ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((Tn) xs.length) ((Tn) xs.length) ℂ)) * PS xs) a b := by
  refine chart_gram_two_cuts R (SC xs.length) (Sl xs.length)
    (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((Tn) xs.length) ((Tn) xs.length) ℂ)) (PS xs) ?_ ?_
    (chart_string_cut_idem M xfer roots conj keep positive d lxfer hpc R hc xs)
    (chart_pieceString_idem M xfer roots conj keep positive d lxfer hpc R xs)
    (chart_string_cut_herm M xfer roots conj keep positive d lxfer hpc R hc xs)
    (chart_string_piece_herm M xfer roots conj keep positive d lxfer hpc R xs)
    (chart_pieceString_leftLinear M xfer roots conj keep positive d lxfer hpc R xs e)
    (chart_uncut_comm_e M xfer roots conj keep positive d lxfer hpc R hc he xs.length)
    (chart_uncut_piece_comm M xfer roots conj keep positive d lxfer hpc R xs)
    (Ch e xs) (chart_string_eq_uncut M xfer roots conj keep positive d lxfer hpc R e xs) a b
  · intro z
    exact SymPlGH.Evaluation.Odd.Record.leftMul_comm_rightAct (frobRegAlg R) (frobRegAlg_assoc R)
      (frobRefPass R (SC xs.length)) (passLeft_of_passMul _ _
        (frobRefPass_productLaw R (SC xs.length))) e z
  · intro z
    have h := chart_pieceString_right M xfer roots conj keep positive d lxfer hpc R xs z
    rw [chart_numRightString_pass] at h
    exact h

end SymPlGH.Paper.Section15Steps
