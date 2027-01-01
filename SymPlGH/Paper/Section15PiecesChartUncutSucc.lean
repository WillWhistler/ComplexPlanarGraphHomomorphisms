module

public import SymPlGH.Paper.Section15PiecesChartUncutRegroup
public import SymPlGH.Paper.Section15PiecesT2_1572StringChartCut

/-!
# Lemma 15.75 · One step of the uncut action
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
local notation "Su" =>  stringUnitVec M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lc" => letterChart M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Pr" => pieceProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Sc" => stringChartCore M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ps" => pieceString M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Uw" => unitVecW M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Pa" => passBlockDW M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ap" => afterPassDW M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Tn" => fun n => strType q (doubledWord n)

/-- The uncut chart of the first letter on `v(·, l, w′) ⊗ e_l`. -/
theorem chart_uncut_letter (n : ℕ)
    (v : liftL M xfer roots conj keep positive d hpc k (zeroWord M xfer roots conj keep positive d hpc (n + 1)) → ℂ)
    (l : (Z₀).L) (w' : (Wd) n) :
    liftChart (frobRegAlg R) (frobRefPass R (V₀)) B₀ (fun p => if p.2 = l then v (p.1, (l, w')) else 0) =
      ∑ i, v (i, (l, w')) • ((leftMulR (frobRegAlg R) (Pi.single i 1) ⊗ₖ
        (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) * passedSlice (frobRefPass R (V₀)) (B₀ l)) := by
  rw [liftChart, LinearMap.comp_apply, balancedCore_chartSliceSum (frobRegAlg R) (frobRegAlg_assoc R)
    (frobRegAlg_mul_unit R) _ (passLeft_of_passMul _ _ (frobRefPass_productLaw R _)) (frobRefPass_unit R _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (by simp)]
  simp only [ite_true]

set_option maxHeartbeats 1000000 in
/-- **The uncut action on the string, letter by letter** (Lemma 15.75, *the algebra of a string*): the uncut chart
of the first letter on the vector `v(·, l, w′) ⊗ e_l`, followed by the coordinate `w′` of the rest of the word
passed through the first doubled wire and acting by the uncut action on the rest of the string. -/
theorem chart_uncut_succ (n : ℕ)
    (v : liftL M xfer roots conj keep positive d hpc k (zeroWord M xfer roots conj keep positive d hpc (n + 1)) → ℂ) :
    stringChartU M xfer roots conj keep positive d lxfer hpc R (n + 1) v =
      (∑ l, ∑ w', (liftChart (frobRegAlg R) (frobRefPass R (V₀)) B₀
            (fun p => if p.2 = l then v (p.1, (l, w')) else 0) ⊗ₖ (1 : Matrix ((Tn) n) ((Tn) n) ℂ)) *
          afterP (R.carrierPass (V₀)) (liftWordPassDW M xfer roots conj keep positive d hpc
            (zeroWord M xfer roots conj keep positive d hpc n)) w'
            (fun w'' => stringChartU M xfer roots conj keep positive d lxfer hpc R n
              (unitVecW M xfer roots conj keep positive d lxfer hpc R (zeroWord M xfer roots conj keep positive d hpc n)
                w''))).submatrix (doubledSplit n) (doubledSplit n) := by
  have hK : (fun w'' => stringChartU M xfer roots conj keep positive d lxfer hpc R n
      (unitVecW M xfer roots conj keep positive d lxfer hpc R (zeroWord M xfer roots conj keep positive d hpc n) w'')) =
      fun w'' => passedSlice (stringNumPass M xfer roots conj keep positive d lxfer hpc R n)
        (stringSlices M xfer roots conj keep positive d hpc n w'') :=
    funext (stringChartU_unitVecW M xfer roots conj keep positive d lxfer hpc R n)

  rw [hK, stringChartU_expand]
  exact chart_uncut_rearrange (I := Fin k) (H := (Z₀).L) (W := (Wd) n)
    (X := Fin k × DW) (T := (Tn) n) (Z := Fin k × (Tn) (n+1)) (doubledSplit n) v
    (fun i => leftMulR (frobRegAlg R) (Pi.single i 1) ⊗ₖ (1 : Matrix DW DW ℂ))
    (fun l => passedSlice (frobRefPass R (V₀)) (B₀ l))
    (fun w => afterP (R.carrierPass (V₀)) (liftWordPassDW M xfer roots conj keep positive d hpc (Zw n)) w
      (fun w' => passedSlice (stringNumPass M xfer roots conj keep positive d lxfer hpc R n)
        (stringSlices M xfer roots conj keep positive d hpc n w')))
    (fun l w => liftChart (frobRegAlg R) (frobRefPass R (V₀)) B₀
      (fun p => if p.2 = l then v (p.1, (l, w)) else 0))
    (fun i => leftMulR (frobRegAlg R) (Pi.single i 1) ⊗ₖ (1 : Matrix ((Tn) (n+1)) ((Tn) (n+1)) ℂ))
    (fun h => passedSlice (stringNumPass M xfer roots conj keep positive d lxfer hpc R (n+1))
        (stringSlices M xfer roots conj keep positive d hpc (n+1) h))
    (fun i => kron_one_succ (q := q) n (leftMulR (frobRegAlg R) (Pi.single i 1)))
    (passedSlice_stringSlices_succ M xfer roots conj keep positive d lxfer hpc R n)
    (chart_uncut_letter M xfer roots conj keep positive d lxfer hpc R n v)

end SymPlGH.Paper.Section15Steps

