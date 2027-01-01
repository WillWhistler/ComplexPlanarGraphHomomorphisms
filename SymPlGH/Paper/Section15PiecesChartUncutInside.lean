module

public import SymPlGH.Paper.Section15PiecesChartUncutCompress
public import SymPlGH.Paper.Section15PiecesChartUncutZero

/-!
# Lemma 15.75 · Compression by a piece string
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

set_option maxHeartbeats 2000000 in
/-- **The cuts inside the letters are not seen** (Lemma 15.75, *the algebra of a string*): the string cut on both
sides of the action `P̂_T(v)`, made letter by letter with the charts of the cut pieces, is the string cut on both
sides of the uncut action of `v`. -/
theorem chart_string_cut_core (xs : List (Cs.X pieceSort))
    (v : liftL M xfer roots conj keep positive d hpc k (zeroWord M xfer roots conj keep positive d hpc xs.length) → ℂ) :
    pieceString M xfer roots conj keep positive d lxfer hpc R xs *
        stringChartCore M xfer roots conj keep positive d lxfer hpc R xs v *
        pieceString M xfer roots conj keep positive d lxfer hpc R xs =
      pieceString M xfer roots conj keep positive d lxfer hpc R xs *
        stringChartU M xfer roots conj keep positive d lxfer hpc R xs.length v *
        pieceString M xfer roots conj keep positive d lxfer hpc R xs := by
  induction xs with
  | nil =>
    simp only [List.length_nil, chart_uncut_zero]
    rfl
  | cons x xs ih =>
    let S := pieceString M xfer roots conj keep positive d lxfer hpc R xs
    let G := pieceProj M xfer roots conj keep positive d lxfer hpc R x
    let g : Matrix ((Fin k × strType q [false, true]) × (Tn) xs.length)
      ((Fin k × strType q [false, true]) × (Tn) xs.length) ℂ := G ⊗ₖ (1 : Matrix ((Tn) xs.length) ((Tn) xs.length) ℂ)
    let dd := afterDoubled M xfer roots conj keep positive d lxfer hpc R S
    have hSl := chart_pieceString_leftLinear M xfer roots conj keep positive d lxfer hpc R xs
    have hg : g * g = g := by
      unfold g G
      rw [← Matrix.mul_kronecker_mul, pieceProj_idem, Matrix.mul_one]
    have hgd : g * dd = dd * g := chart_afterDoubled_comm M xfer roots conj keep positive d lxfer hpc R G
      (fun w => pieceProj_numRight_comm M xfer roots conj keep positive d lxfer hpc R x w) S (fun z => hSl z)
    have hX : ∀ (a : Fin k → ℂ) (l : (Z₀).L),
        let X := liftChart (frobRegAlg R) (frobRefPass R (V₀)) B₀ (fun p => if p.2 = l then a p.1 else 0)
        (X ⊗ₖ (1 : Matrix ((Tn) xs.length) ((Tn) xs.length) ℂ)) * dd = dd * (X ⊗ₖ 1) ∧
          g * (X ⊗ₖ (1 : Matrix ((Tn) xs.length) ((Tn) xs.length) ℂ)) = (X ⊗ₖ 1) * g ∧
          letterChart M xfer roots conj keep positive d lxfer hpc R x a l ⊗ₖ
            (1 : Matrix ((Tn) xs.length) ((Tn) xs.length) ℂ) = g * (X ⊗ₖ 1) * g := by
      intro a l X
      refine ⟨chart_afterDoubled_comm M xfer roots conj keep positive d lxfer hpc R X
        (fun w => balancedCore_chartCore_comm_numRight M xfer roots conj keep positive d lxfer hpc R (fun p => if p.2 = l then a p.1 else 0) w) S
        (fun z => hSl z), ?_, ?_⟩
      · unfold g G X
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
          pieceProj_comm_liftChart_printed M xfer roots conj keep positive d lxfer hpc R x]
      · unfold g
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]
        rfl
    let c := R.carrierPass (V₀)
    let Pw := liftWordPassDW M xfer roots conj keep positive d hpc
      (zeroWord M xfer roots conj keep positive d hpc xs.length)
    let Kc := fun w'' => stringChartCore M xfer roots conj keep positive d lxfer hpc R xs
      (unitVecW M xfer roots conj keep positive d lxfer hpc R (zeroWord M xfer roots conj keep positive d hpc xs.length) w'')
    let Ku := fun w'' => stringChartU M xfer roots conj keep positive d lxfer hpc R xs.length
      (unitVecW M xfer roots conj keep positive d lxfer hpc R (zeroWord M xfer roots conj keep positive d hpc xs.length) w'')
    have hs := chart_uncut_succ M xfer roots conj keep positive d lxfer hpc R xs.length v
    change stringChartU M xfer roots conj keep positive d lxfer hpc R (x :: xs).length v = _ at hs
    rw [hs]
    exact chart_uncut_compress (H := (Z₀).L) (W := (Wd) xs.length)
      (doubledSplit xs.length) c (R.carrierPass_unitary (V₀)).2 Pw g S
      (fun l w => Lc x (fun i => v (i, (l, w))) l ⊗ₖ (1 : Matrix ((Tn) xs.length) ((Tn) xs.length) ℂ))
      (fun l w => liftChart (frobRegAlg R) (frobRefPass R (V₀)) B₀
        (fun p => if p.2 = l then v (p.1, (l,w)) else 0) ⊗ₖ
        (1 : Matrix ((Tn) xs.length) ((Tn) xs.length) ℂ)) Kc Ku hg hgd
      (fun l w => hX (fun i => v (i, (l,w))) l)
      (fun w => ih (Uw (Zw xs.length) w))

/-- Compression of the uncut chart to the specified string. -/
theorem chart_string_eq_uncut (e : Fin k → ℂ) (xs : List (Cs.X pieceSort))
    (v : liftL M xfer roots conj keep positive d hpc k (zeroWord M xfer roots conj keep positive d hpc xs.length) → ℂ) :
    pieceStringChart M xfer roots conj keep positive d lxfer hpc R e xs v =
      (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((Tn) xs.length) ((Tn) xs.length) ℂ)) *
        (pieceString M xfer roots conj keep positive d lxfer hpc R xs *
          stringChartU M xfer roots conj keep positive d lxfer hpc R xs.length v *
          pieceString M xfer roots conj keep positive d lxfer hpc R xs) := by
  rw [← chart_string_cut_core]
  unfold pieceStringChart
  simp only [Matrix.mul_assoc]


end SymPlGH.Paper.Section15Steps

