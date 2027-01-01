module

public import SymPlGH.Paper.Section15PiecesT3_1572ArcRealisable
public import SymPlGH.Paper.Section15PiecesT2_1572TpLiftReal
public import SymPlGH.Paper.Section15NumberingPartialTrace

/-!
# Carrying a realisable map of lifts past a doubled wire

Conjugating the full list extension by the frame passage gives a
realisable extension of the carried map on the restricted numbering.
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

/-! ### Realisable maps of the lifts on strings of doubled wires -/

section Family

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
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc

local notation "DW" => strType q [false, true]

local notation "Ls" => KindCharts.legString (shoreKindCharts M)

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "FW" => frameWC M xfer roots conj keep positive d lxfer hpc hper Cs

set_option quotPrecheck false in
set_option hygiene false in
local notation "LNR" => LiftNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "cF" => Cs.framePass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "HH" => Cs.frameCode.H

/-! #### A realisable map carried past the doubled wire -/

section Carry

variable {T T' : Type} [Fintype T] [DecidableEq T] [Fintype T'] [DecidableEq T']

/-- The adjoint of the inclusion intertwines the full and restricted passages through a doubled wire. -/
theorem carrierPass_iotaH :
    R.carrierPass (V₀) * (R.ιᴴ ⊗ₖ (1 : Matrix DW DW ℂ)) = ((1 : Matrix DW DW ℂ) ⊗ₖ R.ιᴴ) * cF := by
  have hr : cF * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix DW DW ℂ)) = ((1 : Matrix DW DW ℂ) ⊗ₖ (R.ι * R.ιᴴ)) * cF :=
    R.framePass_range V₀
  have hc : R.carrierPass (V₀) = ((1 : Matrix DW DW ℂ) ⊗ₖ R.ιᴴ) * cF * (R.ι ⊗ₖ (1 : Matrix DW DW ℂ)) := rfl
  rw [hc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc, hr,
    ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_assoc, R.iso, Matrix.one_mul]

set_option maxHeartbeats 1050000 in
include conj keep positive in
/-- Carrying a realisable map of lifts past the doubled wire preserves realisability (Lemma 15.75).
A full list extension of `X` passes through the wire by the full frame passage, and its restriction
is `(c^* ⊗ 1)(1 ⊗ X)(c ⊗ 1)`. -/
theorem liftNumberingRealisable_passOver {U : (Fp).Carrier T} {U' : (Fp).Carrier T'}
    {WU : WordChart (FramedCyclicPresentation.localPalette D period) T}
    {WU' : WordChart (FramedCyclicPresentation.localPalette D period) T'} (hW : WU.Realisable WU 1)
    (hW' : WU'.Realisable WU' 1) {X : Matrix (Fin k × T') (Fin k × T) ℂ} (hX : LNR U U' WU WU' X) :
    LNR ((V₀).tensor U) ((V₀).tensor U') ((Ls [false, true]).tensor WU) ((Ls [false, true]).tensor WU')
      ((passOver (R.carrierPass (V₀)) X).submatrix (Equiv.prodAssoc (Fin k) DW T').symm
        (Equiv.prodAssoc (Fin k) DW T).symm) := by
  obtain ⟨F, hFc, hF, ⟨c', hc', hFr⟩, hFl, hFrt⟩ := hX
  have hu : (cF)ᴴ * cF = 1 ∧ cF * (cF)ᴴ = 1 := (V₀).cable_unitary Cs.frameWord
  have hFW := frameWC_wire M xfer roots conj keep positive d lxfer hpc hper Cs
  have hL := legString_wire (M := M) C positive [false, true]
  have hr : cF * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix DW DW ℂ)) = ((1 : Matrix DW DW ℂ) ⊗ₖ (R.ι * R.ιᴴ)) * cF :=
    R.framePass_range V₀
  have hPP : ∀ {U₀ : Type} [Fintype U₀] [DecidableEq U₀],
      carryPast cF ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix U₀ U₀ ℂ)) =
        ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix DW DW ℂ)) ⊗ₖ (1 : Matrix U₀ U₀ ℂ) := fun {U₀} _ _ =>
    carryPast_kron_one hu.1 _ hr
  refine ⟨(carryPast cF F).submatrix (Equiv.prodAssoc HH DW T').symm (Equiv.prodAssoc HH DW T).symm, ?_, ?_,
    ⟨c', hc', ?_⟩, fun x => ?_, fun z => ?_⟩
  · rw [← tpKron_one_reassoc (S := DW) (R.ι * R.ιᴴ), ← tpKron_one_reassoc (S := DW) (R.ι * R.ιᴴ),
      Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← hPP, ← hPP, carryPast_mul hu.2,
      carryPast_mul hu.2, hFc]
  · rw [← tpKron_one_reassoc (S := DW) (R.ι * R.ιᴴ), Matrix.submatrix_mul_equiv, ← hPP, carryPast_mul hu.2, hF,
      ← tpKron_one_reassoc (S := DW) R.ι, ← tpKron_one_reassoc (S := DW) R.ι, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, passOver_eq_carryPast,
      carryPast_intertwine (carrierPass_iotaH M xfer roots conj keep positive d lxfer hpc R)]
  · have hcF : ((FW).tensor (Ls [false, true])).Realisable ((Ls [false, true]).tensor (FW)) cF :=
      framePass_doubled_realisable M xfer roots conj keep positive d lxfer hpc hper
    have h1 := hcF.tensor hW
    have h2 := realisable_reassoc_symm hL hFW hW hL hFW hW' (hL.tensor hFr)
    have h3 := (hcF.adjoint C conj keep).tensor hW'
    have h4 := realisable_reassoc hFW hL hW hFW hL hW' ((h1.comp h2).comp h3)
    refine h4.of_eq ?_
    unfold carryPast
    rw [Matrix.kronecker_smul, Matrix.submatrix_smul, Pi.smul_apply, Pi.smul_apply,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    rfl
  · rw [← tpKron_one_reassoc (S := DW) (leftMulM Cs.fullMul x),
      ← tpKron_one_reassoc (S := DW) (leftMulM Cs.fullMul x),
      Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      carryPast_comm_of_blocks hu (leftMulM Cs.fullMul x) _ _
        (leftThrough_intertwine (H := HH) Cs.fullMul cF (Cs.framePass_fullMul V₀) x)
        (X := F) (fun t => hFl (Pi.single t 1))]
  · rw [listRightThrough_doubled_tensor M xfer roots conj keep positive d lxfer hpc U z,
      listRightThrough_doubled_tensor M xfer roots conj keep positive d lxfer hpc U' z]
    change (carryPast cF _).submatrix _ _ * _ = _ * (carryPast cF _).submatrix _ _
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, carryPast_mul hu.2, carryPast_mul hu.2, hFrt z]

end Carry

end Family

end SymPlGH.Paper.Section15Steps
