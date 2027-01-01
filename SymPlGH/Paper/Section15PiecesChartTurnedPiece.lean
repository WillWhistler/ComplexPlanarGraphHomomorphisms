module

public import SymPlGH.Paper.Section15PiecesChartTurnedAfter
public import SymPlGH.Paper.Section15PiecesChartTurnedBlocks
public import SymPlGH.Paper.Section15PiecesChartTurnedEntry
public import SymPlGH.Paper.Section15PiecesChartTurnedPass
public import SymPlGH.Paper.Section15PiecesChartStringPassPiece
public import SymPlGH.Paper.Section15PiecesChartUncutInside
public import SymPlGH.Paper.Section15PiecesChartStringNatural

/-!
# Lemma 15.75 · The passed tail preserves the first piece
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


set_option quotPrecheck false in
set_option hygiene false in
local notation "SU" => stringChartU M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Qs" => wordNumPass M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Cw" => liftWordCarrier M xfer roots conj keep positive d lxfer hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Pd" => liftWordPassDW M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Cs₀" => stringCarrier M xfer roots conj keep positive d lxfer hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Sr" => stringSlices M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ss" => stringNumPass M xfer roots conj keep positive d lxfer hpc R

set_option maxHeartbeats 1300000 in
/-- At the wire of a piece, the passed tail of the uncut chart preserves the piece.
The coefficients obtained by turning the piece through the numbering and the coefficients
of the passed word give the two inverse exchanges. -/
theorem chart_piece_tail_comm (x : Cs.X pieceSort) (n : ℕ) (w : (Wd) n) :
    (Pr x ⊗ₖ (1 : Matrix ((Tn) n) ((Tn) n) ℂ)) *
        afterP (R.carrierPass (V₀)) (Pd (Zw n)) w (fun j => SU n (Uw (Zw n) j)) =
      afterP (R.carrierPass (V₀)) (Pd (Zw n)) w (fun j => SU n (Uw (Zw n) j)) *
        (Pr x ⊗ₖ (1 : Matrix ((Tn) n) ((Tn) n) ℂ)) := by
  have hhom := carrierPass_mul_of_hom R
    (liftWordPassDW_jointHom M xfer roots conj keep positive d lxfer hpc (Zw n))
  rw [R.carrierPass_tensor, R.carrierPass_tensor] at hhom
  have hz := chart_turn_pass (R.carrierPass (V₀)) (R.carrierPass (Cw (Zw n)))
    (Pd (Zw n)) (Pr x) (R.carrierPass_unitary _) (R.carrierPass_unitary _) hhom
    (chart_piece_pass M xfer roots conj keep positive d lxfer hpc R n x)
  obtain ⟨B,hB⟩ := chart_turn_blocks M xfer roots conj keep positive d lxfer hpc R x
  have he := chart_turn_entry (frobRegAlg R) (frobRegAlg_mul_unit R) (Qs n)
    (frobRefPass_unit R (Cw (Zw n))) rfl (Pd (Zw n)) B _ hB hz
  have hK : (fun j => SU n (Uw (Zw n) j)) =
      fun j => passedSlice (Ss n) (Sr n j) :=
    funext (stringChartU_unitVecW M xfer roots conj keep positive d lxfer hpc R n)
  rw [hK]
  exact chart_turn_after (R.carrierPass (V₀)) (R.carrierPass_unitary _).1 (Pd (Zw n))
    (Pr x) B (fun i => leftMulR (frobRegAlg R) (Pi.single i 1))
    (fun j => passedSlice (Ss n) (Sr n j)) (Qs n).cinv hB he
    (passedSlice_exchange (frobRegAlg R) (frobRegAlg_assoc R) (frobRegAlg_mul_unit R)
      (Ss n) (passLeft_of_passMul _ _ (frobRefPass_productLaw R (Cs₀ n))) (frobRefPass_unit R (Cs₀ n))
      (Qs n) (Sr n) (chart_string_natural M xfer roots conj keep positive d lxfer hpc R n)) w

end SymPlGH.Paper.Section15Steps

