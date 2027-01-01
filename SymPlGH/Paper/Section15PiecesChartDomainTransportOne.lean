module

public import SymPlGH.Paper.Section15PiecesChartFixedTransport
public import SymPlGH.Paper.Section15PiecesChartStringDomainMem
public import SymPlGH.Paper.Section15PiecesChartStringIdem
public import SymPlGH.Paper.Section15PiecesT2_1572DualWordOne
public import SymPlGH.Paper.Section15PiecesT2_1572TransportWordsData
public import SymPlGH.Paper.Section15Lemma1575StringProductMap

/-!
# The domain projection through a single piece

The word passage restricted at the first cut is the ordinary strand
passage followed by the cut piece. Its isometry cancels the adjoint
on the transport formula, giving the rule on maps of the calculus.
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

private theorem transport_one_relation {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    (P S : Matrix J I ℂ) (A E : Matrix I I ℂ) (D F : Matrix J J ℂ)
    (hP : P * E = D * S) (hA : A * E = E * A) (hF : D * F = F * D)
    (hS : Sᴴ * S = 1) (ht : D * F = D * S * A * Sᴴ) :
    P * A * E = F * P * E := by
  rw [Matrix.mul_assoc P, hA, ← Matrix.mul_assoc P, hP, Matrix.mul_assoc F, hP,
    ← Matrix.mul_assoc F, ← hF, ht, Matrix.mul_assoc _ Sᴴ, hS, Matrix.mul_one]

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
local notation "B₀" => chartSlices M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "DW" => strType q [false, true]

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc
local notation "StP" => stringDomainProj M xfer roots conj keep positive d lxfer hpc R
local notation "Zw" => zeroWord M xfer roots conj keep positive d hpc
local notation "Wd" => wordL M xfer roots conj keep positive d hpc
local notation "PD" => PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R
local notation "WP" => liftWordPassDW M xfer roots conj keep positive d hpc
local notation "Pr" => pieceProj M xfer roots conj keep positive d lxfer hpc R
local notation "LC" => leftCut M xfer roots conj keep positive d lxfer hpc R
local notation "RC" => rightCut M xfer roots conj keep positive d lxfer hpc R
local notation "Cp" => IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R
local notation "NC" => InNumberedC M xfer roots conj keep positive d lxfer Wc R
local notation "LA" => leftMulR (frobRegAlg R)
local notation "AD" => afterDoubled M xfer roots conj keep positive d lxfer hpc R
local notation "Iw" => fun n => (1 : Matrix (Wd (Zw n)) (Wd (Zw n)) ℂ)
local notation "Idw" => (1 : Matrix DW DW ℂ)

set_option maxHeartbeats 1100000 in
include hper in
/-- Transport preserves the pair labels of the chart domain through a piece with matching cuts. -/
theorem chart_domain_transport_one (O : OuterOpening (shoreFamily M)) (x : Cs.X pieceSort)
    {e f : Fin k → ℂ} (hc : Cp e) (hC : NC O e) (hf : Cp f) (hF : NC O f)
    (hrel : LC e (Pr x) = RC f (Pr x)) (n : ℕ) (p : Fin n → Cs.X centreSortJ × Cs.X centreSortJ) :
    OneRelW M xfer roots conj keep positive d lxfer hpc R x (Zw n) (Zw n) e
      (StP e n p) (StP f n p) := by
  have hl := cutLiftCalc_comm_wordLeft M xfer roots conj keep positive d lxfer hpc hper R hc.1
    (stringDomainProj_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R O hc hC n p) e
  have hr := cutLiftCalc_comm_wordLeft M xfer roots conj keep positive d lxfer hpc hper R hf.1
    (stringDomainProj_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R O hf hF n p)
  have hρ : (PD (Zw n)).ρ = WP (Zw n) := wordDWPass_eq_liftWordPassDW _ _ _ _ _ _ _ _ _
  have hu := chartWord_pass_unitary M xfer roots conj keep positive d hpc n
  refine transport_one_relation (datumPiecePass (PD (Zw n)) x) (liftStrandPass (k := k) (WP (Zw n)))
    (StP e n p ⊗ₖ Idw) ((LA e ⊗ₖ (Iw) n) ⊗ₖ Idw) (LC e (Pr x) ⊗ₖ (Iw) n) (AD (StP f n p))
    ?_ ?_ ?_ (liftStrandPass_unitary (k := k) _ hu.1 hu.2).1
    (chart_word_transport M xfer roots conj keep positive d lxfer hpc R O x hc hC hf hF hrel n p)
  · rw [← hρ, datumPiecePass_intertwine_left, datumPiecePass, (PD (Zw n)).rel x, ← Matrix.mul_assoc,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    rfl
  · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    exact congrArg (fun m => m ⊗ₖ (Idw * Idw)) hl
  · exact chart_afterDoubled_comm M xfer roots conj keep positive d lxfer hpc R _
      (leftCut_comm_numRight M xfer roots conj keep positive d lxfer hpc R
        (pieceProj_numRight_comm M xfer roots conj keep positive d lxfer hpc R x) (e := e)) _ hr

end SymPlGH.Paper.Section15Steps
