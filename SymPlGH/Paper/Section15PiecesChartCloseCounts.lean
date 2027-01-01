module

public import SymPlGH.Paper.Section15Lemma1572ClauseFive
public import SymPlGH.Paper.Section15PiecesT2_1572DualWordTrace
public import SymPlGH.Paper.Section15PiecesT2_1572DualWordTransport

/-!
# Closing a string between matching cuts

The right partial trace is multiplicative along a chain of cuts. When the
two closure factors agree, the two endpoint traces also agree.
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

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "PS" => pieceString M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "PP" => pieceProj M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "NL" => numLeft M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "AD" => afterDoubled M xfer roots conj keep positive d lxfer hpc R
local notation "NR" => numRight M xfer roots conj keep positive d lxfer hpc R
local notation "LC" => leftCut M xfer roots conj keep positive d lxfer hpc R
local notation "RC" => rightCut M xfer roots conj keep positive d lxfer hpc R
local notation "Cp" => IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R
local notation "LA" => leftMulR (frobRegAlg R)
local notation "IdW" => fun n => (1 : Matrix (strType q (doubledWord n)) (strType q (doubledWord n)) ℂ)
local notation "WC" => WordChain M xfer roots conj keep positive d lxfer hpc R
local notation "LE" => leftEndProj M xfer roots conj keep positive d lxfer hpc R
local notation "RE" => rightEndProj M xfer roots conj keep positive d lxfer hpc R
local notation "CP" => R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)

/-- Closing all the doubled wires from the right gives one scalar factor per piece. -/
theorem chart_close_ptrR (O : OuterOpening (shoreFamily M)) (xs : List (Cs.X pieceSort))
    {e f : Fin k → ℂ} {dd : ℂ} (hR : ∀ x, Codes.ptrR (PP x) = dd • LA (LE (PP x)))
    (hch : WC O xs e f) :
    Codes.ptrR ((LA e ⊗ₖ (IdW) xs.length) * PS xs) = dd ^ xs.length • LA e := by
  induction xs generalizing e with
  | nil =>
    dsimp only [List.length_nil]
    rw [pow_zero, one_smul, pieceString, Matrix.mul_one]
    exact ptrR_kron_one_unit _
  | cons x xs ih =>
    rw [WordChain] at hch
    obtain ⟨g, hg, -, hrel, -, hle, -, -, htail⟩ := hch
    dsimp only [List.length_cons]
    rw [pieceString_leftCut_cons M xfer roots conj keep positive d lxfer hpc R x xs hg.1 hrel,
      ptrR_doubledSplit (Cs := Cs)]
    refine (congrArg Codes.ptrR (ptrR_kron_one_mul' _ _)).trans ?_
    rw [ptrR_afterDoubled, ih htail, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, hg.1, ← numRight_eq_carried, ptrR_smul_any]
    rw [show PP x * NR g = RC g (PP x) from rfl, ← hrel]
    unfold leftCut numLeft
    rw [codes_ptrR_kron_one_mul, hR, Matrix.mul_smul, ← leftMulR_regAlgProd _ (frobRegAlg_assoc R),
      hle, smul_smul, pow_succ]

/-- With equal closure factors the regular traces at the two ends coincide. -/
theorem chart_close_end_trace (O : OuterOpening (shoreFamily M)) (xs : List (Cs.X pieceSort))
    {e f : Fin k → ℂ} {dd : ℂ} (hdd : dd ≠ 0)
    (hR : ∀ x, Codes.ptrR (PP x) = dd • LA (LE (PP x)))
    (hL : ∀ x, Codes.ptrL (CP * PP x * (CP)ᴴ) = dd • LA (RE (PP x)))
    (hch : WC O xs e f) : (LA e).trace = (LA f).trace := by
  induction xs generalizing e with
  | nil =>
    change f = e at hch
    rw [hch]
  | cons x xs ih =>
    rw [WordChain] at hch
    obtain ⟨g, hg, hrg, hrel, -, hle, -, -, htail⟩ := hch
    have h := piece_cutTrace x (hR x) (hL x)
      (leftEndProj_spec M xfer roots conj keep positive d lxfer hpc R (PP x)).1.1
      (rightEndProj_spec M xfer roots conj keep positive d lxfer hpc R (PP x)).1.1 hg.1 hle hrg hrel
    exact (mul_left_cancel₀ hdd h).trans (ih htail)

/-- The endpoint and physical traces of a chain at the merged closure factor. -/
theorem chart_close_counts (O : OuterOpening (shoreFamily M)) (xs : List (Cs.X pieceSort))
    {e f : Fin k → ℂ} (_hc : Cp e) {dd : ℂ} (hdd : dd ≠ 0)
    (hR : ∀ x, Codes.ptrR (PP x) = dd • LA (LE (PP x)))
    (hL : ∀ x, Codes.ptrL (CP * PP x * (CP)ᴴ) = dd • LA (RE (PP x)))
    (hch : WC O xs e f) :
    (LA e).trace = (LA f).trace ∧
      ((LA e ⊗ₖ (IdW) xs.length) * PS xs).trace = dd ^ xs.length * (LA e).trace := by
  refine ⟨chart_close_end_trace M xfer roots conj keep positive d lxfer hpc R O xs hdd hR hL hch, ?_⟩
  rw [← codes_trace_ptrR, chart_close_ptrR M xfer roots conj keep positive d lxfer hpc R O xs hR hch,
    Matrix.trace_smul, smul_eq_mul]

end SymPlGH.Paper.Section15Steps
