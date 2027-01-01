module

public import SymPlGH.Paper.Section15PiecesChart1572
public import SymPlGH.Paper.Section15PiecesHomInput
public import SymPlGH.Evaluation.Odd.Codes.OpenedReaders4Traces

/-!
# Normalization of the chart unit by the closure of a piece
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
open scoped Matrix Kronecker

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

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k) (x : Cs.X pieceSort)

local notation "G₀" => pieceProj M xfer roots conj keep positive d lxfer hpc R x
local notation "LC" => leftCut M xfer roots conj keep positive d lxfer hpc R

/-- The closure over the doubled wire determines the trace of any cut below the left support. -/
theorem chart_cut_trace {sp' e : Fin k → ℂ} {r₀ : ℂ}
    (hle : regAlgProd (frobRegAlg R) e sp' = e)
    (hL : SymPlGH.Evaluation.Odd.Codes.ptrR G₀ = r₀ • leftMulR (frobRegAlg R) sp') :
    Matrix.trace (LC e G₀) = r₀ * Matrix.trace (leftMulR (frobRegAlg R) e) :=
  cut_trace_of_ptr G₀ (leftMulR (frobRegAlg R) sp') r₀ (fun a b => congrFun (congrFun hL a) b)
    (leftMulR (frobRegAlg R) e) (by rw [← leftMulR_regAlgProd _ (frobRegAlg_assoc R), hle])

/-- At a central projection the chart unit is an orthogonal projection, so its squared
Hilbert-Schmidt norm equals the trace computed from the closure. -/
theorem chart_cut_hs {sp' e : Fin k → ℂ} {r₀ : ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hle : regAlgProd (frobRegAlg R) e sp' = e)
    (hL : SymPlGH.Evaluation.Odd.Codes.ptrR G₀ = r₀ • leftMulR (frobRegAlg R) sp') :
    Matrix.trace ((LC e G₀)ᴴ * LC e G₀) = r₀ * Matrix.trace (leftMulR (frobRegAlg R) e) := by
  have hHerm : (LC e G₀)ᴴ = LC e G₀ := by
    unfold leftCut
    rw [Matrix.conjTranspose_mul, pieceProj_herm, numLeft_pieceProj_comm]
    unfold numLeft
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, frobRegAlg_leftMulR_adj, hc.2.2]
  rw [hHerm, leftCut_pieceProj_idem M xfer roots conj keep positive d lxfer hpc R hc x]
  exact chart_cut_trace M xfer roots conj keep positive d lxfer hpc R x hle hL

end SymPlGH.Paper.Section15Steps
