module

public import SymPlGH.Paper.Section15PiecesT2_1572TpLiftReal

/-!
# Lemma 15.75 (T2a): the transport through one piece is a map of the lifts

At the family of Lemma 15.67(a):

* `pieceTransport_isLiftMap`: **for a map `g` of the lifts, the transport `cl_Y(Ψ)` through one piece is a map of the
  lifts**: realisable, commuting with the two actions of `𝒩`, and passed by every lift;
* `onePiece_transportRel_isLiftMap`: **the rule through one piece has a solution `n` whose right multiplication is a
  map of the lifts**, given the closure of the piece from the left `d L_{sp}`, `d ≠ 0`, and the chart of the cut piece
  onto its algebra.

Paper: Lemma 15.75 (T2a), the proof, *the transport through one piece*, (15.tpt), (15.tpt-rule).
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
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc

local notation "DW" => strType q [false, true]

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

variable {B B' : LiftObj M xfer roots conj keep positive d hpc}

set_option quotPrecheck false in
set_option hygiene false in
local notation "GG" x:max => pieceProj M xfer roots conj keep positive d lxfer hpc R x

/-- **The transport through one piece of a map of the lifts is a map of the lifts** (Lemma 15.75, the proof: the
diagram is plane, and the passages, `g`, the cup and the cap all commute with the two actions and pass the lifts). -/
theorem pieceTransport_isLiftMap (x : Cs.X pieceSort) {g : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ}
    (hg : IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R g) :
    IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R
      (pieceTransport M xfer roots conj keep positive d lxfer hpc R B B' x g) := by
  refine ⟨?_, fun z => pieceTransport_leftLinear M xfer roots conj keep positive d lxfer hpc R x g hg.2.1 z,
    fun z => pieceTransport_rightLinear M xfer roots conj keep positive d lxfer hpc R x g hg.2.2.1 z,
    fun Z => pieceTransport_passed M xfer roots conj keep positive d lxfer hpc hper R x hg Z⟩
  rcases hg.1 with h0 | h
  · left
    unfold pieceTransport piecePsi
    rw [h0, Matrix.zero_kronecker, Matrix.mul_zero, Matrix.zero_mul]
    ext p r
    simp [closeLeftBeside]
  · right
    exact liftNumberingRealisable_closeLeftBeside M xfer roots conj keep positive d lxfer hpc hper R
      (bundleWC_wire M B) (bundleWC_wire M B') _
      (piecePsi_liftNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R x h)

/-- **Lemma 15.75 (T2a), the transport through one piece, as a map of the lifts** (15.tpt-rule): for a map `g` of the
lifts, a central projection `e` with `eG = Gẽ`, `ẽ` below the right end projection `sp`, the chart of the cut piece
onto its algebra (15.chartonto) and the closure of the piece from the left `d L_{sp}`, `d ≠ 0`, the rule through the
piece has a solution `n` whose right multiplication `d⁻¹ tp_Y(g)` is a map of the lifts. -/
theorem onePiece_transportRel_isLiftMap (x : Cs.X pieceSort) (g : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ)
    (hg : IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R g)
    {e e' : Fin k → ℂ} (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (he' : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e')
    (he'sp : regAlgProd (frobRegAlg R) e' (rightEndProj M xfer roots conj keep positive d lxfer hpc R (GG x)) = e')
    (hee : leftCut M xfer roots conj keep positive d lxfer hpc R e (GG x) =
      rightCut M xfer roots conj keep positive d lxfer hpc R e' (GG x))
    (hon : ∀ T ∈ cutPieceAlgebra M xfer roots conj keep positive d lxfer hpc R e (GG x),
      ∃ a, pieceChartN M xfer roots conj keep positive d lxfer hpc R e (GG x) a = T)
    {dd : ℂ} (hdd : dd ≠ 0)
    (hL : SymPlGH.Evaluation.Odd.Codes.ptrL (R.carrierPass V₀ * GG x * (R.carrierPass V₀)ᴴ) =
      dd • leftMulR (frobRegAlg R) (rightEndProj M xfer roots conj keep positive d lxfer hpc R (GG x))) :
    ∃ n : B'.L → B.L → (Fin k → ℂ),
      TransportRel (rightActLin M xfer roots conj keep positive d lxfer hpc R)
        (leftCut M xfer roots conj keep positive d lxfer hpc R e (GG x))
        (cutPiecePass M xfer roots conj keep positive d lxfer hpc R B x e)
        (cutPiecePass M xfer roots conj keep positive d lxfer hpc R B' x e)
        (g ⊗ₖ (1 : Matrix DW DW ℂ)) n ∧
      IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R (rightMulMat (frobRegAlg R) n) :=
  onePiece_transportRel_of_transport M xfer roots conj keep positive d lxfer hpc hper R x g hg he he' he'sp hee hon
    hdd hL (pieceTransport_isLiftMap M xfer roots conj keep positive d lxfer hpc hper R x hg)

end SymPlGH.Paper.Section15Steps
