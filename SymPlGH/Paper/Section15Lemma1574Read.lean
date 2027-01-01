module

public import SymPlGH.Paper.Section15Lemma1574Both
public import SymPlGH.Paper.Section15Lemma1571Printed

/-! Closing an operator passed by the lifts from the left, over the doubled wire. -/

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

set_option quotPrecheck false in
set_option hygiene false in
local notation "CP" => R.carrierPass V₀

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "PP" => pieceProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ch" => pieceChartN M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LA" => leftMulR (frobRegAlg R)

set_option quotPrecheck false in
set_option hygiene false in
local notation "NC" => InNumberedC M xfer roots conj keep positive d lxfer Wc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "CT" => IsNumberedCutUnder M xfer roots conj keep positive d lxfer Wc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "CPj" => IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LE" => leftEndProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "RE" => rightEndProj M xfer roots conj keep positive d lxfer hpc R

open SymPlGH.Algebra.SuperStar

variable {e : Fin k → ℂ}

set_option quotPrecheck false in
set_option hygiene false in
local notation "Kc" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e

set_option quotPrecheck false in
set_option hygiene false in
local notation "sZ" => chartSingleLift M xfer roots conj keep positive d hpc k (Z₀)

/-- A nonzero cut with scalar diagrams in the numbered algebra is a minimal projection there. -/
theorem numberedCutUnder_of_scalar74 (O : OuterOpening (shoreFamily M))
    (hc : CPj e) (hC : NC O e) (hdiag : ClosedDiagramsScalarOn M xfer roots conj keep positive d lxfer hpc R e) (hne : e ≠ 0) :
    CT O (frobRegAlg R).unit e := by
  refine ⟨hC, hc.2.2, hc.2.1, regAlgProd_unit_right (frobRegAlg_mul_unit R) e, hne, ?_⟩
  intro f hF _ hff hfe
  by_cases h0 : f = 0
  · exact Or.inl h0
  right
  obtain ⟨c, hc'⟩ := scalar_of_inNumberedC_of_closedDiagrams M xfer roots conj keep positive d lxfer hpc R O hdiag hF
  rw [regAlgProd_comm_of_central hc.1, hfe] at hc'
  have hsc : (1 - c) • f = 0 := by
    have h1 : c • f = f := by
      calc
        c • f = c • regAlgProd (frobRegAlg R) f e := by rw [hfe]
        _ = regAlgProd (frobRegAlg R) f (c • e) := by
          rw [regAlgProd_eq_leftMulR, regAlgProd_eq_leftMulR, Matrix.mulVec_smul]
        _ = f := by rw [← hc', hff]
    rw [sub_smul, one_smul, h1, sub_self]
  have heq := sub_eq_zero.mp ((smul_eq_zero.mp hsc).resolve_right h0)
  simpa only [← heq, one_smul] using hc'

/-- Signed coordinates, including the trace identities at both ends of a single piece. -/
def CutPieceTraceBoth (K : CutSignedCoords (Kc)) (x : Cs.X pieceSort) (e f : Fin k → ℂ)
    (i j : Cs.X centreSortJ) (r : ℕ) : Prop :=
  ∃ p q : ℕ, p + q = r ∧ ∃ (Sg : FinSuperStarAlgebra) (Φ : PQChart Sg p q) (J : Matrix (K.S [Z₀]) (Fin Sg.N) ℂ),
    Jᴴ * J = 1 ∧
    J * Jᴴ = K.ω [Z₀] [Z₀] ((chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j).submatrix sZ sZ) ∧
    SymPlGH.Paper.Section15Steps.parityOpS (K.par [Z₀]) * J = J * Sg.γ ∧
    (∃ c : ℂ, c ≠ 0 ∧ ∀ y y' : Fin Sg.N → ℂ, Sg.mul y y' = c • (Jᴴ *ᵥ (K.ω [Z₀, Z₀] [Z₀]
      (wordLeft M xfer roots conj keep positive d lxfer hpc R [Z₀] e *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroPairMulWord M xfer roots conj keep positive d hpc)) *ᵥ
      fun s => (J *ᵥ y) (K.split [Z₀] [Z₀] s).1 * (J *ᵥ y') (K.split [Z₀] [Z₀] s).2))) ∧
    (∃ c : ℂ, c ≠ 0 ∧ Sg.u = c • (Jᴴ *ᵥ fun s => ∑ t, K.ω [] [Z₀]
      (wordLeft M xfer roots conj keep positive d lxfer hpc R [Z₀] e *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroPairUnitCol M xfer roots conj keep positive d hpc)) s t) ∧
    ∀ a ∈ chartDomain M xfer roots conj keep positive d lxfer hpc R e i j, IsCalcPoint M xfer roots conj keep positive d lxfer hpc hper R e a →
      Codes.ptrR (Ch e (PP x) a) =
        (c * (Φ.Φ.symm (Jᴴ *ᵥ signedCol M xfer roots conj keep positive d lxfer hpc hper R K a)).trace) • LA e ∧
      Codes.ptrL (CP * Ch e (PP x) a * (CP)ᴴ) =
        (c * (Φ.Φ.symm (Jᴴ *ᵥ signedCol M xfer roots conj keep positive d lxfer hpc hper R K a)).trace) • LA f)

/-- At the two ends of a single piece the same signed chart reads both partial traces. -/
theorem cutPieceTraceBoth_of_chain (O : OuterOpening (shoreFamily M)) (x : Cs.X pieceSort)
    {dd : ℂ} (hdd : dd ≠ 0) (hR : ∀ y, Codes.ptrR (PP y) = dd • LA (LE (PP y)))
    (hL : ∀ y, Codes.ptrL (CP * PP y * (CP)ᴴ) = dd • LA (RE (PP y)))
    {f : Fin k → ℂ} (hch : WordChain M xfer roots conj keep positive d lxfer hpc R O [x] e f)
    (K : CutSignedCoords (Kc)) (i j : Cs.X centreSortJ) {r : ℕ}
    (hrd : CutPieceSignedReading M xfer roots conj keep positive d lxfer hpc hper R K x e i j r) :
    CutPieceTraceBoth M xfer roots conj keep positive d lxfer hpc hper R K x e f i j r := by
  have htr := chart_close_end_trace M xfer roots conj keep positive d lxfer hpc R O [x] hdd hR hL hch
  rw [WordChain] at hch
  obtain ⟨f', hf', _, hrel, hC, _, he, hf, hend⟩ := hch
  change f = f' at hend
  subst f'
  have hc : CPj e := ⟨he.1.1, he.2.2.1, he.2.1⟩
  have hne := trace_leftMulR_ne_zero M xfer roots conj keep positive d lxfer hpc R hc he.2.2.2.2.1
  obtain ⟨p,q',hadd,Sg,Φ,J,h1,h2,h3,h4,c,hc0,hu,hval,_⟩ := hrd
  refine ⟨p,q',hadd,Sg,Φ,J,h1,h2,h3,h4,c,hc0,hu,?_⟩
  intro a ha hpt
  obtain ⟨z, hzr, hzl⟩ := pieceChartN_closures M xfer roots conj keep positive d lxfer hpc hper R O x hc hC hf'
    (cut_closedDiagramsScalar M xfer roots conj keep positive d lxfer hpc R O hf) hrel htr hne K a hpt
  rw [← hval a ha hpt z hzr]
  exact ⟨hzr,hzl⟩

end SymPlGH.Paper.Section15Steps

