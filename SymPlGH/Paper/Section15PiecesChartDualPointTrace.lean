module

public import SymPlGH.Paper.Section15PiecesChartSignedClosurePoints
public import SymPlGH.Paper.Section15PiecesChartDualLetterTrace
public import SymPlGH.Paper.Section15PiecesChartClosePointTrace
public import SymPlGH.Paper.Section15PiecesChartClosePoint
public import SymPlGH.Paper.Section15PiecesChartColumnForm
public import SymPlGH.Paper.Section15PiecesChartGramTrace
public import SymPlGH.Paper.Section15Lemma1575StringProductMap

/-!
# Physical closure at a point with the scaled chart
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

open SymPlGH.Even.Record (PassReaderNatural)

set_option linter.unusedSectionVars false

open SymPlGH.Algebra.SuperStar
private theorem chart_dual_ptrR {X H : Type} [Fintype X] [Fintype H] (W : Matrix (X × H) (X × H) ℂ) :
    (SymPlGH.Evaluation.Odd.Codes.ptrR W).trace = W.trace := by
  simp only [Matrix.trace, Matrix.diag, SymPlGH.Evaluation.Odd.Codes.ptrR, Matrix.of_apply, Fintype.sum_prod_type]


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
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "uc" => zeroPairUnitCol M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k) {e : Fin k → ℂ}

set_option quotPrecheck false in
set_option hygiene false in
local notation "Kc" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e

set_option quotPrecheck false in
set_option hygiene false in
local notation "sZ" => chartSingleLift M xfer roots conj keep positive d hpc k (Z₀)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lw" => wordLeft M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Pr" => pieceProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LC" => leftCut M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LE" => leftEndProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LA" => leftMulR (frobRegAlg R)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ch" => pieceChartN M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Pt" => chartClosePoint M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Bsl" => chartSliceArray (chartSlices M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Qd" => chartDomainProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Cc" => chartCoeffCol M xfer roots conj keep positive d lxfer hpc R

set_option maxHeartbeats 1000000 in
/-- Closure at a point equals the trace in the normalized matrix chart. -/
theorem chart_dual_point_trace (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (O : OuterOpening (shoreFamily M)) (hC : InNumberedC M xfer roots conj keep positive d lxfer Wc R O e)
    (K : CutSignedCoords (Kc)) (x : Cs.X pieceSort) (i j : Cs.X centreSortJ) {r : ℕ} (hr₀ : 0 < r)
    (hle : regAlgProd (frobRegAlg R) e (LE (Pr x)) = e)
    (hR : SymPlGH.Evaluation.Odd.Codes.ptrR (Pr x) = (r : ℂ) • LA (LE (Pr x)))
    {γ : ℂ} (hg : chartClosedGram (Bsl) (LC e (Pr x)) = γ • Qd e i j)
    {A : FinSuperStarAlgebra} (hN : A.N = r ^ 2) (J : Matrix (K.S [Z₀]) (Fin A.N) ℂ) (h1 : Jᴴ * J = 1)
    (h2 : J * Jᴴ = K.ω [Z₀] [Z₀] ((Qd e i j).submatrix sZ sZ))
    {c : ℂ} (hu : A.u = c • (Jᴴ *ᵥ fun s => ∑ t, K.ω [] [Z₀] (Lw [Z₀] e * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ uc)) s t))
    {p q' : ℕ} (Φ : PQChart A p q') :
    ∀ a ∈ chartDomain M xfer roots conj keep positive d lxfer hpc R e i j,
      IsCalcPoint M xfer roots conj keep positive d lxfer hpc hper R e a → ∀ c' : ℂ,
      SymPlGH.Evaluation.Odd.Codes.ptrR (Ch e (Pr x) a) = c' • LA e →
      c' = c * (Φ.Φ.symm (Jᴴ *ᵥ signedCol M xfer roots conj keep positive d lxfer hpc hper R K a)).trace := by
  -- the size of the matrices of the chart
  have hpq : p + q' = r := by
    have h : (p + q') ^ 2 = A.N := by
      have hd := Φ.Φ.finrank_eq
      rw [Module.finrank_matrix, Module.finrank_fin_fun, Module.finrank_self, Fintype.card_sum,
        Fintype.card_fin, Fintype.card_fin, mul_one] at hd
      rw [sq]; exact hd
    rw [hN] at h
    exact Nat.pow_left_injective (by norm_num : (2 : ℕ) ≠ 0) h
  -- the projection of the domain is idempotent, by the faithful reading
  set Pd := (Qd e i j).submatrix sZ sZ with hPd
  have hPm : Pd ∈ (Kc).maps [Z₀] [Z₀] := chartDomainProj_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e i j
  have hPP : Pd * Pd = Pd := by
    have hm : Pd * Pd - Pd ∈ (Kc).maps [Z₀] [Z₀] :=
      Submodule.sub_mem _ (cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hPm hPm) hPm
    have h0 : K.ω [Z₀] [Z₀] (Pd * Pd - Pd) = 0 := by
      rw [map_sub, K.comp _ _ hPm hPm, ← h2, Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, h1, Matrix.one_mul, sub_self]
    exact sub_eq_zero.mp (K.faithful _ hm h0)
  have hQQ : Qd e i j * Qd e i j = Qd e i j := by
    have h := congrArg (fun T => T.submatrix (sZ).symm (sZ).symm) hPP
    simp only [hPd, Matrix.submatrix_mul_equiv, Matrix.submatrix_submatrix, Equiv.self_comp_symm,
      Matrix.submatrix_id_id] at h
    exact h
  -- the projected unit: its chart is the identity of the cut piece, its closure is `r L_e`
  obtain ⟨hPtD, hPtC, -, hσPt⟩ := chart_close_point M xfer roots conj keep positive d lxfer hpc hper R O hc hC K i j
  have hChPt : Ch e (Pr x) (Pt e i j) = LC e (Pr x) :=
    chart_close_point_unit M xfer roots conj keep positive d lxfer hpc R O x hc hC i j hQQ hg
  have hclPt : SymPlGH.Evaluation.Odd.Codes.ptrR (Ch e (Pr x) (Pt e i j)) = (r : ℂ) • LA e :=
    chart_close_point_trace M xfer roots conj keep positive d lxfer hpc R O x hc hC hle hR i j hQQ hg
  have hLCh : (LC e (Pr x))ᴴ = LC e (Pr x) := by
    unfold leftCut
    rw [Matrix.conjTranspose_mul, pieceProj_herm, numLeft_pieceProj_comm]
    unfold numLeft
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, frobRegAlg_leftMulR_adj, hc.2.2]
  have hLCi := leftCut_pieceProj_idem M xfer roots conj keep positive d lxfer hpc R hc x
  set w : K.S [Z₀] → ℂ := fun s => ∑ t, K.ω [] [Z₀] (Lw [Z₀] e * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ uc)) s t
    with hw
  set σ := signedCol M xfer roots conj keep positive d lxfer hpc hper R K with hσ
  have hσPt' : σ (Pt e i j) = (J * Jᴴ) *ᵥ w := by rw [h2]; exact hσPt
  -- the trace of the matrix is the pairing with the signed reading of the projected unit
  have hJu := chart_dual_unit J rfl hu hσPt'
  obtain ⟨htr, hnorm⟩ := chart_dual_letter_trace hpq Φ J h1 hJu
  -- the closure of the chart of a point, traced: the Gram pairing with the projected unit
  have hkey : ∀ a ∈ chartDomain M xfer roots conj keep positive d lxfer hpc R e i j,
      IsCalcPoint M xfer roots conj keep positive d lxfer hpc hper R e a → ∀ c' : ℂ,
      SymPlGH.Evaluation.Odd.Codes.ptrR (Ch e (Pr x) a) = c' • LA e →
      c' * (LA e).trace = γ * ((star e ⬝ᵥ e) * (star (σ (Pt e i j)) ⬝ᵥ σ a)) := by
    intro a ha hpt c' hc'
    have hQa : Qd e i j *ᵥ a = a := by
      obtain ⟨b, rfl⟩ := ha
      change Qd e i j *ᵥ (Qd e i j *ᵥ b) = Qd e i j *ᵥ b
      rw [Matrix.mulVec_mulVec, hQQ]
    have h1' : (Ch e (Pr x) a).trace = c' * (LA e).trace := by
      rw [← chart_dual_ptrR (Ch e (Pr x) a), hc', Matrix.trace_smul, smul_eq_mul]
    have h2' : (Ch e (Pr x) a).trace = ((Ch e (Pr x) (Pt e i j))ᴴ * Ch e (Pr x) a).trace := by
      rw [hChPt, hLCh, pieceChartN_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hLCi]
    have h3' : ((Ch e (Pr x) (Pt e i j))ᴴ * Ch e (Pr x) a).trace = γ * (star (Pt e i j) ⬝ᵥ a) := by
      rw [← chart_gram_trace, chart_close_point_gram M xfer roots conj keep positive d lxfer hpc R O x hc hC, hg,
        Matrix.smul_mulVec, hQa, dotProduct_smul, smul_eq_mul]
    have h4' : star (Pt e i j) ⬝ᵥ a = (star e ⬝ᵥ e) * (star (σ (Pt e i j)) ⬝ᵥ σ a) := by
      have hf := chart_mapUnitVec_form M xfer roots conj keep positive d lxfer hpc hper R hc K hPtC hpt
      have hv : ∀ b : Fin k × (Z₀).L → ℂ, mapUnitVec M xfer roots conj keep positive d lxfer hpc R (Cc b) =
          fun p => b (sZ p) := fun b =>
        vecCol_mulVec_unitVecNil M xfer roots conj keep positive d lxfer hpc R [Z₀] _
      rw [hv, hv] at hf
      refine Eq.trans ?_ hf
      simp only [dotProduct, Pi.star_apply]
      exact (Equiv.sum_comp sZ (fun r => star (Pt e i j r) * a r)).symm
    rw [← h1', h2', h3', h4']
  intro a ha hpt c' hc'
  have hne : (LA e).trace ≠ 0 := by
    have h := K.cutTrace_ne
    rw [← trace_cutLiftCalc_idm_nil M xfer roots conj keep positive d lxfer hpc hper R e] at h
    change Matrix.trace (LA e ⊗ₖ (1 : Matrix (wordL M xfer roots conj keep positive d hpc [])
      (wordL M xfer roots conj keep positive d hpc []) ℂ)) ≠ 0 at h
    rwa [Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_unique, Nat.cast_one, mul_one] at h
  have hr : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr₀.ne'
  have hfac : (LA e).trace * (star c * c) = γ * (star e ⬝ᵥ e) := by
    have h := hkey _ hPtD hPtC _ hclPt
    apply mul_left_cancel₀ hr
    rw [← mul_assoc, h]
    calc
      _ = ((star c * c) * (star (σ (Pt e i j)) ⬝ᵥ σ (Pt e i j))) * (γ * (star e ⬝ᵥ e)) := by ring
      _ = _ := by rw [hnorm]
  have h := hkey a ha hpt c' hc'
  rw [← mul_assoc, ← hfac, mul_assoc, htr] at h
  refine mul_right_cancel₀ hne (h.trans ?_)
  rw [mul_comm]
  change (c • Φ.Φ.symm (Jᴴ *ᵥ σ a)).trace * _ = _
  rw [Matrix.trace_smul, smul_eq_mul]

end SymPlGH.Paper.Section15Steps

