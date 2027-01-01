module

public import SymPlGH.Paper.Section15PiecesChartFixedTransport
public import SymPlGH.Paper.Section15PiecesChartFixedReflect
public import SymPlGH.Paper.Section15PiecesChartFixedTrace
public import SymPlGH.Paper.Section15PiecesChart1572
public import SymPlGH.Paper.Section15PiecesChartStringDomainProj
public import SymPlGH.Paper.Section15PiecesChartStringHerm

/-!
# Lemma 15.75 · Reflection of domain projections across a piece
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

private theorem chart_fixed_proj_pass {U W Y : Type} [Fintype U] [DecidableEq U]
    [Fintype W] [DecidableEq W] [Fintype Y] [DecidableEq Y]
    (P : Matrix (Y × W) (W × Y) ℂ)
    (hu : Pᴴ * P = 1 ∧ P * Pᴴ = 1)
    (hp : ∀ u v, (∑ a, passageBlock P a u * (passageBlock P a v)ᴴ) = if u = v then 1 else 0)
    (G : Matrix (U × Y) (U × Y) ℂ) (hg : G * G = G) (hg' : Gᴴ = G)
    (C : Matrix ((U × Y) × W) ((U × Y) × W) ℂ) (hi : C * C = C) (hh : Cᴴ = C)
    (hcomm : (G ⊗ₖ (1 : Matrix W W ℂ)) * C = C * (G ⊗ₖ (1 : Matrix W W ℂ)))
    (A : Matrix (U × W) (U × W) ℂ)
    (htp : (G ⊗ₖ (1 : Matrix W W ℂ)) * C = (G ⊗ₖ (1 : Matrix W W ℂ)) * chartStepPass U P *
      (A ⊗ₖ (1 : Matrix Y Y ℂ)) * (chartStepPass U P)ᴴ)
    (L : Matrix U U ℂ) {r : ℂ} (htr : Codes.ptrR G = r • L) (hr : r ≠ 0)
    (he : (L ⊗ₖ (1 : Matrix W W ℂ)) * A = A) :
    A * A = A ∧ Aᴴ = A := by
  have hptr : Codes.ptrR ((chartStepPass U P)ᴴ * (G ⊗ₖ (1 : Matrix W W ℂ)) * chartStepPass U P) =
      Codes.ptrR G ⊗ₖ (1 : Matrix W W ℂ) := chart_fixed_trace P hp G
  rw [htr, Matrix.smul_kronecker] at hptr
  refine chart_fixed_reflect (chartStepPass U P) _ C A _ ?_
    (chart_step_pass_unitary U P hu.2) ?_ ?_ hi hh hcomm htp hptr hr he
  · rw [chartStepPass, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, hu.1, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
  · rw [← Matrix.mul_kronecker_mul, hg, Matrix.one_mul]
  · rw [Matrix.conjTranspose_kronecker, hg', Matrix.conjTranspose_one]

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
local notation "DW" => strType q [false, true]

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "Pr" => pieceProj M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "Zw" => zeroWord M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "Ke" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R
set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "WdL" => wordLeft M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "StP" => stringDomainProj M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "WP" => liftWordPassDW M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "LC" => leftCut M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "RC" => rightCut M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "Cp" => IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "LA" => leftMulR (frobRegAlg R)
set_option quotPrecheck false in
set_option hygiene false in
local notation "Dm" => chartDomainProj M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "PA" => Cs.X centreSortJ × Cs.X centreSortJ
set_option quotPrecheck false in
set_option hygiene false in
local notation "Ot" => OuterOpening (shoreFamily M)
set_option quotPrecheck false in
set_option hygiene false in
local notation "NC" => InNumberedC M xfer roots conj keep positive d lxfer Wc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "AD" => afterDoubled M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "Obj" => LiftObj M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "sL" => chartSingleLift M xfer roots conj keep positive d hpc k

private theorem chart_fixed_cut_left {e : Fin k → ℂ} (hc : Cp e)
    (U : List Obj) (T : Matrix (LL k U) (LL k U) ℂ) (hT : T ∈ (Ke e).maps U U)
    (z : Fin k → ℂ) : T * WdL U z = WdL U z * T := by
  have hcentral : WdL U e * WdL U z = WdL U z * WdL U e := by
    unfold wordLeft
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← leftMulR_regAlgProd _ (frobRegAlg_assoc R), ← leftMulR_regAlgProd _ (frobRegAlg_assoc R),
      regAlgProd_comm_of_central hc.1]
  simp only [cutLiftCalc] at hT
  induction hT using Submodule.span_induction with
  | mem T h =>
    obtain ⟨g, hg, rfl⟩ := h
    rw [Matrix.mul_assoc, hg.2.1, ← Matrix.mul_assoc, hcentral, Matrix.mul_assoc]
  | zero => rw [Matrix.zero_mul, Matrix.mul_zero]
  | add _ _ _ _ h₁ h₂ => rw [Matrix.add_mul, Matrix.mul_add, h₁, h₂]
  | smul _ _ _ h => rw [Matrix.smul_mul, Matrix.mul_smul, h]

include hper in
/-- A domain projection at the right cut of a piece gives a domain projection
at its matching left cut, for the very same word of pairs. -/
theorem chart_fixed_reflect_word (O : Ot) (x : Cs.X pieceSort) {e f : Fin k → ℂ}
    (hc : Cp e) (hC : NC O e) (hf : Cp f) (hF : NC O f) (hee : LC e (Pr x) = RC f (Pr x))
    (n : ℕ) (p : Fin n → PA)
    {r : ℂ} (htr : Codes.ptrR (LC e (Pr x)) = r • LA e) (hr : r ≠ 0)
    (hi : StP f n p * StP f n p = StP f n p) (hh : (StP f n p)ᴴ = StP f n p) :
    StP e n p * StP e n p = StP e n p ∧ (StP e n p)ᴴ = StP e n p := by
  have hherm : (LC e (Pr x))ᴴ = LC e (Pr x) := by
    unfold leftCut
    rw [Matrix.conjTranspose_mul, pieceProj_herm, numLeft_pieceProj_comm]
    unfold numLeft
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, frobRegAlg_leftMulR_adj, hc.2.2]
  refine chart_fixed_proj_pass (WP (Zw n))
    (chartWord_pass_unitary M xfer roots conj keep positive d hpc n)
    (chartWord_pass_biunitary M xfer roots conj keep positive d lxfer hpc n)
    (LC e (Pr x)) (leftCut_pieceProj_idem M xfer roots conj keep positive d lxfer hpc R hc x)
    hherm
    (AD (StP f n p)) ?_ ?_ ?_ (StP e n p)
    (chart_word_transport M xfer roots conj keep positive d lxfer hpc R O x hc hC hf hF hee n p)
    (LA e) htr hr ?_
  · exact (carriedPast_mul M xfer roots conj keep positive d lxfer hpc R V₀
      (StP f n p) (StP f n p)).symm.trans (congrArg (fun g => AD g) hi)
  · exact (passOver_conjTranspose (c := R.carrierPass V₀) (StP f n p)).trans
      (congrArg (fun g => AD g) hh)
  · exact chart_afterDoubled_comm M xfer roots conj keep positive d lxfer hpc R _
      (leftCut_rightLinear_of M xfer roots conj keep positive d lxfer hpc R e
        (pieceProj_numRight_comm M xfer roots conj keep positive d lxfer hpc R x)) _
      (chart_fixed_cut_left M xfer roots conj keep positive d lxfer hpc hper R hf (Zw n) (StP f n p)
        (stringDomainProj_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R O hf hF n p))
  · change WdL (Zw n) e * StP e n p = StP e n p
    rw [chart_string_domain_unit_cut M xfer roots conj keep positive d lxfer hpc R O hc hC,
      ← Matrix.mul_assoc, wordLeft_idem M xfer roots conj keep positive d lxfer hpc R hc.2.1]

/-- On a singleton word, the product domain is the original pair domain
expressed in the coordinates of the singleton lift. -/
theorem chart_string_domain_single (O : Ot) {e : Fin k → ℂ} (hc : Cp e) (hC : NC O e)
    (i j : Cs.X centreSortJ) :
    StP e 1 (fun _ => (i, j)) = (Dm e i j).submatrix (sL Z₀) (sL Z₀) := by
  rw [chart_string_domain_unit_cut M xfer roots conj keep positive d lxfer hpc R O hc hC,
    chart_domain_unit_cut]
  have h : StP (frobRegAlg R).unit 1 (fun _ => (i, j)) =
      (Dm (frobRegAlg R).unit i j).submatrix (sL Z₀) (sL Z₀) := by
    rw [stringDomainProj, stringDomainProj, wordLeft, leftMulR_unit', Matrix.one_kronecker_one]
    ext ⟨a, u, ⟨⟩⟩ ⟨b, v, ⟨⟩⟩
    rw [liftWordProd_one_right_apply, wordAppend_single_apply, wordAppend_single_apply,
      ite_eq_left rfl, mul_one]
  rw [h]
  rfl

include hper in
/-- Reflection for one pair needs the projection laws only at the right cut. -/
theorem chart_fixed_reflect_pair (O : Ot) (x : Cs.X pieceSort) {e f : Fin k → ℂ}
    (hc : Cp e) (hC : NC O e) (hf : Cp f) (hF : NC O f) (hee : LC e (Pr x) = RC f (Pr x))
    (i j : Cs.X centreSortJ)
    {r : ℂ} (htr : Codes.ptrR (LC e (Pr x)) = r • LA e) (hr : r ≠ 0)
    (hi : Dm f i j * Dm f i j = Dm f i j) (hh : (Dm f i j)ᴴ = Dm f i j) :
    Dm e i j * Dm e i j = Dm e i j ∧ (Dm e i j)ᴴ = Dm e i j := by
  have hp := chart_string_domain_proj_at M xfer roots conj keep positive d lxfer hpc hper R hf 1
    (fun _ => (i, j)) (fun _ => ⟨hi, hh⟩)
  have h := chart_fixed_reflect_word M xfer roots conj keep positive d lxfer hpc hper R O x hc hC hf hF
    hee 1 (fun _ => (i, j)) htr hr hp.1 hp.2
  rw [chart_string_domain_single M xfer roots conj keep positive d lxfer hpc R O hc hC,
    Matrix.submatrix_mul_equiv, Matrix.conjTranspose_submatrix] at h
  exact ⟨Matrix.submatrix_injective (sL Z₀).surjective (sL Z₀).surjective h.1,
    Matrix.submatrix_injective (sL Z₀).surjective (sL Z₀).surjective h.2⟩

end SymPlGH.Paper.Section15Steps
