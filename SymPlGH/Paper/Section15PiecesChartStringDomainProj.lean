module

public import SymPlGH.Paper.Section15Lemma1575AssemblyDefsE
public import SymPlGH.Paper.Section15ChartDomainCalc
public import SymPlGH.Paper.Section15PiecesT2_1572CalcProd

/-!
# The projection onto the domain of a string of charts

For a central projection, each cut one-letter map commutes with the two
actions. The interchange law makes the two factors in the product of
projections commute, so the product is again an orthogonal projection.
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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Obj" => LiftObj M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "sL" => chartSingleLift M xfer roots conj keep positive d hpc k

set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LP" => liftWordProd M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "DP" => stringDomainProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Qd" => chartDomainProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordLeft M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "WR" => wordRight M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Kc" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "WC" => liftWordCarrier M xfer roots conj keep positive d lxfer hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "CP" => carriedPast M xfer roots conj keep positive d lxfer hpc R

variable {e : Fin k → ℂ}

private theorem chart_domain_central (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (U : List Obj) (z : Fin k → ℂ) : WL U e * WL U z = WL U z * WL U e := by
  unfold wordLeft
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← leftMulR_regAlgProd _ (frobRegAlg_assoc R),
    ← leftMulR_regAlgProd _ (frobRegAlg_assoc R), regAlgProd_comm_of_central hc.1]

private theorem chart_domain_linear (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (U : List Obj) (T : Matrix (LL k U) (LL k U) ℂ) (hT : T ∈ (Kc e).maps U U) :
    (∀ z, T * WL U z = WL U z * T) ∧ (∀ w, T * WR U w = WR U w * T) := by
  simp only [cutLiftCalc] at hT
  induction hT using Submodule.span_induction with
  | mem T h =>
    obtain ⟨g, hg, rfl⟩ := h
    constructor
    · intro z
      rw [Matrix.mul_assoc, hg.2.1, ← Matrix.mul_assoc,
        chart_domain_central M xfer roots conj keep positive d lxfer hpc R hc U z, Matrix.mul_assoc]
    · intro w
      rw [Matrix.mul_assoc, hg.2.2.1, ← Matrix.mul_assoc, wordLeft_wordRight_comm, Matrix.mul_assoc]
  | zero => constructor <;> intro z <;> rw [Matrix.zero_mul, Matrix.mul_zero]
  | add f g _ _ hf hg =>
    constructor
    · intro z
      rw [Matrix.add_mul, Matrix.mul_add, hf.1, hg.1]
    · intro w
      rw [Matrix.add_mul, Matrix.mul_add, hf.2, hg.2]
  | smul c f _ hf =>
    constructor
    · intro z
      rw [Matrix.smul_mul, Matrix.mul_smul, hf.1]
    · intro w
      rw [Matrix.smul_mul, Matrix.mul_smul, hf.2]

private theorem chart_domain_prod_proj (U V : List Obj)
    (f : Matrix (LL k U) (LL k U) ℂ) (g : Matrix (LL k V) (LL k V) ℂ)
    (hff : f * f = f) (hfa : fᴴ = f)
    (hfl : ∀ z, f * WL U z = WL U z * f) (hfr : ∀ w, f * WR U w = WR U w * f)
    (hgg : g * g = g) (hga : gᴴ = g) (hgl : ∀ z, g * WL V z = WL V z * g) :
    LP f g * LP f g = LP f g ∧ (LP f g)ᴴ = LP f g ∧
    ∀ z, LP f g * WL (U ++ V) z = WL (U ++ V) z * LP f g := by
  refine ⟨?_, ?_, liftWordProd_wordLeft M xfer roots conj keep positive d lxfer hpc R hfl hfr hgl⟩
  · rw [← liftWordProd_mul M xfer roots conj keep positive d lxfer hpc R f f g g hfr hgl, hff, hgg]
  · have hcomm := kron_mul_carriedPast M xfer roots conj keep positive d lxfer hpc R
      (WC U) (WC U) f hfr g hgl
    have hg : (CP (WC U) g)ᴴ = CP (WC U) g :=
      (passOver_conjTranspose (c := R.carrierPass (WC U)) g).trans (congrArg (fun b => CP (WC U) b) hga)
    unfold liftWordProd
    rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, hfa, hg, hcomm]

include hper in
private theorem chart_domain_aux (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (n : ℕ) (p : Fin n → Cs.X centreSortJ × Cs.X centreSortJ)
    (hp : ∀ t : Fin n, Qd e (p t).1 (p t).2 * Qd e (p t).1 (p t).2 = Qd e (p t).1 (p t).2 ∧
      (Qd e (p t).1 (p t).2)ᴴ = Qd e (p t).1 (p t).2) :
    DP e n p * DP e n p = DP e n p ∧ (DP e n p)ᴴ = DP e n p ∧
    ∀ z, DP e n p * WL (zw n) z = WL (zw n) z * DP e n p := by
  induction n with
  | zero =>
    refine ⟨wordLeft_idem M xfer roots conj keep positive d lxfer hpc R hc.2.1 [], ?_,
      chart_domain_central M xfer roots conj keep positive d lxfer hpc R hc []⟩
    change (WL [] e)ᴴ = WL [] e
    unfold wordLeft
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, frobRegAlg_leftMulR_adj, hc.2.2]
  | succ n ih =>
    obtain ⟨hgg, hga, hgl⟩ := ih (fun t => p t.succ) (fun t => hp t.succ)
    let f := (Qd e (p 0).1 (p 0).2).submatrix (sL Z₀) (sL Z₀)
    obtain ⟨hfl, hfr⟩ := chart_domain_linear M xfer roots conj keep positive d lxfer hpc hper R hc [Z₀] f
      (chartDomainProj_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e (p 0).1 (p 0).2)
    refine chart_domain_prod_proj M xfer roots conj keep positive d lxfer hpc R [Z₀] (zw n) f
      (DP e n fun t => p t.succ) ?_ ?_ hfl hfr hgg hga hgl
    · unfold f
      rw [Matrix.submatrix_mul_equiv, (hp 0).1]
    · unfold f
      rw [Matrix.conjTranspose_submatrix, (hp 0).2]

include hper in
/-- A string of orthogonal one-letter domain projections is an orthogonal projection.
Only the chosen pairs need to satisfy the one-letter hypotheses. -/
theorem chart_string_domain_proj_at (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (n : ℕ) (p : Fin n → Cs.X centreSortJ × Cs.X centreSortJ)
    (hp : ∀ t : Fin n, Qd e (p t).1 (p t).2 * Qd e (p t).1 (p t).2 = Qd e (p t).1 (p t).2 ∧
      (Qd e (p t).1 (p t).2)ᴴ = Qd e (p t).1 (p t).2) :
    DP e n p * DP e n p = DP e n p ∧ (DP e n p)ᴴ = DP e n p := by
  obtain ⟨hi, ha, _⟩ := chart_domain_aux M xfer roots conj keep positive d lxfer hpc hper R hc n p hp
  exact ⟨hi, ha⟩

include hper in
/-- The domain of any string is given by an orthogonal projection when this holds for all letters. -/
theorem chart_string_domain_proj (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hproj : ∀ i j, Qd e i j * Qd e i j = Qd e i j ∧ (Qd e i j)ᴴ = Qd e i j)
    (n : ℕ) (p : Fin n → Cs.X centreSortJ × Cs.X centreSortJ) :
    DP e n p * DP e n p = DP e n p ∧ (DP e n p)ᴴ = DP e n p :=
  chart_string_domain_proj_at M xfer roots conj keep positive d lxfer hpc hper R hc n p (fun t => hproj (p t).1 (p t).2)

end SymPlGH.Paper.Section15Steps
