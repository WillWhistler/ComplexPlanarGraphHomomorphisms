module

public import SymPlGH.Paper.Section15PiecesChartStepDefs
public import SymPlGH.Paper.Section15PiecesChartGramNaturality
public import SymPlGH.Paper.Section15PiecesChartOnScalar

/-!
# Lemma 15.75 · The first closed Gram on an active pair

The end cut moves to the input of the whole chart. Every input gives the same chart
as some vector of the selected domain. Self-adjointness then extends the scalar
action on that domain to a scalar multiple of its orthogonal projection.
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

/-- An operator on the numbering wire passes to the input of the Gram. -/
theorem chartClosedGram_mul_kron {U H Y : Type} [Fintype U] [DecidableEq U]
    [Fintype H] [DecidableEq H] [Fintype Y] [DecidableEq Y] (B : Matrix Y (H × Y) ℂ)
    (F : Matrix (U × Y) (U × Y) ℂ) (L : Matrix U U ℂ) :
    chartClosedGram B (F * (L ⊗ₖ (1 : Matrix Y Y ℂ))) =
      chartClosedGram B F * (L ⊗ₖ (1 : Matrix H H ℂ)) := by
  unfold chartClosedGram
  rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (L ⊗ₖ _), chartActBeside_intertwine,
    ← Matrix.mul_assoc]
  exact ptrR_mul_kron_one ((chartActBeside U B)ᴴ * F * chartActBeside U B) (L ⊗ₖ (1 : Matrix H H ℂ))

private theorem chart_step_gram_projection {D K : Type} [Fintype D] [DecidableEq D] [Fintype K]
    (f : (D → ℂ) →ₗ[ℂ] Matrix K K ℂ) (P G L : Matrix D D ℂ) (c : ℂ)
    (hp : P * P = P ∧ Pᴴ = P) (hg : Gᴴ = G)
    (hwhole : G = (chartLinMatrix f)ᴴ * chartLinMatrix f * L)
    (hsub : G * P = c • P)
    (hon : ∀ a, ∃ b, f (L *ᵥ (P *ᵥ b)) = f (L *ᵥ a)) :
    G = c • P := by
  have h : P * G = G := by
    refine Matrix.ext_iff_mulVec.mpr fun a => ?_
    obtain ⟨b, hb⟩ := hon a
    rw [← chartLinMatrix_apply, ← chartLinMatrix_apply] at hb
    have hv : chartLinMatrix f *ᵥ (L *ᵥ (P *ᵥ b)) = chartLinMatrix f *ᵥ (L *ᵥ a) := by
      funext ⟨i,j⟩
      exact congrFun (congrFun hb i) j
    have ha : G *ᵥ a = G *ᵥ (P *ᵥ b) := by
      rw [hwhole]
      simp only [← Matrix.mulVec_mulVec, hv]
    rw [← Matrix.mulVec_mulVec, ha, Matrix.mulVec_mulVec b G P, hsub, Matrix.smul_mulVec,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, hp.1]
  have h' := congrArg Matrix.conjTranspose h
  rw [Matrix.conjTranspose_mul, hg, hp.2, hsub] at h'
  exact h'.symm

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
local notation "B₀" => chartAction M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "DW" => strType q [false, true]

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc
variable (x : Cs.X pieceSort)
set_option quotPrecheck false in
set_option hygiene false in
local notation "G₀" => pieceProj M xfer roots conj keep positive d lxfer hpc R x
set_option quotPrecheck false in
set_option hygiene false in
local notation "Ch" => pieceChartWhole M xfer roots conj keep positive d lxfer hpc R x
set_option quotPrecheck false in
set_option hygiene false in
local notation "Gr" => pieceChartGram₀ M xfer roots conj keep positive d lxfer hpc R x
set_option quotPrecheck false in
set_option hygiene false in
local notation "L₀" => liftLeft M xfer roots conj keep positive d lxfer hpc R Z₀
set_option quotPrecheck false in
set_option hygiene false in
local notation "Chₑ" => pieceChartN M xfer roots conj keep positive d lxfer hpc R

variable {e : Fin k → ℂ} (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
  {O : OuterOpening (shoreFamily M)}
  (hC : InNumberedC M xfer roots conj keep positive d lxfer Wc R O e)

variable (i j : Cs.X centreSortJ)
set_option quotPrecheck false in
set_option hygiene false in
local notation "D₀" => chartDomain M xfer roots conj keep positive d lxfer hpc R e i j
set_option quotPrecheck false in
set_option hygiene false in
local notation "Pcut" => chartDomainProj M xfer roots conj keep positive d lxfer hpc R e i j
set_option quotPrecheck false in
set_option hygiene false in
local notation "Ecut" => leftCut M xfer roots conj keep positive d lxfer hpc R e G₀
local notation "CA" => cutPieceAlgebra M xfer roots conj keep positive d lxfer hpc R e G₀
local notation "Bsl" => chartSliceArray (chartSlices M xfer roots conj keep positive d hpc)

/-- Closing the chart after the end cut projects the input of the whole Gram. -/
theorem chart_step_single_cut :
    chartClosedGram Bsl Ecut = Gr * L₀ e := by
  change chartClosedGram B₀ Ecut = _
  rw [leftCut, numLeft_pieceProj_comm, numLeft, chartClosedGram_mul_kron]
  rfl

include hc hC in
set_option maxHeartbeats 660000 in
/-- Surjectivity from one domain makes its scalar action determine the full cut Gram. -/
theorem chart_step_single_eq (hProj : Pcut * Pcut = Pcut ∧ (Pcut)ᴴ = Pcut)
    {c : ℂ} (hsub : ∀ a ∈ D₀, Gr *ᵥ a = c • a)
    (hsurj : ∀ T ∈ CA, ∃ a ∈ D₀, Chₑ e G₀ a = T) :
    chartClosedGram Bsl Ecut = c • Pcut := by
  have hcut := chart_step_single_cut M xfer roots conj keep positive d lxfer hpc R x (e := e)
  refine chart_step_gram_projection Ch Pcut _ (L₀ e) c hProj ?_ ?_ ?_ ?_
  · rw [← chartClosedGram_adj]
    unfold leftCut
    rw [Matrix.conjTranspose_mul, pieceProj_herm, numLeft_pieceProj_comm]
    unfold numLeft
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, frobRegAlg_leftMulR_adj, hc.2.2]
  · rw [pieceChartWhole_gram, hcut]
  · have hL : L₀ e * Pcut = Pcut :=
      chartDomainProj_left M xfer roots conj keep positive d lxfer hpc R hc i j
    rw [hcut, Matrix.mul_assoc, hL]
    refine Matrix.ext_iff_mulVec.mpr fun a => ?_
    rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec]
    exact hsub _ ⟨a, rfl⟩
  · intro a
    have he := chart_cut_agree M xfer roots conj keep positive d lxfer hpc R hC
    have ha := pieceChartN_mem_cutPieceAlgebra M xfer roots conj keep positive d lxfer hpc R hc x
      (pieceProj_numRight_comm M xfer roots conj keep positive d lxfer hpc R x) a
    obtain ⟨_, ⟨b, rfl⟩, hb⟩ := hsurj _ ha
    refine ⟨b, ?_⟩
    rw [pieceChartN_eq_whole_left M xfer roots conj keep positive d lxfer hpc R x hc he,
      pieceChartN_eq_whole_left M xfer roots conj keep positive d lxfer hpc R x hc he] at hb
    exact hb

include hc hC in
/-- The first Gram on the full chart input is a nonzero multiple of the active projection. -/
theorem chart_step_single (hProj : Pcut * Pcut = Pcut ∧ (Pcut)ᴴ = Pcut)
    (hsub : ∃ c : ℂ, c ≠ 0 ∧ ∀ a ∈ D₀, Gr *ᵥ a = c • a)
    (hsurj : ∀ T ∈ CA, ∃ a ∈ D₀, Chₑ e G₀ a = T) :
    ∃ c : ℂ, c ≠ 0 ∧ chartClosedGram Bsl Ecut = c • Pcut := by
  obtain ⟨c, hn, hs⟩ := hsub
  exact ⟨c, hn, chart_step_single_eq M xfer roots conj keep positive d lxfer hpc R x hc hC i j hProj hs hsurj⟩

include hc hC in
/-- Activity supplies the nonvanishing of the scalar on the selected domain. -/
theorem chart_step_single_of_active (hProj : Pcut * Pcut = Pcut ∧ (Pcut)ᴴ = Pcut)
    (hsub : ∃ c : ℂ, ∀ a ∈ D₀, Gr *ᵥ a = c • a)
    (ha : ∃ a ∈ D₀, Chₑ e G₀ a ≠ 0)
    (hsurj : ∀ T ∈ CA, ∃ a ∈ D₀, Chₑ e G₀ a = T) :
    ∃ c : ℂ, c ≠ 0 ∧ chartClosedGram Bsl Ecut = c • Pcut := by
  obtain ⟨c, hs⟩ := hsub
  refine chart_step_single M xfer roots conj keep positive d lxfer hpc R x hc hC i j hProj ⟨c, ?_, hs⟩ hsurj
  obtain ⟨a, hmem, hn⟩ := ha
  intro hz
  have he := chart_cut_agree M xfer roots conj keep positive d lxfer hpc R hC
  have h := pieceChartOn_gram M xfer roots conj keep positive d lxfer hpc R x hc he i j ⟨a,hmem⟩ ⟨a,hmem⟩
  change ((Chₑ e G₀ a)ᴴ * Chₑ e G₀ a).trace = star a ⬝ᵥ Gr *ᵥ a at h
  rw [hs a hmem, hz, zero_smul, dotProduct_zero] at h
  exact hn (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h)

end SymPlGH.Paper.Section15Steps
