module

public import SymPlGH.Paper.Section15PiecesChartStepSingle

/-!
# Lemma 15.75 · Scalar action from the diagonal of the whole Gram

Complex polarization gives the scalar action on an invariant domain.
The whole Gram commutes with an orthogonal projection whenever its image
in the chart product can be moved from one factor to the other.
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Matrix ComplexOrder
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false

section

variable {I K : Type} [Fintype I]

/-- Polarization on an invariant subspace upgrades the scalar form to a scalar action. -/
theorem chart_scalar_of_invariant (D : Submodule ℂ (I → ℂ)) (G : Matrix I I ℂ) (c : ℂ)
    (hd : ∀ a ∈ D, star a ⬝ᵥ G *ᵥ a = c * (star a ⬝ᵥ a))
    (hi : ∀ a ∈ D, G *ᵥ a ∈ D) :
    ∀ a ∈ D, G *ᵥ a = c • a := by
  classical
  let F := Matrix.toLin' G - c • (LinearMap.id : (I → ℂ) →ₗ[ℂ] (I → ℂ))
  have hzero (a) (ha : a ∈ D) : star a ⬝ᵥ F a = 0 := by
    change star a ⬝ᵥ (G *ᵥ a - c • a) = 0
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hd a ha, sub_self]
  have hsum (a) (ha : a ∈ D) (b) (hb : b ∈ D) :
      star a ⬝ᵥ F b + star b ⬝ᵥ F a = 0 := by
    have h := hzero _ (D.add_mem ha hb)
    rwa [star_add, map_add, add_dotProduct, dotProduct_add, dotProduct_add,
      hzero a ha, hzero b hb, zero_add, add_zero] at h
  have hpair (a) (ha : a ∈ D) (b) (hb : b ∈ D) : star a ⬝ᵥ F b = 0 := by
    have h := hsum _ (D.smul_mem Complex.I ha) b hb
    rw [star_smul, show star Complex.I = -Complex.I from Complex.conj_I,
      map_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      neg_mul, ← mul_neg, ← mul_add] at h
    have hi' := (mul_eq_zero.mp h).resolve_left Complex.I_ne_zero
    have h' := hsum a ha b hb
    linear_combination (h' - hi') / 2
  intro a ha
  have hf : F a ∈ D := D.sub_mem (hi a ha) (D.smul_mem c ha)
  exact sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp (hpair (F a) hf a ha))

/-- For the image of a commuting map, invariance is automatic. -/
theorem chart_scalar_of_comm [DecidableEq I] (P G : Matrix I I ℂ) (c : ℂ)
    (hd : ∀ a ∈ LinearMap.range P.toLin', star a ⬝ᵥ G *ᵥ a = c * (star a ⬝ᵥ a))
    (hcom : G * P = P * G) :
    ∀ a ∈ LinearMap.range P.toLin', G *ᵥ a = c • a := by
  refine chart_scalar_of_invariant _ _ _ hd ?_
  rintro _ ⟨a,rfl⟩
  refine ⟨G *ᵥ a, ?_⟩
  change P *ᵥ (G *ᵥ a) = G *ᵥ (P *ᵥ a)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hcom]

variable [Fintype K]

/-- Moving a projection across the chart product makes the images of its two
complementary spaces orthogonal. Only closure of the image under adjoints is needed. -/
theorem chart_pair_of_balanced (f : (I → ℂ) →ₗ[ℂ] Matrix K K ℂ) (P : Matrix I I ℂ)
    (hi : P * P = P) (hs : ∀ a, ∃ b, f b = (f a)ᴴ)
    (hb : ∀ a b, f (P *ᵥ a) * f b = f a * f (P *ᵥ b)) (a b : I → ℂ) :
    (f (P *ᵥ a))ᴴ * f b = (f a)ᴴ * f (P *ᵥ b) := by
  have h (u v : I → ℂ) : (f (P *ᵥ u))ᴴ * f v = (f (P *ᵥ u))ᴴ * f (P *ᵥ v) := by
    obtain ⟨x,hx⟩ := hs (P *ᵥ u)
    have hfix := hb (P *ᵥ u) x
    rw [Matrix.mulVec_mulVec, hi] at hfix
    rw [← sub_eq_zero, ← Matrix.mul_sub, ← Matrix.self_mul_conjTranspose_mul_eq_zero,
      ← hx, Matrix.mul_sub, hfix, Matrix.mul_assoc, hb x v, ← Matrix.mul_assoc,
      ← hfix, sub_self]
  have hadj := congrArg Matrix.conjTranspose (h b a)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at hadj
  exact (h a b).trans hadj.symm

variable [DecidableEq I]

/-- Commutation of the Gram with multiplication by an orthogonal central idempotent. -/
theorem chart_gram_comm_of_balanced (f : (I → ℂ) →ₗ[ℂ] Matrix K K ℂ) (P : Matrix I I ℂ)
    (hp : P * P = P ∧ Pᴴ = P) (hs : ∀ a, ∃ b, f b = (f a)ᴴ)
    (hb : ∀ a b, f (P *ᵥ a) * f b = f a * f (P *ᵥ b)) :
    (chartLinMatrix f)ᴴ * chartLinMatrix f * P = P * ((chartLinMatrix f)ᴴ * chartLinMatrix f) := by
  refine Matrix.ext_iff_mulVec.mpr fun b => ?_
  suffices h : ∀ a, star a ⬝ᵥ ((chartLinMatrix f)ᴴ * chartLinMatrix f * P) *ᵥ b =
      star a ⬝ᵥ (P * ((chartLinMatrix f)ᴴ * chartLinMatrix f)) *ᵥ b by
    apply sub_eq_zero.mp
    apply dotProduct_star_self_eq_zero.mp
    rw [dotProduct_sub, h, sub_self]
  intro a
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec b P, Matrix.dotProduct_mulVec _ P, ← hp.2,
    ← Matrix.star_mulVec, chart_gram_trace, chart_gram_trace, chart_pair_of_balanced f P hp.1 hs hb, hp.2]

end

open scoped Classical
open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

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
local notation "Gr" => pieceChartGram₀ M xfer roots conj keep positive d lxfer hpc R x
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

include hc hC in
/-- A scalar diagonal suffices once the whole Gram commutes with the chart projection. -/
theorem chart_step_single_of_comm (hProj : Pcut * Pcut = Pcut ∧ (Pcut)ᴴ = Pcut)
    (hs : ∃ c : ℂ, ∀ a ∈ D₀, star a ⬝ᵥ Gr *ᵥ a = c * (star a ⬝ᵥ a))
    (ha : ∃ a ∈ D₀, Chₑ e G₀ a ≠ 0)
    (hsurj : ∀ T ∈ CA, ∃ a ∈ D₀, Chₑ e G₀ a = T)
    (hcom : Gr * Pcut = Pcut * Gr) :
    ∃ c : ℂ, c ≠ 0 ∧ chartClosedGram Bsl Ecut = c • Pcut := by
  obtain ⟨c, hd⟩ := hs
  exact chart_step_single_of_active M xfer roots conj keep positive d lxfer hpc R x hc hC i j hProj
    ⟨c, chart_scalar_of_comm Pcut Gr c hd hcom⟩ ha hsurj

end SymPlGH.Paper.Section15Steps
