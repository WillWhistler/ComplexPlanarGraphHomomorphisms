module

public import SymPlGH.Paper.Section15Lemma1572ClauseFive
public import SymPlGH.Paper.Section15Lemma1572ClauseOne

/-!
# Cutting a piece at either end by the partition of the unit

The minimal projections of the numbered algebra of cuts sum to the unit.
Their actions at either end therefore sum to the original piece, and the
left cuts by distinct projections are orthogonal.
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker Classical

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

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
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc

variable {Cs : (jointFamily lxfer Wc).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "G₀" => pieceProj M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "Lc" => leftCut M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "Rc" => rightCut M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "NL" => numLeft M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "NR" => numRight M xfer roots conj keep positive d lxfer hpc R

/-- The cuts under the unit give equal total cuts at the two ends of every
piece, with pairwise orthogonal terms at the left end. -/
theorem mirror_partition (O : OuterOpening (shoreFamily M)) :
    ∃ T : Finset (Fin k → ℂ),
      (∀ e, e ∈ T ↔ IsNumberedCutUnder M xfer roots conj keep positive d lxfer Wc R O (frobRegAlg R).unit e) ∧
      (∀ x : Cs.X pieceSort, (∑ e : ↥T, Lc e.val (G₀ x)) = ∑ e : ↥T, Rc e.val (G₀ x)) ∧
      (∀ (x : Cs.X pieceSort) (i j : ↥T), i ≠ j → Lc i.val (G₀ x) * Lc j.val (G₀ x) = 0) := by
  have hu := (inNumberedC_algebra M xfer roots conj keep positive d lxfer Wc R O).1
  have hp := isRegCentralProj_unit (frobRegAlg_mul_unit R)
  obtain ⟨T, hT, hsum, horth, -⟩ :=
    numbered_cuts_under M xfer roots conj keep positive d lxfer Wc R O hu hp.2.2 hp.2.1
  refine ⟨T, hT, ?_, ?_⟩
  · intro x
    have hs : (∑ i : ↥T, i.val) = (frobRegAlg R).unit :=
      (Finset.sum_attach T id).trans hsum.symm
    have hL := additive_finsum NL (numLeft_zero M xfer roots conj keep positive d lxfer hpc R)
      (numLeft_add M xfer roots conj keep positive d lxfer hpc R) Finset.univ (fun i : ↥T => i.val)
    have hR := additive_finsum NR (numRight_zero M xfer roots conj keep positive d lxfer hpc R)
      (numRight_add M xfer roots conj keep positive d lxfer hpc R) Finset.univ (fun i : ↥T => i.val)
    unfold leftCut rightCut
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← hL, ← hR, hs, numLeft_unit, numRight_unit,
      Matrix.one_mul, Matrix.mul_one]
  · intro x i j hij
    have h := horth i.val i.property j.val j.property (fun he => hij (Subtype.ext he))
    unfold leftCut
    rw [numLeft_pieceProj_comm M xfer roots conj keep positive d lxfer hpc R x i.val,
      Matrix.mul_assoc, ← Matrix.mul_assoc (NL i.val), ← numLeft_prod, h, numLeft_zero,
      Matrix.zero_mul, Matrix.mul_zero]

end SymPlGH.Paper.Section15Steps
