module

public import SymPlGH.Paper.Section15PiecesChartStepPhysical
public import SymPlGH.Paper.Section15PiecesChartStringGramStep
public import SymPlGH.Paper.Section15PiecesChartStringDomainProj
public import SymPlGH.Paper.Section15PiecesChartGramTrace

/-!
# Lemma 15.75 · Factorization and inner products for the physical string chart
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

private theorem chart_gram_range_laws {I K : Type} [Fintype I] [DecidableEq I] [Fintype K]
    (f : (I → ℂ) →ₗ[ℂ] Matrix K K ℂ) (P : Matrix I I ℂ) {c : ℂ}
    (hg : (chartLinMatrix f)ᴴ * chartLinMatrix f = c • P) (hi : P * P = P) :
    (∀ v, f (P *ᵥ v) = f v) ∧
      ∀ v ∈ LinearMap.range (Matrix.toLin' P), ∀ w ∈ LinearMap.range (Matrix.toLin' P),
        Matrix.trace ((f v)ᴴ * f w) = c * (star v ⬝ᵥ w) := by
  constructor
  · intro v
    apply sub_eq_zero.mp
    rw [← map_sub, ← Matrix.trace_conjTranspose_mul_self_eq_zero_iff, ← chart_gram_trace,
      hg, Matrix.smul_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hi, sub_self,
      smul_zero, dotProduct_zero]
  · rintro v _ w ⟨x, rfl⟩
    change Matrix.trace ((f v)ᴴ * f (P *ᵥ x)) = c * (star v ⬝ᵥ (P *ᵥ x))
    rw [← chart_gram_trace, hg, Matrix.smul_mulVec, Matrix.mulVec_mulVec, hi, dotProduct_smul,
      smul_eq_mul]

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
set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "U₀" => bundleJointCarrier lxfer Wc Z₀

variable {Cs : (jointFamily lxfer Wc).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "PS" => pieceString M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "Ch" => pieceStringChart M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "StD" => stringDomain M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "StP" => stringDomainProj M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "Tn" => fun n => strType q (doubledWord n)
set_option quotPrecheck false in
set_option hygiene false in
local notation "ChL" => pieceStringChartLinear M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "Gr" => chartStringGram M xfer roots conj keep positive d lxfer hpc R
set_option quotPrecheck false in
set_option hygiene false in
local notation "IdT" => fun e xs => (leftMulR (frobRegAlg R) e ⊗ₖ
  (1 : Matrix ((Tn) (List.length xs)) ((Tn) (List.length xs)) ℂ)) * PS xs

variable {e : Fin k → ℂ}
  (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
  (he : leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (Z₀).L (Z₀).L ℂ) =
    SymPlGH.Paper.numberedRightAct (frobRegAlg R) (frobRefPass R (U₀)) e)
  (xs : List (Cs.X pieceSort))

include hc he in
/-- The closure computed by the string recursion is the Gram operator of the physical chart. -/
theorem chart_string_gram_matrix :
    (chartLinMatrix (ChL e xs))ᴴ * chartLinMatrix (ChL e xs) = Gr e xs := by
  ext a b
  rw [chartLinMatrix_gram]
  exact chart_string_gram_basis M xfer roots conj keep positive d lxfer hpc R hc he xs a b

variable (p : Fin xs.length → Cs.X centreSortJ × Cs.X centreSortJ) {c : ℂ}
  (hg : Gr e xs = c • StP e xs.length p)
  (hi : StP e xs.length p * StP e xs.length p = StP e xs.length p)

include hc he hg hi in
/-- The chart factors through the domain projection. The scalar in its Gram
determines the trace pairing on the range, even when the scalar vanishes. -/
theorem chart_string_gram_consequences :
    (∀ v : LL k (zw xs.length) → ℂ, Ch e xs (StP e xs.length p *ᵥ v) = Ch e xs v) ∧
      ∀ v ∈ StD e xs.length p, ∀ w ∈ StD e xs.length p,
        Matrix.trace ((Ch e xs v)ᴴ * Ch e xs w) = c * (star v ⬝ᵥ w) := by
  exact chart_gram_range_laws (ChL e xs) (StP e xs.length p)
    ((chart_string_gram_matrix M xfer roots conj keep positive d lxfer hpc R hc he xs).trans hg) hi

include hc he hg hi in
/-- A vector representing the physical identity gives the normalized inner product
after projecting it to the domain. Nonzero trace ensures the projected unit has nonzero norm. -/
theorem chart_string_gram_normalized (u : LL k (zw xs.length) → ℂ)
    (hunit : Ch e xs u = (IdT) e xs) (htr : Matrix.trace ((IdT) e xs) ≠ 0) :
    (star (StP e xs.length p *ᵥ u) ⬝ᵥ (StP e xs.length p *ᵥ u) ≠ 0) ∧
      ∀ v ∈ StD e xs.length p, ∀ w ∈ StD e xs.length p,
        (star (StP e xs.length p *ᵥ u) ⬝ᵥ (StP e xs.length p *ᵥ u)) *
          Matrix.trace ((Ch e xs v)ᴴ * Ch e xs w) =
          Matrix.trace ((IdT) e xs) * (star v ⬝ᵥ w) := by
  obtain ⟨hfac, hip⟩ := chart_string_gram_consequences M xfer roots conj keep positive d lxfer hpc
    R hc he xs p hg hi
  have hmem : StP e xs.length p *ᵥ u ∈ StD e xs.length p := ⟨u, rfl⟩
  have hstar : ((IdT) e xs)ᴴ = (IdT) e xs := by
    dsimp only
    rw [Matrix.conjTranspose_mul, chart_string_piece_herm,
      chart_string_cut_herm M xfer roots conj keep positive d lxfer hpc R hc xs,
      chart_pieceString_leftLinear]
  have hs := (chart_string_supported M xfer roots conj keep positive d lxfer hpc R hc he xs u).1
  rw [hunit] at hs
  have hu := hip _ hmem _ hmem
  rw [hfac, hunit, hstar, hs] at hu
  constructor
  · intro hz
    exact htr (hu.trans (by rw [hz, mul_zero]))
  · intro v hv w hw
    rw [hip v hv w hw, hu, ← mul_assoc, mul_comm _ c]

end SymPlGH.Paper.Section15Steps
