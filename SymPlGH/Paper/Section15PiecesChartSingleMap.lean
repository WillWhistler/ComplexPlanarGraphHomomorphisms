module

public import SymPlGH.Paper.Section15PiecesChartSingleReal
public import SymPlGH.Paper.Section15PiecesChartSinglePass
public import SymPlGH.Paper.Section15PiecesChartSingleCross
public import SymPlGH.Paper.Section15PiecesChartSingleProd

/-!
# Singleton maps in the calculus at a cut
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
  (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer Wc
set_option quotPrecheck false in
set_option hygiene false in
local notation "Obj" => LiftObj M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "Wd" => wordL M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "sW" => chartSingleWord M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "sL" => chartSingleLift M xfer roots conj keep positive d hpc k
set_option quotPrecheck false in
set_option hygiene false in
local notation "sP" => chartPairLift M xfer roots conj keep positive d hpc k

/-- A map of two objects is a map of the corresponding one-letter words.
In particular it supplies a generator of the calculus at every cut. -/
theorem chartSingle_map (B B' : Obj) (f : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ)
    (hf : IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R (B := B) (B' := B') f) :
    IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R
      (U := [B]) (U' := [B']) (f.submatrix (sL B') (sL B)) := by
  obtain ⟨hrl, hL, hR, hP⟩ := hf
  refine ⟨chartSingle_real M xfer roots conj keep positive d lxfer hpc hper R B B' f hrl, ?_, ?_, ?_⟩
  · intro z
    rw [chartSingle_left, chartSingle_left, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hL]
  · intro z
    rw [chartSingle_right, chartSingle_right, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hR]
  · intro Z
    rw [chartSingle_cross, chartSingle_cross, chartSingle_prod_left, chartSingle_prod_right,
      Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hP]

/-- Restriction to a cut gives a map of the calculus in the actual words. -/
theorem chartSingle_mem (B B' : Obj) (f : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ)
    (hf : IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R (B := B) (B' := B') f)
    (e : Fin k → ℂ) :
    (liftLeft M xfer roots conj keep positive d lxfer hpc R B' e * f).submatrix (sL B') (sL B) ∈
      (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [B] [B'] := by
  apply Submodule.subset_span
  refine ⟨_, chartSingle_map M xfer roots conj keep positive d lxfer hpc hper R B B' f hf, ?_⟩
  rw [chartSingle_left, Matrix.submatrix_mul_equiv]
end SymPlGH.Paper.Section15Steps

