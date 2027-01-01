module

public import SymPlGH.Paper.Section15PiecesChartUncutSucc
public import SymPlGH.Paper.Section15PiecesT3_1572GapBaseAssembly

/-!
# Moving the first passage through the inserted action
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


variable {I Y T W : Type} [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y]
    [Fintype T] [DecidableEq T] [Fintype W] [DecidableEq W]
variable (c : Matrix (Y × I) (I × Y) ℂ) (hc : c * cᴴ = 1)

set_option quotPrecheck false in
set_option hygiene false in
local notation "It" => (1 : Matrix T T ℂ)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Iy" => (1 : Matrix Y Y ℂ)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ii" => (1 : Matrix I I ℂ)

set_option quotPrecheck false in
set_option hygiene false in
local notation "σ" => Equiv.prodAssoc Y I T

include hc in
/-- Separate an operator on the first wire and one on the numbering wire. -/
theorem chart_insert_sandwich (B : Matrix Y Y ℂ) (A : Matrix I I ℂ) (X : Matrix (I × T) (I × T) ℂ) :
    ((cᴴ * (B ⊗ₖ A) * c) ⊗ₖ It) * afterD c X =
      (cᴴ ⊗ₖ It) * (B ⊗ₖ ((A ⊗ₖ It) * X)).submatrix σ σ * (c ⊗ₖ It) := by
  have hu : (c ⊗ₖ It) * (cᴴ ⊗ₖ It) = 1 := by
    rw [← Matrix.mul_kronecker_mul, hc, Matrix.one_mul, Matrix.one_kronecker_one]
  have hs : (cᴴ * (B ⊗ₖ A) * c) ⊗ₖ It =
      (cᴴ ⊗ₖ It) * ((B ⊗ₖ A) ⊗ₖ It) * (c ⊗ₖ It) := by
    simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hK : ((B ⊗ₖ A) ⊗ₖ It) * (Iy ⊗ₖ X).submatrix σ σ =
      (B ⊗ₖ ((A ⊗ₖ It) * X)).submatrix σ σ := by
    rw [← kron_assoc_submatrix, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  unfold afterD
  rw [hs, Matrix.mul_assoc _ (c ⊗ₖ It), ← Matrix.mul_assoc (c ⊗ₖ It),
    ← Matrix.mul_assoc (c ⊗ₖ It), hu, Matrix.one_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc (cᴴ ⊗ₖ It), hK]

include hc in
/-- The passage of a word can be read one output coordinate at a time. -/
theorem chart_insert_afterP (P : Matrix (Y × W) (W × Y) ℂ)
    (w : W) (K : W → Matrix (I × T) (I × T) ℂ) :
    afterP c P w K = ∑ t, ((cᴴ * (passageBlock P t w ⊗ₖ Ii) * c) ⊗ₖ It) * afterD c (K t) := by
  unfold afterP
  simp only [chart_insert_sandwich c hc, Matrix.one_kronecker_one, Matrix.one_mul,
    gap_submatrix_sum, Matrix.mul_sum, Matrix.sum_mul]

include hc in
/-- The transport of each column gives the transported action on the entire suffix. -/
theorem chart_insert_transport (P : Matrix (Y × W) (W × Y) ℂ)
    (E : Matrix (I × Y) (I × Y) ℂ) (L : W → Matrix (I × Y) (I × Y) ℂ)
    (N : W → Matrix I I ℂ) (K : W → Matrix (I × T) (I × T) ℂ)
    (h : ∀ t, ∑ w, E * L w * (cᴴ * (passageBlock P t w ⊗ₖ Ii) * c) =
      E * (cᴴ * (Iy ⊗ₖ N t) * c)) :
    (E ⊗ₖ It) * (∑ w, (L w ⊗ₖ It) * afterP c P w K) =
      (E ⊗ₖ It) * afterD c (∑ t, (N t ⊗ₖ It) * K t) := by
  have hD : afterD c (∑ t, (N t ⊗ₖ It) * K t) =
      ∑ t, ((cᴴ * (Iy ⊗ₖ N t) * c) ⊗ₖ It) * afterD c (K t) := by
    unfold afterD
    simp only [gap_kron_finsum, gap_submatrix_sum, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    exact (chart_insert_sandwich c hc Iy (N t) (K t)).symm
  rw [hD]
  simp only [chart_insert_afterP c hc, Matrix.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have ht := h t
  simp only [← Matrix.mul_assoc] at ht
  rw [← Matrix.sum_mul, ← gap_finsum_kron, ht]

end SymPlGH.Paper.Section15Steps

