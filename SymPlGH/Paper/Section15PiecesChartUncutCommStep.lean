module

public import SymPlGH.Paper.Section15PiecesT2_1572StringChartStep

/-!
# Lemma 15.75 · Commutation under one more step of a string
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


set_option maxHeartbeats 800000 in
/-- Commutation of the compressed first piece and the compressed tail with the successive
action, given commutation on each factor and across the intervening passage. -/
theorem chart_uncut_cons_comm {H W Λ Y T Z : Type}
    [Fintype H] [Fintype W] [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y]
    [Fintype T] [DecidableEq T] [Fintype Z]
    (e : Z ≃ (Λ × Y) × T) (c : Matrix (Y × Λ) (Λ × Y) ℂ)
    (hc : cᴴ * c = 1 ∧ c * cᴴ = 1)
    (P : Matrix (Y × W) (W × Y) ℂ)
    (g : Matrix ((Λ × Y) × T) ((Λ × Y) × T) ℂ) (S : Matrix (Λ × T) (Λ × T) ℂ)
    (B : H → W → Matrix ((Λ × Y) × T) ((Λ × Y) × T) ℂ)
    (K : W → Matrix (Λ × T) (Λ × T) ℂ)
    (hX : ∀ l w, B l w * afterD c S = afterD c S * B l w ∧ g * B l w = B l w * g)
    (hG : ∀ w, g * afterP c P w K = afterP c P w K * g)
    (hK : ∀ w, S * K w = K w * S) :
    (g * afterD c S).submatrix e e * (∑ l, ∑ w, B l w * afterP c P w K).submatrix e e =
      (∑ l, ∑ w, B l w * afterP c P w K).submatrix e e * (g * afterD c S).submatrix e e := by
  have h1 : afterD c (1 : Matrix (Λ × T) (Λ × T) ℂ) = 1 := by
    rw [afterD, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv, Matrix.mul_one,
      ← Matrix.mul_kronecker_mul, hc.1, Matrix.mul_one, Matrix.one_kronecker_one]
  have hS (w : W) : afterD c S * afterP c P w K = afterP c P w K * afterD c S := by
    have h := afterD_afterP_afterD c hc.2 P w K S 1
    have h' := afterD_afterP_afterD c hc.2 P w K 1 S
    simp only [h1, Matrix.one_mul, Matrix.mul_one, hK] at h h'
    exact h.trans h'.symm
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  refine congrArg (fun M : Matrix ((Λ × Y) × T) ((Λ × Y) × T) ℂ => M.submatrix e e) ?_
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun w _ => ?_
  obtain ⟨hB,hg⟩ := hX l w
  exact (Commute.mul_left (show Commute g (B l w * afterP c P w K) from
    Commute.mul_right hg (hG w)) (Commute.mul_right hB.symm (hS w))).eq

end SymPlGH.Paper.Section15Steps

