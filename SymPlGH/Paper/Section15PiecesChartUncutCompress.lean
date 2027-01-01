module

public import SymPlGH.Paper.Section15PiecesT2_1572StringChartStep

/-!
# Lemma 15.75 · The two exterior projections suffice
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


set_option maxHeartbeats 700000 in
/-- Remove the inner cuts from both the first coefficient and the passed tail while
retaining the same two exterior cuts. -/
theorem chart_uncut_compress {H W Λ Y T Z : Type}
    [Fintype H] [Fintype W] [DecidableEq W] [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y]
    [Fintype T] [DecidableEq T] [Fintype Z]
    (e : Z ≃ (Λ × Y) × T) (c : Matrix (Y × Λ) (Λ × Y) ℂ) (hc : c * cᴴ = 1)
    (P : Matrix (Y × W) (W × Y) ℂ)
    (g : Matrix ((Λ × Y) × T) ((Λ × Y) × T) ℂ) (S : Matrix (Λ × T) (Λ × T) ℂ)
    (A B : H → W → Matrix ((Λ × Y) × T) ((Λ × Y) × T) ℂ)
    (K K' : W → Matrix (Λ × T) (Λ × T) ℂ)
    (hg : g * g = g) (hgd : g * afterD c S = afterD c S * g)
    (hX : ∀ l w, B l w * afterD c S = afterD c S * B l w ∧ g * B l w = B l w * g ∧
      A l w = g * B l w * g)
    (hK : ∀ w, S * K w * S = S * K' w * S) :
    (g * afterD c S).submatrix e e *
        (∑ l, ∑ w, A l w * afterP c P w K).submatrix e e * (g * afterD c S).submatrix e e =
      (g * afterD c S).submatrix e e *
        (∑ l, ∑ w, B l w * afterP c P w K').submatrix e e * (g * afterD c S).submatrix e e := by
  simp only [Matrix.submatrix_mul_equiv]
  refine congrArg (fun M : Matrix ((Λ × Y) × T) ((Λ × Y) × T) ℂ => M.submatrix e e) ?_
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun w _ => ?_
  obtain ⟨hxd, hgx, hLC⟩ := hX l w
  rw [hLC, (cut_term g _ _ (afterP c P w K) hg hgd hxd hgx).1,
    (cut_term g _ _ (afterP c P w K') hg hgd hxd hgx).2, afterD_afterP_afterD c hc,
    afterD_afterP_afterD c hc, funext hK]

end SymPlGH.Paper.Section15Steps

