module

public import SymPlGH.Paper.Section15PiecesChartInsertCore
public import SymPlGH.Paper.Section15PiecesChartInsertPass
public import SymPlGH.Paper.Section15PiecesChartInsertExpand

/-!
# Removing the inserted unit on the first letter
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


variable {I H Y V W T : Type} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
    [Fintype Y] [DecidableEq Y] [Fintype V] [Fintype W] [DecidableEq W] [Fintype T] [DecidableEq T]

/-- Inserting a unit in front of a column acts by its numbering entry. -/
theorem chart_insert_head (A : RegAlgebra I ℂ) (hA : A.Assoc)
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0)
    (P : RefPassage I Y ℂ) (hL : P.PassLeft A) (hU : P.PassUnit A)
    (B : H → Matrix Y Y ℂ) (u : H → ℂ) (hB : ∑ l, u l • B l = 1)
    (c : ℂ) (v : I → ℂ) :
    (∑ l, liftChart A P B (fun p => if p.2 = l then u l * c * v p.1 else 0)) =
      c • (leftMulR A v ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  rw [← map_sum]
  have h : (∑ l, fun p : I × H => if p.2 = l then u l * c * v p.1 else 0) = c • chartPure v u := by
    ext p
    simp [chartPure]
    ring
  rw [h, map_smul, liftChart_pure A hA hmu P hL hU, hB, passedSlice_one, Matrix.mul_one]

/-- Regroup a scaled sum by the surviving coordinates. -/
theorem chart_insert_regroup {X : Type} [Fintype X] (r : V → W) (c : V → ℂ)
    (B : W → Matrix X X ℂ) (A : V → Matrix X X ℂ) (K : W → Matrix X X ℂ)
    (h : ∀ w, ∑ t, (if r t = w then c t else 0) • A t = K w) :
    ∑ t, c t • B (r t) * A t = ∑ w, B w * K w := by
  simp only [← h, Matrix.mul_sum, Matrix.mul_smul, Matrix.smul_mul]
  rw [Finset.sum_comm (f := fun w t => (if r t = w then c t else (0 : ℂ)) • (B w * A t))]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end SymPlGH.Paper.Section15Steps

