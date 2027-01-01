module

public import SymPlGH.Core.LabelledPathMatrixProduct
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Trace of a labelled cyclic contraction

The slots are occurrences, so equal matrix labels do not merge
their factors. Closing the ordered path identifies the final
colour with the first, including for a one-slot loop.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom.PathPower
open scoped BigOperators

/-- The next occurrence, with the last returning to the first. -/
def labelledCycleNext (n : ℕ) (edge : Fin (n+1)) : Fin (n+1) :=
  if h : edge.val = n then 0 else ⟨edge.val+1,by omega⟩

private theorem labelledCycle_source {C : Type} (n : ℕ)
    (colours : Fin (n+1) → C) (edge : Fin (n+1)) :
    sourceColor n (colours 0) (fun i => colours i.succ) edge = colours edge := by
  by_cases first : edge.val = 0
  · have atFirst : edge = 0 := Fin.ext first
    subst edge
    simp [sourceColor]
  · have successor : (⟨edge.val-1,by omega⟩ : Fin n).succ = edge := by
      apply Fin.ext
      simp only [Fin.val_succ]
      omega
    simp [sourceColor,first,successor]

private theorem labelledCycle_target {C : Type} (n : ℕ)
    (colours : Fin (n+1) → C) (edge : Fin (n+1)) :
    targetColor n (colours 0) (fun i => colours i.succ) edge =
      colours (labelledCycleNext n edge) := by
  by_cases last : edge.val = n <;> simp [targetColor,labelledCycleNext,last]

variable {C K : Type} [Fintype C] [DecidableEq C] [CommSemiring K]

/-- The literal ordered nonempty product agrees with the path transfer. -/
theorem labelledPathProduct_eq_listProd (n : ℕ) (W : Fin (n+1) → Matrix C C K) :
    labelledPathProduct n W = (List.ofFn W).prod := by
  induction n with
  | zero => simp [labelledPathProduct,List.ofFn_succ]
  | succ n ih => rw [labelledPathProduct,List.ofFn_succ,List.prod_cons,← ih]

/-- Integrating the paired legs in the cyclic order reads the
trace of the product of the original matrices. -/
theorem labelledCycleContraction_eq_trace (n : ℕ) (W : Fin (n+1) → Matrix C C K) :
    (∑ colours : Fin (n+1) → C,
      ∏ i : Fin (n+1), W i (colours i) (colours (labelledCycleNext n i))) =
      Matrix.trace ((List.ofFn W).prod) := by
  rw [← labelledPathProduct_eq_listProd,Matrix.trace]
  calc
    _ = ∑ colours : Fin (n+1) → C, labelledPathWeight n W (colours 0) (colours 0)
        (fun i => colours i.succ) := by
      apply Finset.sum_congr rfl
      intro colours _
      unfold labelledPathWeight
      apply Finset.prod_congr rfl
      intro i _
      rw [labelledCycle_source,labelledCycle_target]
    _ = ∑ pair : C × (Fin n → C), labelledPathWeight n W pair.1 pair.1 pair.2 := by
      apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => C)).symm
      intro colours
      rfl
    _ = ∑ x : C, (labelledPathProduct n W) x x := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro x _
      exact sum_labelledPathWeight n W x x

end SymPlGH
