module

public import SymPlGH.Bridge.Palette.PaletteOppositeParallelBundle

/-!
# A planar bundle attached to a fixed-state hub

If every positive hub port is pinned to one state, each of the
consecutive bundle closures has exactly one surviving internal label.
The resulting negative tensor is the original fan with those ports
set to the hub state, multiplied by the fixed-state condition on the
remaining positive ports.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical BigOperators

variable {F : Type} [Field F] {d : ℕ}

/-- The unit-weight all-equal tensor. -/
def constantCopyBoundary (n : ℕ) :
    (Fin n → Domain d) → F :=
  fun assignment =>
    if ∃ state : Domain d, assignment = (fun _ => state)
    then 1 else 0

/-- Finite bundle contraction commutes with a finite sum of source
tensors. -/
theorem parallelBundleContract_sum
    {I : Type} [Fintype I] (a b : ℕ) :
    ∀ (m : ℕ)
      (tensors : I → (Fin ((a+m)+(b+m)) → Domain d) → F)
      (assignment : Fin (a+b) → Domain d),
      parallelBundleContract a b m
        (fun input => ∑ i : I, tensors i input) assignment =
      ∑ i : I,
        parallelBundleContract a b m (tensors i) assignment := by
  intro m
  induction m with
  | zero =>
      intro tensors assignment
      rfl
  | succ m ih =>
      intro tensors assignment
      let next : I →
          (Fin ((a+m)+(b+m)) → Domain d) → F :=
        fun i current =>
          ∑ x : Domain d,
            tensors i (Fin.append
              (Fin.snoc (current ∘ Fin.castAdd (b+m)) x)
              (Fin.cons x (current ∘ Fin.natAdd (a+m))))
      have hstep :
          (fun current : Fin ((a+m)+(b+m)) → Domain d =>
            ∑ x : Domain d,
              (∑ i : I,
                tensors i (Fin.append
                  (Fin.snoc (current ∘ Fin.castAdd (b+m)) x)
                  (Fin.cons x (current ∘ Fin.natAdd (a+m)))))) =
          (fun current => ∑ i : I, next i current) := by
        funext current
        exact Finset.sum_comm
      change parallelBundleContract a b m _ assignment =
        ∑ i : I, parallelBundleContract a b m (next i) assignment
      rw [hstep]
      exact ih next assignment

end SymPlGH.Bridge
