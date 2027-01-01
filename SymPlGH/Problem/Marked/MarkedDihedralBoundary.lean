module

public import SymPlGH.Problem.Marked.MarkedBoundaryRotate
public import SymPlGH.Problem.Marked.MarkedReflectionDrawing
public import SymPlGH.Source.Permutation.PermutationSigmaOrbit
public import SymPlGH.Source.OrientedCyclePairing

/-!
# Reindex an ordered actual boundary by a cycle isomorphism

Cyclic changes of cut and reversal are witnessed on the same
underlying marked graph. A bijective change of indices that
preserves or reverses the successor is one of these operations.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.Source.Permutation
open scoped Classical

variable {n : ℕ} {input : PlaneInput} {ports : Fin n ↪ ShoreVertices input.val}

private theorem ordered_reindex_cast {m : ℕ} (same : m = n) (ordered : input.HasOrderedBoundary ports) :
    input.HasOrderedBoundary ((finCongr same).toEmbedding.trans ports) := by
  subst n
  exact ordered

/-- Advance the branch cut by one literal port. -/
theorem PlaneInput.HasOrderedBoundary.rotate_fin (ordered : input.HasOrderedBoundary ports) :
    input.HasOrderedBoundary ((finRotate n).toEmbedding.trans ports) := by
  cases n with
  | zero => exact ordered
  | succ n =>
    have reindexed := ordered_reindex_cast (Nat.add_comm 1 n) ordered
    have swapped := reindexed.rotateBlocks (a := 1) (b := n)
    show input.HasOrderedBoundary (((finRotate (n+1)).toEmbedding).trans ports)
    rw [finRotate_succ]
    have swap : (finAddFlip : Fin (1+n) ≃ Fin (n+1)).symm =
        (finAddFlip : Fin (n+1) ≃ Fin (1+n)) := rfl
    rw [swap] at swapped
    exact swapped

/-- Any cyclic movement of the cut is witnessed by
successive cyclic moves of the same drawing. -/
theorem PlaneInput.HasOrderedBoundary.rotate_fin_pow (ordered : input.HasOrderedBoundary ports) (k : ℕ) :
    input.HasOrderedBoundary (((finRotate n)^k).toEmbedding.trans ports) := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact ordered
  | succ k ih =>
    rw [pow_succ]
    exact ih.rotate_fin

private theorem rotatePow_of_preserves (e : Equiv.Perm (Fin n))
    (preserves : Function.Semiconj e (finRotate n) (finRotate n)) :
    ∃ k : ℕ, e = (finRotate n)^k := by
  cases n with
  | zero =>
    refine ⟨0,Equiv.ext fun i => i.elim0⟩
  | succ n =>
    let R := finRotate (n+1)
    obtain ⟨k,origin⟩ := (finRotate_sameCycle (0 : Fin (n+1)) (e 0)).exists_nat_pow_eq
    have commute (m : ℕ) (i : Fin (n+1)) : e ((R^m) i) = (R^m) (e i) := by
      induction m with
      | zero => simp only [pow_zero,Equiv.Perm.one_apply]
      | succ m ih =>
        rw [pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,preserves,ih]
    refine ⟨k,Equiv.ext fun i => ?_⟩
    obtain ⟨m,read⟩ := (finRotate_sameCycle (0 : Fin (n+1)) i).exists_nat_pow_eq
    change (R^m) 0 = i at read
    change (R^k) 0 = e 0 at origin
    rw [← read,commute,← origin]
    rw [← Equiv.Perm.mul_apply,← Equiv.Perm.mul_apply,← pow_add,← pow_add,Nat.add_comm m k]

private theorem rev_undo_step (i : Fin n) : ((finRotate n).symm i).rev = finRotate n i.rev := by
  have mirror := congrArg Fin.rev (finRotate_symm_apply_rev n i.rev)
  simpa only [Fin.rev_rev] using mirror

/-- A boundary traversal preserving or reversing its cyclic
successor can be drawn in that measured order. -/
theorem PlaneInput.HasOrderedBoundary.reindex_dihedral (ordered : input.HasOrderedBoundary ports)
    (e : Equiv.Perm (Fin n))
    (compatible : Function.Semiconj e (finRotate n) (finRotate n) ∨
      Function.Semiconj e (finRotate n) (finRotate n).symm) :
    input.HasOrderedBoundary (e.toEmbedding.trans ports) := by
  rcases compatible with forward | backward
  · obtain ⟨k,rfl⟩ := rotatePow_of_preserves e forward
    exact ordered.rotate_fin_pow k
  · have forwards : Function.Semiconj (e.trans Fin.revPerm) (finRotate n) (finRotate n) := by
      intro i
      change (e (finRotate n i)).rev = finRotate n (e i).rev
      rw [backward i,rev_undo_step]
    obtain ⟨k,rotation⟩ := rotatePow_of_preserves (e.trans Fin.revPerm) forwards
    have form : e = ((finRotate n)^k).trans Fin.revPerm := by
      apply Equiv.ext
      intro i
      have read := congrArg (fun p : Equiv.Perm (Fin n) => (p i).rev) rotation
      simpa only [Equiv.trans_apply,Fin.revPerm_apply,Fin.rev_rev] using read
    rw [form]
    exact ordered.reverse_order.rotate_fin_pow k

/-- Inverting a geometric relabelling keeps the same alternative
between preserving and reversing the cyclic successor. -/
theorem semiconj_finRotate_symm (e : Equiv.Perm (Fin n))
    (compatible : Function.Semiconj e (finRotate n) (finRotate n) ∨
      Function.Semiconj e (finRotate n) (finRotate n).symm) :
    Function.Semiconj e.symm (finRotate n) (finRotate n) ∨
      Function.Semiconj e.symm (finRotate n) (finRotate n).symm := by
  rcases compatible with forward | backward
  · left
    intro i
    apply e.injective
    rw [Equiv.apply_symm_apply,forward,Equiv.apply_symm_apply]
  · right
    intro i
    apply e.injective
    have step := backward ((finRotate n).symm (e.symm i))
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at step
    rw [Equiv.apply_symm_apply]
    exact ((finRotate n).eq_symm_apply).mp step

end SymPlGH.TwoSorted
