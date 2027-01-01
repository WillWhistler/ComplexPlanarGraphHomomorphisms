module

public import SymPlGH.Source.Permutation.PermutationNonloopEdgeContractionSymmetry
public import SymPlGH.Source.Permutation.PermutationNonloopTraceCarrierCard
public import SymPlGH.Source.Permutation.PermutationInvariantPartPlanarity

/-!
# Remove a paired edge with one unary endpoint

The unary vertex has no remaining rotation slot. Its contraction is
exactly deletion of the two edge darts, bypassing the retained
vertex's removed slot.
-/

@[expose] public section

namespace SymPlGH.Source.Permutation

open Equiv Equiv.Perm

variable {D : Type*} [DecidableEq D]

/-- Pair deletion at a fixed second point has just one possible
nontrivial bypass. -/
theorem erasePair_apply_val_of_second_fixed (p : Perm D)
    (a d : D) (distinct : a ≠ d) (unary : p d = d) (z : PairSurvivor a d) :
    (erasePair p a d distinct z).val = if p z.val = a then p a else p z.val := by
  have skip : erasePoint p a (pairSurvivorAfterFirst z) ≠ secondAfterFirst distinct := by
    intro same
    have val := congrArg Subtype.val same
    rw [erasePoint_apply_val] at val
    change (if p z.val = a then p a else p z.val) = d at val
    split_ifs at val
    · exact distinct (p.injective (val.trans unary.symm))
    · exact z.prop.2 (p.injective (val.trans unary.symm))
  rw [erasePair_apply_val, ite_eq_right skip, erasePoint_apply_val]
  rfl

private theorem erasePoint_joinFixed (p : Perm D) (d a : D)
    (distinct : d ≠ a) (unary : p d = d) :
    erasePoint (Equiv.swap d (p a) * p) d = erasePoint p d := by
  apply Equiv.ext
  intro z
  apply Subtype.ext
  have avoid : p z.val ≠ d := fun same => z.prop (p.injective (same.trans unary.symm))
  have away : p a ≠ d := fun same => distinct.symm (p.injective (same.trans unary.symm))
  rw [erasePoint_apply_val, erasePoint_apply_val]
  by_cases hit : p z.val = p a
  · simp only [Equiv.Perm.mul_apply, hit, swap_apply_right, ite_true, unary, swap_apply_left, ite_eq_right away]
  · simp only [Equiv.Perm.mul_apply, swap_apply_of_ne_of_ne avoid hit, ite_eq_right avoid]

end SymPlGH.Source.Permutation

namespace SymPlGH.Source.PermutationSystem

open Equiv Equiv.Perm Permutation

variable {D : Type*} [Fintype D] [DecidableEq D] (S : PermutationSystem D)

omit [Fintype D] in
private theorem contractNonloopEdge_eq_erasePairedEdge_of_first_fixed
    (d a : D) (distinct : d ≠ a) (unary : S.left d = d) :
    S.contractNonloopEdge d a distinct = S.erasePairedEdge d a distinct := by
  apply PermutationSystem.ext
  · change erasePair (Equiv.swap (S.left d) (S.left a) * S.left) d a distinct =
      erasePair S.left d a distinct
    simp only [unary, erasePair, erasePairNested,
      Permutation.erasePoint_joinFixed S.left d a distinct unary]
  · rfl

omit [Fintype D] in
/-- A unary edge contraction keeps the first-return vertex order. -/
theorem contractNonloopEdge_eq_erasePairedEdge_of_second_fixed
    (a d : D) (distinct : a ≠ d) (unary : S.left d = d) :
    S.contractNonloopEdge a d distinct = S.erasePairedEdge a d distinct := by
  apply PermutationSystem.ext
  · apply Equiv.ext
    intro z
    let flip := S.contractNonloopEdgeFlipIsomorphism a d distinct
    have read := flip.left_commutes z
    change pairSurvivorFlip a d ((S.contractNonloopEdge a d distinct).left z) =
      (S.contractNonloopEdge d a distinct.symm).left (pairSurvivorFlip a d z) at read
    apply (pairSurvivorFlip a d).injective
    rw [read, S.contractNonloopEdge_eq_erasePairedEdge_of_first_fixed d a distinct.symm unary]
    exact (pairSurvivorFlip_intertwines_erasePair S.left a d distinct z).symm
  · rfl

omit [Fintype D] in
/-- The exact face order is also first return when the retained
endpoint has a remaining dart. -/
theorem erasePairedLeaf_face_eq (a d : D) (distinct : a ≠ d)
    (pair : S.right a = d) (involution : Function.Involutive S.right)
    (leaf : S.left d = d) (moved : S.left a ≠ a) :
    (S.erasePairedEdge a d distinct).left * (S.erasePairedEdge a d distinct).right =
      erasePair (S.left * S.right) a d distinct := by
  rw [← S.contractNonloopEdge_eq_erasePairedEdge_of_second_fixed a d distinct leaf]
  exact S.contractNonloopEdge_face_eq_erasePair_of_firstMoved a d distinct pair involution moved

/-- Removing a unary paired edge preserves the plane measure and,
when the far vertex remains, the exact number of components. -/
theorem erasePairedLeaf_plane_count (a d : D) (distinct : a ≠ d)
    (pair : S.right a = d) (involution : Function.Involutive S.right)
    (leaf : S.left d = d) (moved : S.left a ≠ a) :
    (S.erasePairedEdge a d distinct).planarEulerMeasure = S.planarEulerMeasure ∧
      (S.erasePairedEdge a d distinct).componentCount = S.componentCount := by
  have different : ¬S.left.SameCycle a d := fun same =>
    distinct (sameCycle_eq_of_fixed same.symm leaf)
  have size := card_pairSurvivor_add_two a d distinct
  have edges : Fintype.card (PairSurvivor a d) / 2 + 1 = Fintype.card D / 2 := by omega
  rw [← S.contractNonloopEdge_eq_erasePairedEdge_of_second_fixed a d distinct leaf]
  exact ⟨S.contractNonloopEdge_eulerMeasure a d distinct pair involution different _ _ edges,
    S.componentCount_contractNonloopEdge_of_firstMoved a d distinct pair involution different moved⟩

end SymPlGH.Source.PermutationSystem
