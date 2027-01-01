module

public import SymPlGH.Source.Permutation.PermutationNonloopEdgeIsolated
public import SymPlGH.Source.Permutation.PermutationTraceEmbedding

/-!
# Components and faces after removing an isolated paired edge

When both ends of a paired edge are singleton rotation vertices, the
edge is an entire connected component. The checked non-loop contraction
then deletes precisely that component. On surviving darts it preserves
both generated connectivity and the face-cycle relation exactly.
This is the second neutral operation needed after splitting unwanted
vertex darts; it still does not identify a particular W4 cut syntax.
-/

@[expose] public section

namespace SymPlGH.Source.PermutationSystem

open Permutation

variable {α : Type*} [DecidableEq α]

/-- On survivors, the face permutation after isolated-edge deletion
is literal two-point deletion of the old face permutation. -/
theorem face_contractNonloopEdge_eq_erasePair_of_isolated
    (system : PermutationSystem α)
    (first second : α) (hdistinct : first ≠ second)
    (hpair : system.right first = second)
    (hinvolutive : Function.Involutive system.right)
    (hfirstFixed : system.left first = first)
    (hsecondFixed : system.left second = second) :
    (system.contractNonloopEdge first second hdistinct).left *
        (system.contractNonloopEdge first second hdistinct).right =
      erasePair (system.left * system.right) first second hdistinct := by
  let reduced := system.contractNonloopEdge first second hdistinct
  have hback : system.right second = first := by
    rw [← hpair]
    exact hinvolutive first
  apply Equiv.ext
  intro survivor
  apply Subtype.ext
  have hfaceFirst : (system.left * system.right) survivor.val ≠ first := by
    intro hface
    have hright : system.right survivor.val = first :=
      system.left.injective (by simpa [Equiv.Perm.mul_apply, hfirstFixed] using hface)
    have hsource : survivor.val = second :=
      system.right.injective (hright.trans hback.symm)
    exact survivor.prop.2 hsource
  have hfaceSecond : (system.left * system.right) survivor.val ≠ second := by
    intro hface
    have hright : system.right survivor.val = second :=
      system.left.injective (by simpa [Equiv.Perm.mul_apply, hsecondFixed] using hface)
    have hsource : survivor.val = first :=
      system.right.injective (hright.trans hpair.symm)
    exact survivor.prop.1 hsource
  rw [erasePair_apply_of_image_ne
    (system.left * system.right) first second hdistinct survivor
      hfaceFirst hfaceSecond]
  change (reduced.left (reduced.right survivor)).val =
    system.left (system.right survivor.val)
  rw [system.contractNonloopEdge_left_apply_val_of_isolated
      first second hdistinct hfirstFixed hsecondFixed (reduced.right survivor),
    system.contractNonloopEdge_right_apply_val
      first second hdistinct hpair hinvolutive survivor]

/-- The face relation among all surviving darts is unchanged when an
isolated paired component is erased. -/
theorem faceSameCycle_contractNonloopEdge_iff_of_isolated
    [Fintype α]
    (system : PermutationSystem α)
    (first second : α) (hdistinct : first ≠ second)
    (hpair : system.right first = second)
    (hinvolutive : Function.Involutive system.right)
    (hfirstFixed : system.left first = first)
    (hsecondFixed : system.left second = second)
    (x y : PairSurvivor first second) :
    ((system.contractNonloopEdge first second hdistinct).left *
      (system.contractNonloopEdge first second hdistinct).right).SameCycle
        x y ↔
      (system.left * system.right).SameCycle x.val y.val := by
  rw [system.face_contractNonloopEdge_eq_erasePair_of_isolated
    first second hdistinct hpair hinvolutive hfirstFixed hsecondFixed]
  exact sameCycle_erasePair_iff
    (system.left * system.right) first second hdistinct x y

end SymPlGH.Source.PermutationSystem
