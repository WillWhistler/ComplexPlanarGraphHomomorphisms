module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityCutSegments
public import SymPlGH.Source.Permutation.PermutationNonloopEdgeSurvivorSuccessor

/-!
# Unchanged rotation steps through two equality-edge deletions

An old vertex-rotation step from one surviving dart to another
surviving dart remains the same step after both selected physical
edges are removed. This applies to the two-nonloop branch and to
the nonloop-then-loop-erasure branch.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Source.Permutation

variable {α : Type*} [DecidableEq α]

/-- Two nonloop edge contractions preserve an old rotation step
whenever both of its darts survive both deletions. -/
theorem rightEquality_twoNonloopLeft_of_untouched
    (system : PermutationSystem α)
    (first₀ second₀ : α) (hd₀ : first₀ ≠ second₀)
    (first₁ second₁ : PairSurvivor first₀ second₀)
    (hd₁ : first₁ ≠ second₁)
    (source target : PairSurvivor first₁ second₁)
    (hstep : system.left source.val.val = target.val.val) :
    ((system.contractNonloopEdge first₀ second₀ hd₀).contractNonloopEdge
      first₁ second₁ hd₁).left source = target := by
  let firstSystem := system.contractNonloopEdge first₀ second₀ hd₀
  have hfirst : firstSystem.left source.val = target.val := by
    apply Subtype.ext
    have h := system.contractNonloopEdge_left_apply_val_of_successor_survives
      first₀ second₀ hd₀ source.val
      (hstep ▸ target.val.prop.1)
      (hstep ▸ target.val.prop.2)
    exact h.trans hstep
  apply Subtype.ext
  have hsecond := firstSystem.contractNonloopEdge_left_apply_val_of_successor_survives
    first₁ second₁ hd₁ source
    (hfirst ▸ target.prop.1)
    (hfirst ▸ target.prop.2)
  exact hsecond.trans hfirst

/-- The same unchanged step after the first nonloop contraction
followed by deletion of the second edge as a loop. -/
theorem rightEquality_nonloopThenEraseLeft_of_untouched
    (system : PermutationSystem α)
    (first₀ second₀ : α) (hd₀ : first₀ ≠ second₀)
    (first₁ second₁ : PairSurvivor first₀ second₀)
    (hd₁ : first₁ ≠ second₁)
    (source target : PairSurvivor first₁ second₁)
    (hstep : system.left source.val.val = target.val.val) :
    ((system.contractNonloopEdge first₀ second₀ hd₀).erasePairedEdge
      first₁ second₁ hd₁).left source = target := by
  let firstSystem := system.contractNonloopEdge first₀ second₀ hd₀
  have hfirst : firstSystem.left source.val = target.val := by
    apply Subtype.ext
    have h := system.contractNonloopEdge_left_apply_val_of_successor_survives
      first₀ second₀ hd₀ source.val
      (hstep ▸ target.val.prop.1)
      (hstep ▸ target.val.prop.2)
    exact h.trans hstep
  change erasePair firstSystem.left first₁ second₁ hd₁ source = target
  have hsecond := erasePair_apply_of_image_ne firstSystem.left
    first₁ second₁ hd₁ source
    (hfirst ▸ target.prop.1)
    (hfirst ▸ target.prop.2)
  rw [hsecond]
  exact Subtype.ext hfirst

end SymPlGH.Bridge
