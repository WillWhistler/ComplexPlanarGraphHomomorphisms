module

public import SymPlGH.Source.Permutation.PermutationCheckerboardReductionMoves

/-!
# Lift a selected move from a rooted part of a checkerboard map

The retained flags preserve the two orbit relations. Only the root
vertex and root face of the part can use new successor steps.
Eligibility avoids these two cuts.
-/

@[expose] public section

namespace SymPlGH.Source.PermutationSystem

open Equiv Equiv.Perm Permutation

variable {D E : Type*} {S : PermutationSystem D} {T : PermutationSystem E}

/-- A complete two-edge move at an original dart. -/
def HasCheckerboardMove (S : PermutationSystem D) (root : D) : Prop :=
  ∃ d, S.DegreeTwoMove root d ∨ S.BigonMove root d ∨ S.LeafMove root d

/-- The original flags retained on one side of a rooted cut. Both
cycle comparisons are on the whole side, including the root cycles. -/
structure CheckerboardMoveEmbedding (T : PermutationSystem E) (root : E)
    (S : PermutationSystem D) (outer : D) where
  flag : E ↪ D
  mate : ∀ e, flag (T.right e) = S.right (flag e)
  vertex_iff : ∀ e f, T.left.SameCycle e f ↔ S.left.SameCycle (flag e) (flag f)
  face_iff : ∀ e f, (T.left * T.right).SameCycle e f ↔ (S.left * S.right).SameCycle (flag e) (flag f)
  vertexAway : ∀ e, ¬T.left.SameCycle e root → ¬S.left.SameCycle (flag e) outer
  faceAway : ∀ e, ¬(T.left * T.right).SameCycle e root → ¬(S.left * S.right).SameCycle (flag e) outer
  vertexStep : ∀ e, ¬T.left.SameCycle e root → flag (T.left e) = S.left (flag e)
  faceStep : ∀ e, ¬(T.left * T.right).SameCycle e root →
    flag ((T.left * T.right) e) = (S.left * S.right) (flag e)

namespace CheckerboardMoveEmbedding

variable {root : E} {outer : D} (I : CheckerboardMoveEmbedding T root S outer)

private theorem lift_two_dart_cycle (p : Perm E) (q : Perm D) {e : E}
    (cycle : TwoDartCycle p e)
    (first : I.flag (p e) = q (I.flag e))
    (second : I.flag (p (p e)) = q (I.flag (p e))) :
    TwoDartCycle q (I.flag e) := by
  refine ⟨fun same => cycle.distinct (I.flag.injective (same.trans first.symm)), rfl, ?_⟩
  rw [← first, ← second, cycle.second_to_first]

/-- A degree two move lifts along an incidence. -/
theorem lifts_degree_two {e : E} (move : T.DegreeTwoMove root e) :
    S.DegreeTwoMove outer (I.flag e) := by
  have away : ¬ T.left.SameCycle (T.left e) root := fun same => move.2.1 (sameCycle_apply_left.mp same)
  refine ⟨I.lift_two_dart_cycle T.left S.left move.1 (I.vertexStep e move.2.1)
    (I.vertexStep (T.left e) away), I.vertexAway e move.2.1, ?_⟩
  intro same
  apply move.2.2
  apply (I.vertex_iff _ _).mpr
  simpa only [I.mate, I.vertexStep e move.2.1] using same

/-- A bigon move lifts along an incidence. -/
theorem lifts_bigon {e : E} (move : T.BigonMove root e) : S.BigonMove outer (I.flag e) := by
  let p := T.left * T.right
  let q := S.left * S.right
  have away : ¬ p.SameCycle (p e) root := fun same => move.2.1 (sameCycle_apply_left.mp same)
  refine ⟨I.lift_two_dart_cycle p q move.1 (I.faceStep e move.2.1)
    (I.faceStep (p e) away), I.faceAway e move.2.1, ?_⟩
  intro same
  apply move.2.2
  apply (I.face_iff _ _).mpr
  simpa only [I.mate, I.faceStep e move.2.1] using same

/-- A leaf move lifts along an incidence. -/
theorem lifts_leaf {e : E} (move : T.LeafMove root e) : S.LeafMove outer (I.flag e) := by
  have away : ¬ T.left.SameCycle (T.left e) root := fun same => move.2.1 (sameCycle_apply_left.mp same)
  refine ⟨I.lift_two_dart_cycle T.left S.left move.1 (I.vertexStep e move.2.1)
    (I.vertexStep (T.left e) away), I.vertexAway e move.2.1, ?_, I.faceAway e move.2.2.2⟩
  have equality := congrArg I.flag move.2.2.1
  change I.flag ((T.left * T.right) e) = _ at equality
  rw [I.faceStep e move.2.2.2, I.mate, I.vertexStep e move.2.1] at equality
  exact equality

include I in
/-- The existence of a checkerboard move lifts along an incidence. -/
theorem lifts_move (move : T.HasCheckerboardMove root) : S.HasCheckerboardMove outer := by
  obtain ⟨e, two | bigon | leaf⟩ := move
  · exact ⟨I.flag e, Or.inl (I.lifts_degree_two two)⟩
  · exact ⟨I.flag e, Or.inr (Or.inl (I.lifts_bigon bigon))⟩
  · exact ⟨I.flag e, Or.inr (Or.inr (I.lifts_leaf leaf))⟩

end CheckerboardMoveEmbedding

end SymPlGH.Source.PermutationSystem
