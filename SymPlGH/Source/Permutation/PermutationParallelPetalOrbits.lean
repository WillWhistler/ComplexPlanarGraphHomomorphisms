module

public import SymPlGH.Source.Permutation.PermutationParallelPetalSplit
public import SymPlGH.Source.Permutation.PermutationSwapCycleRefinement

/-!
# Original vertices and faces at the parallel-petal cut

The exposed ends are unary. The old face permutation is conjugated
by the swap of those two ends, so every retained face relation is
literal. Only the opposite vertex cycle is split on the retained
darts.
-/

@[expose] public section

namespace SymPlGH.Source.PermutationSystem

open Equiv Equiv.Perm Permutation

variable {D : Type*} [Fintype D] [DecidableEq D] {S : PermutationSystem D}
variable (C : S.CheckerboardColouring) (d : D)

local notation "other" => S.left
local notation "firstMate" => S.right
local notation "secondMate" => (fun t : D => S.right (S.left t))
local notation "firstSuccessor" => (fun t : D => S.left (S.right t))
local notation "secondSuccessor" => (fun t : D => S.left (S.right (S.left t)))
local notation "disconnectCentre" => (fun t : D => S.swapLeft t (S.left t))

omit [Fintype D] [DecidableEq D] in
include C in
private theorem opposite_ne_ends (z : D) (opposite : C.shore z = !(C.shore d)) :
    z ≠ d ∧ z ≠ other d := by
  have here : C.shore (other d) = C.shore d := C.shoreAtVertex d
  constructor
  · intro same
    have read := congrArg C.shore same
    rw [opposite] at read
    cases bit : C.shore d <;> simp [bit] at read
  · intro same
    have read := congrArg C.shore same
    rw [opposite, here] at read
    cases bit : C.shore d <;> simp [bit] at read

omit [Fintype D] [DecidableEq D] in
include C in
private theorem firstSuccessor_away : firstSuccessor d ≠ d ∧ firstSuccessor d ≠ other d :=
  opposite_ne_ends C d _ ((C.shoreAtVertex _).trans (C.shoreAcrossEdge d))

omit [Fintype D] [DecidableEq D] in
include C in
private theorem secondSuccessor_away : secondSuccessor d ≠ d ∧ secondSuccessor d ≠ other d :=
  opposite_ne_ends C d _ ((C.shoreAtVertex _).trans
    ((C.shoreAcrossEdge (other d)).trans (congrArg (! ·) (C.shoreAtVertex d))))

omit [Fintype D] in
include C in
/-- Splitting the two vertices exchanges the two original leaf
darts in the face permutation. Every other dart keeps its name. -/
theorem splitParallelPetal_face_eq :
    (S.splitParallelPetal d).left * (S.splitParallelPetal d).right =
      Equiv.swap d (other d) * (S.left * S.right) * Equiv.swap d (other d) := by
  let a := firstSuccessor d
  let b := secondSuccessor d
  let face := S.left * S.right
  have da : a ≠ d ∧ a ≠ other d := firstSuccessor_away C d
  have db : b ≠ d ∧ b ≠ other d := secondSuccessor_away C d
  have disjoint : Equiv.Perm.Disjoint (Equiv.swap a b) (Equiv.swap d (other d)) := by
    intro z
    by_cases za : z = a
    · subst z
      exact Or.inr (Equiv.swap_apply_of_ne_of_ne da.1 da.2)
    · by_cases zb : z = b
      · subst z
        exact Or.inr (Equiv.swap_apply_of_ne_of_ne db.1 db.2)
      · exact Or.inl (Equiv.swap_apply_of_ne_of_ne za zb)
  have edge : Equiv.swap a b * face = face * Equiv.swap d (other d) :=
    (Equiv.mul_swap_eq_swap_mul face d (other d)).symm
  change Equiv.swap a b * (Equiv.swap d (other d) * S.left) * S.right = _
  calc
    _ = (Equiv.swap a b * Equiv.swap d (other d)) * face := by simp only [face, mul_assoc]
    _ = Equiv.swap d (other d) * (Equiv.swap a b * face) := by rw [disjoint.commute.eq, mul_assoc]
    _ = _ := by rw [edge, ← mul_assoc]

omit [Fintype D] in
include C in
/-- Retained face tests agree with the original tests, including an
old exterior flag that was one of the swapped ends. -/
theorem splitParallelPetal_sameFace_iff (x y : D) :
    ((S.splitParallelPetal d).left * (S.splitParallelPetal d).right).SameCycle x y ↔
      (S.left * S.right).SameCycle (Equiv.swap d (other d) x) (Equiv.swap d (other d) y) := by
  rw [splitParallelPetal_face_eq C d]
  simpa only [Equiv.swap_inv] using
    (Equiv.Perm.sameCycle_conj (f := S.left * S.right)
      (g := Equiv.swap d (other d)) (x := x) (y := y))

omit [Fintype D] in
private theorem splitCentre_fixed_first :
    (disconnectCentre d).left d = d := by
  change Equiv.swap d (other d) (other d) = d
  exact Equiv.swap_apply_right _ _

omit [Fintype D] in
private theorem splitCentre_fixed_second (two : TwoDartCycle S.left d) :
    (disconnectCentre d).left (other d) = other d := by
  change Equiv.swap d (other d) (S.left (other d)) = other d
  rw [two.second_to_first, Equiv.swap_apply_left]

omit [Fintype D] in
include C in
/-- Splitting a parallel petal fixes its two darts. -/
theorem splitParallelPetal_end (two : TwoDartCycle S.left d) :
    (S.splitParallelPetal d).left d = d ∧
      (S.splitParallelPetal d).left (other d) = other d := by
  have xa := firstSuccessor_away C d
  have ya := secondSuccessor_away C d
  constructor
  · change Equiv.swap (firstSuccessor d) (secondSuccessor d) ((disconnectCentre d).left d) = d
    rw [splitCentre_fixed_first (S := S) d, Equiv.swap_apply_of_ne_of_ne xa.1.symm ya.1.symm]
  · change Equiv.swap (firstSuccessor d) (secondSuccessor d) ((disconnectCentre d).left (other d)) = other d
    rw [splitCentre_fixed_second d two, Equiv.swap_apply_of_ne_of_ne xa.2.symm ya.2.symm]

omit [Fintype D] in
include C in
/-- Splitting a parallel petal reconnects the mates to the successors. -/
theorem splitParallelPetal_mate :
    (S.splitParallelPetal d).left (firstMate d) = secondSuccessor d ∧
      (S.splitParallelPetal d).left (secondMate d) = firstSuccessor d := by
  have xa := firstSuccessor_away C d
  have ya := secondSuccessor_away C d
  constructor
  · change Equiv.swap (firstSuccessor d) (secondSuccessor d)
      (Equiv.swap d (other d) (firstSuccessor d)) = secondSuccessor d
    rw [Equiv.swap_apply_of_ne_of_ne xa.1 xa.2, Equiv.swap_apply_left]
  · change Equiv.swap (firstSuccessor d) (secondSuccessor d)
      (Equiv.swap d (other d) (secondSuccessor d)) = firstSuccessor d
    rw [Equiv.swap_apply_of_ne_of_ne ya.1 ya.2, Equiv.swap_apply_right]

omit [Fintype D] in
/-- Splitting a parallel petal keeps the rotation of every other dart. -/
theorem splitParallelPetal_rotation_other (two : TwoDartCycle S.left d) (z : D)
    (neFirst : z ≠ d) (neSecond : z ≠ other d)
    (neMateFirst : z ≠ firstMate d) (neMateSecond : z ≠ secondMate d) :
    (S.splitParallelPetal d).left z = S.left z := by
  have nextNeFirst : S.left z ≠ d := fun hit =>
    neSecond (S.left.injective (hit.trans two.second_to_first.symm))
  have nextNeSecond : S.left z ≠ other d := fun hit => neFirst (S.left.injective hit)
  have nextNeMateFirst : S.left z ≠ firstSuccessor d := fun hit => neMateFirst (S.left.injective hit)
  have nextNeMateSecond : S.left z ≠ secondSuccessor d := fun hit => neMateSecond (S.left.injective hit)
  change Equiv.swap (firstSuccessor d) (secondSuccessor d)
    (Equiv.swap d (other d) (S.left z)) = S.left z
  rw [Equiv.swap_apply_of_ne_of_ne nextNeFirst nextNeSecond,
    Equiv.swap_apply_of_ne_of_ne nextNeMateFirst nextNeMateSecond]

omit [Fintype D] in
/-- Splitting at either dart of the petal gives the same system. -/
theorem splitParallelPetal_other_end (two : TwoDartCycle S.left d) :
    S.splitParallelPetal (other d) = S.splitParallelPetal d := by
  simp only [splitParallelPetal, swapLeft, two.second_to_first]
  rw [Equiv.swap_comm (S.left d) d, Equiv.swap_comm
    (S.left (S.right (S.left d))) (S.left (S.right d))]

include C in
/-- Cutting the two ordinary rotations is a refinement of the
original vertex relation. -/
theorem splitParallelPetal_sameVertex (two : TwoDartCycle S.left d)
    (parallel : S.left.SameCycle (firstMate d) (secondMate d))
    {z w : D} (same : (S.splitParallelPetal d).left.SameCycle z w) :
    S.left.SameCycle z w := by
  let x := firstSuccessor d
  let y := secondSuccessor d
  let cut := disconnectCentre d
  have source : S.left.SameCycle x y :=
    sameCycle_apply_left.mpr (sameCycle_apply_right.mpr parallel)
  have xAway := firstSuccessor_away C d
  have awayD : ¬ S.left.SameCycle x d := fun relation =>
    ((TwoDartCycle.sameCycle_iff two).mp relation.symm).elim xAway.1 xAway.2
  have awayE : ¬ S.left.SameCycle x (other d) := fun relation =>
    awayD (sameCycle_apply_right.mp relation)
  have cutCycle : cut.left.SameCycle x y := sameCycle_swap_away awayD awayE source
  have onCut : cut.left.SameCycle z w :=
    sameCycle_of_sameCycle_swap_mul_of_sameCycle cut.left x y cutCycle z w same
  exact sameCycle_of_sameCycle_swap_mul_of_sameCycle S.left d (other d)
    TwoDartCycle.sameCycle_next z w onCut

omit [Fintype D] in
include C in
/-- If the two mates are disconnected after splitting a parallel petal, so are their successors. -/
theorem splitParallelPetal_separated_successors
    (separate : ¬(S.splitParallelPetal d).Connected (firstMate d) (secondMate d)) :
    ¬(S.splitParallelPetal d).Connected (firstSuccessor d) (secondSuccessor d) := by
  let split := S.splitParallelPetal d
  have left : split.Connected (firstMate d) (secondSuccessor d) :=
    Relation.EqvGen.rel _ _ (Or.inl (splitParallelPetal_mate C d).1)
  have right : split.Connected (secondMate d) (firstSuccessor d) :=
    Relation.EqvGen.rel _ _ (Or.inl (splitParallelPetal_mate C d).2)
  intro link
  exact separate (Relation.EqvGen.trans _ _ _ left
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ link) (Relation.EqvGen.symm _ _ right)))

/-- Original vertex equality lifts on retained flags unless those
flags lie on opposite newly split parts of the joined vertex. -/
theorem splitParallelPetal_sameVertex_of_noCross (two : TwoDartCycle S.left d)
    {z w : D} (zd : z ≠ d) (ze : z ≠ other d)
    (apart : ¬(S.splitParallelPetal d).left.SameCycle (firstSuccessor d) (secondSuccessor d))
    (same : S.left.SameCycle z w)
    (crossFirst : ¬((S.splitParallelPetal d).left.SameCycle z (firstSuccessor d) ∧
      (S.splitParallelPetal d).left.SameCycle w (secondSuccessor d)))
    (crossSecond : ¬((S.splitParallelPetal d).left.SameCycle z (secondSuccessor d) ∧
      (S.splitParallelPetal d).left.SameCycle w (firstSuccessor d))) :
    (S.splitParallelPetal d).left.SameCycle z w := by
  let p := (S.splitParallelPetal d).left
  let x := firstSuccessor d
  let y := secondSuccessor d
  let cut := disconnectCentre d
  have awayD : ¬ S.left.SameCycle z d := fun h =>
    ((TwoDartCycle.sameCycle_iff two).mp h.symm).elim zd ze
  have awayE : ¬ S.left.SameCycle z (other d) := fun h =>
    awayD (sameCycle_apply_right.mp h)
  have cutCycle : cut.left.SameCycle z w := sameCycle_swap_away awayD awayE same
  have swapTwice : Equiv.swap x y * Equiv.swap x y = 1 := by
    ext z
    exact Equiv.swap_apply_self x y z
  have undo : Equiv.swap x y * p = cut.left := by
    change Equiv.swap x y * (Equiv.swap x y * cut.left) = cut.left
    rw [← mul_assoc, swapTwice, one_mul]
  apply sameCycle_of_sameCycle_swap_mul_of_not_cross p x y z w apart _ crossFirst crossSecond
  rw [undo]
  exact cutCycle

end SymPlGH.Source.PermutationSystem
