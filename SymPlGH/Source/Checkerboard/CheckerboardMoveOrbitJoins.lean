module

public import SymPlGH.Source.NamedEdgeForest
public import SymPlGH.Source.Permutation.PermutationContractionMergedOrbits
public import SymPlGH.Source.Checkerboard.CheckerboardBigonDeletion
public import SymPlGH.Source.Checkerboard.CheckerboardLeafSplice

/-!
# The primal and dual orbit joins on retained darts

The degree-two move joins its two original vertex pairs. Its
dual joins the two face pairs. The leaf move erases one entire
vertex and one entire face while joining each to its neighbour.
-/

@[expose] public section

namespace SymPlGH.Source.PermutationSystem

open Equiv Equiv.Perm Permutation Relation

variable {D : Type*} [Fintype D] [DecidableEq D] {S : PermutationSystem D}

namespace DegreeTwoCut

/-- After a degree-two cut, two survivors share a vertex exactly when their origins are joined by
    old vertices and the cut. -/
theorem after_vertex_joins (M : S.DegreeTwoCut) (x y : M.Survivor) :
    M.after.left.SameCycle x y ↔
      EqvGen (fun u v => (S.left.SameCycle u v ∨ u = M.firstMate ∧ v = M.dart) ∨
        u = M.secondMate ∧ v = M.nextDart) (M.origin x) (M.origin y) := by
  let r : D → D → Prop := fun u v => S.left.SameCycle u v ∨ u = M.firstMate ∧ v = M.dart
  let _ : IsEquiv M.Intermediate M.afterOne.left.SameCycle := (SameCycle.equivalence M.afterOne.left).isEquiv
  have first (u v : M.Intermediate) : M.afterOne.left.SameCycle u v ↔ EqvGen r u.val v.val :=
    S.contractNonloopEdge_vertex_iff_join M.firstMate M.dart M.firstMate_ne_dart M.first_separate u v
  have second := M.afterOne.contractNonloopEdge_vertex_iff_join M.remainingMate M.remainingCentre
    M.remainingMate_ne_centre M.second_separate x y
  have joined := eqvGen_join_map_iff (fun d : M.Intermediate => d.val) M.afterOne.left.SameCycle
    (EqvGen r) first M.remainingMate M.remainingCentre x.val y.val
  exact second.trans (joined.trans (eqvGen_add_links_iff r
    (fun u v => u = M.secondMate ∧ v = M.nextDart) (M.origin x) (M.origin y)))

/-- After deleting a bigon, two survivors share a face exactly when their origins are joined by old
    faces and the two bigon identifications. -/
theorem bigonAfter_face_joins (M : S.faceDual.DegreeTwoCut) (x y : M.Survivor) :
    (M.bigonAfter.left * M.bigonAfter.right).SameCycle x y ↔
      EqvGen (fun u v => ((S.left * S.right).SameCycle u v ∨ u = M.firstMate ∧ v = M.dart) ∨
        u = M.secondMate ∧ v = M.nextDart) (M.origin x) (M.origin y) := by
  rw [M.after.faceDual_face M.afterColouring.pairInvolutive]
  exact M.after_vertex_joins x y

/-- After deleting a bigon, two survivors share a vertex exactly when their origins did. -/
theorem bigonAfter_vertex_iff_old (M : S.faceDual.DegreeTwoCut) (x y : M.Survivor) :
    M.bigonAfter.left.SameCycle x y ↔ S.left.SameCycle (M.origin x) (M.origin y) := by
  rw [M.bigonAfter_rotation_eq_erasePairs, sameCycle_erasePair_iff, sameCycle_erasePair_iff]
  rfl

end DegreeTwoCut

namespace LeafCut

/-- After a leaf cut, two survivors share a vertex exactly when their origins are joined by old
    vertices and the cut. -/
theorem after_vertex_joins (M : S.LeafCut) (x y : M.Survivor) :
    M.after.left.SameCycle x y ↔
      EqvGen (fun u v => S.left.SameCycle u v ∨ u = M.firstMate ∧ v = M.dart)
        (M.origin x) (M.origin y) := by
  let _ : IsEquiv D S.left.SameCycle := (SameCycle.equivalence S.left).isEquiv
  have away (z : M.Survivor) : ¬S.left.SameCycle (M.origin z) M.dart := fun same =>
    ((TwoDartCycle.sameCycle_iff M.eligible.1).mp same.symm).elim
      (M.origin_ne_dart z) (M.origin_ne_next z)
  rw [M.vertexSameCycle_after, eqvGen_join_iff]
  constructor
  · exact Or.inl
  · rintro (old | ⟨_, awayY⟩ | ⟨awayX, _⟩)
    · exact old
    · exact False.elim (away y awayY.symm)
    · exact False.elim (away x awayX)

/-- After a leaf cut, two survivors share a face exactly when their origins are joined by old faces
    and the identification of the next dart with the second mate. -/
theorem after_face_joins (M : S.LeafCut) (moved : M.afterDisk.left M.attachment ≠ M.attachment)
    (x y : M.Survivor) :
    (M.after.left * M.after.right).SameCycle x y ↔
      EqvGen (fun u v => (S.left * S.right).SameCycle u v ∨ u = M.nextDart ∧ v = M.secondMate)
        (M.origin x) (M.origin y) := by
  let face := S.left * S.right
  let _ : IsEquiv D face.SameCycle := (SameCycle.equivalence face).isEquiv
  have away (z : M.Survivor) : ¬face.SameCycle (M.origin z) M.secondMate := by
    have bounded := M.colouring.leaf_twoDartFace M.eligible
    have next : face M.dart = M.secondMate := M.eligible.2.2.1
    intro same
    rw [← next, sameCycle_apply_right] at same
    rcases (TwoDartCycle.sameCycle_iff bounded).mp same.symm with first | second
    · exact M.origin_ne_dart z first
    · exact M.origin_ne_secondMate z (second.trans next)
  change _ ↔ EqvGen (fun u v => face.SameCycle u v ∨ u = M.nextDart ∧ v = M.secondMate) _ _
  rw [M.faceSameCycle_after moved, eqvGen_join_iff]
  constructor
  · exact Or.inl
  · rintro (old | ⟨_, awayY⟩ | ⟨awayX, _⟩)
    · exact old
    · exact False.elim (away y awayY.symm)
    · exact False.elim (away x awayX)

end LeafCut

end SymPlGH.Source.PermutationSystem
