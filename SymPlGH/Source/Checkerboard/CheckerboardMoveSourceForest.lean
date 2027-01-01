module

public import SymPlGH.Source.Checkerboard.CheckerboardSourceEdgeNames
public import SymPlGH.Source.Checkerboard.CheckerboardMoveOrbitJoins

/-!
# Each checkerboard move extends the two named forests

The active orbit relation supplies the separation test for a new
original edge. A degree-two move makes two primal insertions, a bigon
two dual insertions, and a leaf one of each. The resulting chart reads
both orbits on the literal surviving flags of the source.
-/

@[expose] public section

namespace SymPlGH.Source.MapCode.CheckerboardOrbitForest

open Equiv Equiv.Perm Permutation Relation

variable {code : MapCode} {p : Perm (Fin code.dartCount)}
variable {D E : Type*} [Fintype D] [DecidableEq D] {S : PermutationSystem D}
variable {origin : D → Fin code.dartCount} {selected : Set code.CanonicalEdgeDart}

omit [Fintype D] [DecidableEq D] in
/-- Transport one original forest through a checked join on the
retained active flags. -/
theorem insert_of_join {oldPerm : Perm D}
    (old : code.CheckerboardOrbitForest p oldPerm origin selected)
    (next : Perm E) (retained : E → D) (edge : code.CanonicalEdgeDart) (a b : D)
    (apart : ¬oldPerm.SameCycle a b)
    (ends : code.CheckerboardEdgeEnds p edge (origin a) (origin b))
    (joins : ∀ x y, next.SameCycle x y ↔
      EqvGen (fun u v => oldPerm.SameCycle u v ∨ u = a ∧ v = b) (retained x) (retained y)) :
    code.CheckerboardOrbitForest p next (origin ∘ retained) (insert edge selected) where
  forest := code.checkerboardForest_insert p origin oldPerm.SameCycle selected old.reads old.forest edge apart ends
  reads x y := by
    let _ : IsEquiv D oldPerm.SameCycle := (SameCycle.equivalence oldPerm).isEquiv
    exact (joins x y).trans (code.checkerboardEdgeConnected_insert_read p origin oldPerm.SameCycle selected
      old.reads edge a b ends (retained x) (retained y))

omit [Fintype D] [DecidableEq D] in
/-- Transport a side whose orbits are the literal restrictions of the
old orbits. No original edge joins this side. -/
theorem retain {oldPerm : Perm D}
    (old : code.CheckerboardOrbitForest p oldPerm origin selected)
    (next : Perm E) (retained : E → D)
    (same : ∀ x y, next.SameCycle x y ↔ oldPerm.SameCycle (retained x) (retained y)) :
    code.CheckerboardOrbitForest p next (origin ∘ retained) selected where
  forest := old.forest
  reads x y := (same x y).trans (old.reads (retained x) (retained y))

private theorem contract (old : code.CheckerboardOrbitForest p S.left origin selected)
    (edge : code.CanonicalEdgeDart) (a b : D) (distinct : a ≠ b) (apart : ¬S.left.SameCycle a b)
    (ends : code.CheckerboardEdgeEnds p edge (origin a) (origin b)) :
    code.CheckerboardOrbitForest p (S.contractNonloopEdge a b distinct).left
      (origin ∘ Subtype.val) (insert edge selected) :=
  old.insert_of_join _ Subtype.val edge a b apart ends (S.contractNonloopEdge_vertex_iff_join a b distinct apart)

/-- The two original degree-two edges are inserted in the primal
forest. The remaining original vertex classes agree with the actual
contracted vertex cycles. -/
theorem degreeTwo_vertex (well : code.WellFormed)
    (mate : ∀ d, origin (S.right d) = code.pairing (origin d))
    (old : code.CheckerboardOrbitForest p S.left origin selected) (M : S.DegreeTwoCut) :
    code.CheckerboardOrbitForest p M.after.left (origin ∘ M.origin)
      (insert (code.checkerboardEdgeName well (origin M.nextDart))
        (insert (code.checkerboardEdgeName well (origin M.dart)) selected)) := by
  have first := old.contract (code.checkerboardEdgeName well (origin M.dart)) M.firstMate M.dart
    M.firstMate_ne_dart M.first_separate (code.checkerboardEdgeEnds_mate_first p well origin mate M.dart)
  exact first.contract (code.checkerboardEdgeName well (origin M.nextDart)) M.remainingMate M.remainingCentre
    M.remainingMate_ne_centre M.second_separate (code.checkerboardEdgeEnds_mate_first p well origin mate M.nextDart)

/-- A primal contraction leaves the restricted old face relation. -/
theorem degreeTwo_face (old : code.CheckerboardOrbitForest p (S.left * S.right) origin selected)
    (M : S.DegreeTwoCut) :
    code.CheckerboardOrbitForest p (M.after.left * M.after.right) (origin ∘ M.origin) selected :=
  old.retain _ M.origin M.faceSameCycle_after

/-- Deleting a bigon is the same two forest insertions for faces
instead of vertices, through the face dual. -/
theorem bigon_face (well : code.WellFormed)
    (mate : ∀ d, origin (S.right d) = code.pairing (origin d))
    (old : code.CheckerboardOrbitForest p (S.left * S.right) origin selected) (M : S.faceDual.DegreeTwoCut) :
    code.CheckerboardOrbitForest p (M.bigonAfter.left * M.bigonAfter.right) (origin ∘ M.origin)
      (insert (code.checkerboardEdgeName well (origin M.nextDart))
        (insert (code.checkerboardEdgeName well (origin M.dart)) selected)) := by
  rw [M.after.faceDual_face M.afterColouring.pairInvolutive]
  exact degreeTwo_vertex (S := S.faceDual) well mate old M

/-- Deleting a bigon keeps an orbit forest of the vertex permutation. -/
theorem bigon_vertex (old : code.CheckerboardOrbitForest p S.left origin selected)
    (M : S.faceDual.DegreeTwoCut) :
    code.CheckerboardOrbitForest p M.bigonAfter.left (origin ∘ M.origin) selected :=
  old.retain _ M.origin M.bigonAfter_vertex_iff_old

/-- The attachment edge of a leaf joins its two primal vertex classes. -/
theorem leaf_vertex (well : code.WellFormed)
    (mate : ∀ d, origin (S.right d) = code.pairing (origin d))
    (old : code.CheckerboardOrbitForest p S.left origin selected) (M : S.LeafCut) :
    code.CheckerboardOrbitForest p M.after.left (origin ∘ M.origin)
      (insert (code.checkerboardEdgeName well (origin M.dart)) selected) :=
  old.insert_of_join _ M.origin _ M.firstMate M.dart
    (fun link => M.colouring.mate_at_differentVertex M.dart link.symm)
    (code.checkerboardEdgeEnds_mate_first p well origin mate M.dart) M.after_vertex_joins

/-- The other leaf edge joins its bounded face to the surrounding
face. If no dart remains, the restriction is empty but the original
dual edge still joins distinct classes. -/
theorem leaf_face (well : code.WellFormed)
    (mate : ∀ d, origin (S.right d) = code.pairing (origin d))
    (old : code.CheckerboardOrbitForest p (S.left * S.right) origin selected) (M : S.LeafCut)
    (plane : S.planarEulerMeasure = 0) (connected : S.componentCount = 1) :
    code.CheckerboardOrbitForest p (M.after.left * M.after.right) (origin ∘ M.origin)
      (insert (code.checkerboardEdgeName well (origin M.nextDart)) selected) := by
  have ends := code.checkerboardEdgeName_ends p well (origin M.nextDart)
  rw [← mate M.nextDart] at ends
  apply old.insert_of_join _ M.origin _ M.nextDart M.secondMate
    (M.colouring.faceDual.mate_at_differentVertex M.nextDart) ends
  intro x y
  by_cases moved : M.afterDisk.left M.attachment ≠ M.attachment
  · exact M.after_face_joins moved x y
  · exact ((M.after_terminal_of_fixed plane connected (not_ne_iff.mp moved)).2.false x).elim

end SymPlGH.Source.MapCode.CheckerboardOrbitForest
