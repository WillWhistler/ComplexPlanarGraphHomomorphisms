module

public import SymPlGH.Paper.Section14RecordMoveWBClearPassInvExprs

/-!
# The counts of the pass of a deleted corner (proof of Theorem 14.10, `Clearing`, on records)

The pass writes the string of the pieces of the moved stretch (`#pieces - 1 + #duals` nodes) and at most two nodes
for the crossing; a new crossing is charged three (the potential `programNodes + 3 · treeCrossings`). With at most
three pieces and duals for each node of the moved trees (`RTree.passPieces_le`), the potential grows by at most
`3 · (nodes of the moved stretch) + 2` (`passRec_potential_le`); the expressions grow by two nodes per piece
(`passRec_exprNodes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

theorem passDualCount_append (a b : List (ℕ × Bool)) : dualCount (a ++ b) = dualCount a + dualCount b := by
  simp [dualCount, List.filter_append]

mutual
/-- **The pieces of a tree and their duals are at most three for each node.** -/
theorem RTree.passPieces_le : ∀ t : RTree, t.pieces.length + dualCount t.pieces ≤ 3 * t.nodes
  | .equality cs => by
    have := RForest.passPieces_le cs
    simp only [RTree.pieces, RTree.nodes]; omega
  | .crossing _ p inv c => by
    have := RTree.passPieces_le c
    simp only [RTree.pieces, RTree.nodes]
    rw [show (p, !inv) :: (c.pieces ++ [(p, inv)]) = [(p, !inv)] ++ c.pieces ++ [(p, inv)] by simp,
      passDualCount_append, passDualCount_append]
    have e : dualCount [(p, !inv)] + dualCount [(p, inv)] = 1 := by cases inv <;> rfl
    simp only [List.length_append, List.length_singleton]
    omega
  | .readout _ _ _ _ => by simp [RTree.pieces, RTree.nodes, dualCount]
  | .corner _ => by simp [RTree.pieces, RTree.nodes, dualCount]

/-- The pieces of a forest and their duals are at most three for each node. -/
theorem RForest.passPieces_le : ∀ cs : RForest, cs.pieces.length + dualCount cs.pieces ≤ 3 * cs.nodes
  | .nil => by simp [RForest.pieces, RForest.nodes, dualCount]
  | .cons t rest => by
    have h₁ := RTree.passPieces_le t
    have h₂ := RForest.passPieces_le rest
    simp only [RForest.pieces, RForest.nodes, List.length_append, passDualCount_append]
    omega
end

/-- The pieces of an interval and their duals are at most three for each node of its trees. -/
theorem passIntervalPieces_le (fs : List (Bool × RTree)) :
    (intervalPieces fs).length + dualCount (intervalPieces fs) ≤ 3 * (fs.map fun f => f.2.nodes).sum := by
  induction fs with
  | nil => simp [intervalPieces, dualCount]
  | cons f fs ih =>
    have := RTree.passPieces_le f.2
    simp only [intervalPieces, List.flatMap_cons, List.length_append, passDualCount_append, List.map_cons,
      List.sum_cons] at ih ⊢
    omega

variable {K : RecordKit} {letters : List ℕ} {r : Record} {k : ℕ}

/-- **The potential of the program after the pass**: at most the pieces and their duals and two more, the
crossings charged three each. -/
theorem passRec_potential (hS : StageInv K letters r) (hs : PassSpot r k) :
    (r.passRec k).programNodes + 3 * (r.passRec k).treeCrossings ≤ r.programNodes + 3 * r.treeCrossings +
      ((intervalPieces (r.passFz k)).length + dualCount (intervalPieces (r.passFz k)) + 2) := by
  obtain ⟨-, -, -, -, -, -, hl, hfr, -, -⟩ := passWs_facts hS hs
  obtain ⟨-, -, -, hc, -⟩ := passRec_counts hS hs
  unfold Record.programNodes
  rw [passRec_program hs.fz_ne, hc, hfr]
  cases hf : r.passFound k with
  | none => simp only [hf, foundNodes] at hl; simp; omega
  | some x =>
    obtain ⟨κ, p, inv⟩ := x
    cases inv <;> simp only [hf, foundNodes] at hl <;> simp <;> omega

/-- **The potential after the pass, by the nodes of the moved trees.** -/
theorem passRec_potential_le (hS : StageInv K letters r) (hs : PassSpot r k) :
    (r.passRec k).programNodes + 3 * (r.passRec k).treeCrossings ≤ r.programNodes + 3 * r.treeCrossings +
      (3 * ((r.passFz k).map fun f => f.2.nodes).sum + 2) := by
  have := passRec_potential hS hs
  have := passIntervalPieces_le (r.passFz k)
  omega

/-- **The expressions after the pass**: two nodes for each piece. -/
theorem passRec_exprNodes (hs : PassSpot r k) :
    (r.passRec k).exprNodes = r.exprNodes + 2 * (intervalPieces (r.passFz k)).length := by
  unfold Record.exprNodes
  rw [length_passRec_exprs hs]
  have := length_pieceNodes r.program (intervalPieces (r.passFz k))
  rw [show pieceNodes r.program (intervalPieces (r.passFz k)) = r.passPn k from rfl] at this
  omega

end SymPlGH.Paper.Section14Record
