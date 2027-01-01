module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedNormRun
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedPreCover
public import SymPlGH.Paper.Section14RecordMoveShadedLeafInvFaces
public import SymPlGH.Paper.Section14RecordMoveShadedLeafExtends

/-!
# The faces and trees of the shaded doubled leaf before its normal forms (proof of Lemma 14.23)

Before the normal forms of the shaded doubled leaf at the dart `d` the trees are the vertex trees with the trees
`Record.slTx` and `Record.slTy` at the two ends of the bigon (the closed tree of the leaf, and the tree of the hub with
the graft, or closed in the final digon) and the surviving hanging trees (`Record.slPreTrees`); the two normal forms,
with their data, are `Record.slStepsT`. The faces other than the face `W` across the leaf read their old items
re-rooted (`Record.slPreFaces`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

namespace Record

variable (r : Record) (d : ℕ)

/-- **The trees before the normal forms of the shaded doubled leaf.** -/
def slPreTrees : List RTree := r.sbTreesWith d (r.slTx d) (r.slTy d)

/-- **The steps of the two normal forms of the shaded doubled leaf**, with their data. -/
def slStepsT : List TStep := (r.slTx d).normT (r.sbS₀ d) ++ (r.slTy d).normT (r.slParts d).nx.2.1

theorem slStepsT_step : (r.slStepsT d).map TStep.step = (r.slParts d).steps := by
  simp only [slStepsT, List.map_append, RTree.normT_step, SBParts.steps, Record.slParts_ny]
  rfl

/-- The faces other than the face `W` across the leaf. -/
def slOtherIdx : List ℕ := (List.range r.faces.length).filter fun i => decide (i ≠ Section14Record.faceOf r (r.graph.L d))

/-- **The faces other than `W` before the normal forms**: their old items re-rooted. -/
def slPreFaces : List (List ℕ × List (List RItem) × ℕ) :=
  (r.slOtherIdx d).map fun i =>
    ((r.faces.getD i ([], [], 0)).1, (r.faces.getD i ([], [], 0)).2.1.map (List.map (r.slRR d)),
      (r.faces.getD i ([], [], 0)).2.2)

theorem slRR_eq_sbRR : r.slRR d = r.sbRR d := rfl

theorem slPreFaces_length : (r.slPreFaces d).length = (r.slOtherIdx d).length := by simp [slPreFaces]

theorem slPreFaces_getD {j : ℕ} (hj : j < (r.slOtherIdx d).length) :
    (r.slPreFaces d).getD j ([], [], 0) =
      ((r.faces.getD ((r.slOtherIdx d)[j]) ([], [], 0)).1,
        (r.faces.getD ((r.slOtherIdx d)[j]) ([], [], 0)).2.1.map (List.map (r.slRR d)),
        (r.faces.getD ((r.slOtherIdx d)[j]) ([], [], 0)).2.2) := by
  unfold slPreFaces
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]

theorem slOtherIdx_lt {j : ℕ} (hj : j < (r.slOtherIdx d).length) : (r.slOtherIdx d)[j] < r.faces.length := by
  have hm := List.getElem_mem hj
  generalize (r.slOtherIdx d)[j] = i at hm ⊢
  unfold slOtherIdx at hm
  exact List.mem_range.mp (List.mem_filter.mp hm).1

theorem slOtherIdx_ne {j : ℕ} (hj : j < (r.slOtherIdx d).length) :
    (r.slOtherIdx d)[j] ≠ Section14Record.faceOf r (r.graph.L d) := by
  have hm := List.getElem_mem hj
  generalize (r.slOtherIdx d)[j] = i at hm ⊢
  unfold slOtherIdx at hm
  simpa using (List.mem_filter.mp hm).2

end Record

end SymPlGH.Paper.Section14Record
