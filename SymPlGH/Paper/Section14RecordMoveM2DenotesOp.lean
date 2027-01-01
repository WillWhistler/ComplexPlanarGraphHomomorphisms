module

public import SymPlGH.Paper.Section14RecordMoveM2InvReroot
public import SymPlGH.Paper.Section14RecordMoveM2InvKeysSub
public import SymPlGH.Paper.Section14RecordMoveM2InvRun

/-!
# The fields of the record after the contraction (Lemma 14.8)

The graph, the program, the vertex trees and the stretches of the record after the contraction with its cups (`m2Core`), read off
its definition (`m2Core_graph_d`, `m2Core_program_d`, `m2Core_vertexTrees_d`, `m2Core_stretches_d`); the stretches are keyed by
distinct darts in range (`m2Core_stretchesKeyed_d`). The program written for the pieces extends the old one
(`m2dWrite_facts`), the merged tree before its normal form refers to it with keys below `2B + 1` and fitting readout
leaves (`m2dMerge_facts`), so its normal form changes the naming only at fresh keys (`m2dMerge_normOK`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {K : RecordKit} {r r' : Record} {d : ℕ}

namespace Record

variable (r : Record) (d : ℕ)

/-- The pieces of the moved interval. -/
def m2dPs : List (ℕ × Bool) := intervalPieces (r.m2Interval (r.m2z d))

/-- The program with the string of the pieces, and its node. -/
def m2dWy : WordProgram × ℕ := m2Write r.program (r.m2dPs d)

/-- The merged tree before its normal form. -/
def m2dMerge : RTree :=
  m2Merge (r.m2dPs d) (2 * r.keyBound) (r.m2dWy d).2 (r.rerootAt r.keyBound (r.graph.m2ra (r.m2z d)))
    (r.rerootAt r.keyBound (r.graph.R (r.graph.L (r.m2z d))))

/-- The normal form of the merged tree, with its program, next fresh key and steps. -/
def m2dNf : RTree × (WordProgram × ℕ) × List NormStep :=
  (r.m2dMerge d).norm ((r.m2dWy d).1, 2 * r.keyBound + 1)

end Record

theorem m2Core_graph_d (h : m2Core r d = some r') : r'.graph = r.graph.m2Code (r.m2z d) := by
  unfold m2Core at h; simp only [Option.some.injEq] at h; subst h; rfl

theorem m2Core_program_d (h : m2Core r d = some r') : r'.program = (r.m2dNf d).2.1.1 := by
  unfold m2Core at h; simp only [Option.some.injEq] at h; subst h; rfl

theorem m2Core_vertexTrees_d (h : m2Core r d = some r') : r'.vertexTrees =
    (rankBelow (r.graph.m2Keep (r.m2z d)) (r.graph.m2ra (r.m2z d)), (r.m2dNf d).1) ::
      (r.vertexTrees.filter fun v => !(r.atVertex v.1 (r.graph.R (r.m2z d)) || v.1 == r.m2z d ||
        r.atVertex v.1 (r.graph.R (r.graph.L (r.m2z d))))).map fun v =>
          (rankBelow (r.graph.m2Keep (r.m2z d)) v.1, v.2) := by
  unfold m2Core at h; simp only [Option.some.injEq] at h; subst h; rfl

theorem m2Core_stretches_d (h : m2Core r d = some r') :
    r'.stretches = ((List.range r.graph.count).filter fun i => r.graph.m2Keep (r.m2z d) i && r.graph.shadedAt i).map
      fun i =>
      (rankBelow (r.graph.m2Keep (r.m2z d)) i,
        r.stretchOf i ++ if i = r.graph.R (r.graph.m2ra (r.m2z d)) then r.m2Interval (r.m2z d) else []) := by
  unfold m2Core at h; simp only [Option.some.injEq] at h; subst h; rfl

/-- **The stretches after the contraction are keyed by distinct darts in range.** -/
theorem m2Core_stretchesKeyed_d (h : m2Core r d = some r') :
    (r'.stretches.map Prod.fst).Nodup ∧ ∀ s ∈ r'.stretches, s.1 < r'.graph.count := by
  rw [m2Core_stretches_d h]
  refine ⟨?_, ?_⟩
  · rw [List.map_map]
    refine (List.nodup_range.filter _).map_on fun x hx y hy hxy => ?_
    have h₁ := (List.mem_filter.mp hx).2
    have h₂ := (List.mem_filter.mp hy).2
    simp only [Bool.and_eq_true] at h₁ h₂
    exact rankBelow_injective _ h₁.1 h₂.1 hxy
  · intro s hs
    simp only [List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true] at hs
    obtain ⟨i, ⟨hi, hk, -⟩, rfl⟩ := hs
    rw [m2Core_graph_d h]
    exact rankBelow_lt _ hi hk

/-! ## The program and the merged tree -/

mutual
theorem RTree.pieces_below_d {b : ℕ} : ∀ t : RTree, t.NodesBelow b → ∀ x ∈ t.pieces, x.1 < b
  | .equality cs, h => RForest.pieces_below_d cs h
  | .crossing _ p _ c, h => by
    intro x hx
    simp only [RTree.pieces, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | hx | rfl
    · exact h.1
    · exact RTree.pieces_below_d c h.2 x hx
    · exact h.1
  | .readout _ _ p _, h => by
    intro x hx
    simp only [RTree.pieces, List.mem_singleton] at hx
    subst hx; exact h
  | .corner _, _ => by simp [RTree.pieces]

theorem RForest.pieces_below_d {b : ℕ} : ∀ cs : RForest, cs.NodesBelow b → ∀ x ∈ cs.pieces, x.1 < b
  | .nil, _ => by simp [RForest.pieces]
  | .cons t rest, h => by
    intro x hx
    simp only [RForest.pieces, List.mem_append] at hx
    rcases hx with hx | hx
    · exact RTree.pieces_below_d t h.1 x hx
    · exact RForest.pieces_below_d rest h.2 x hx
end

theorem lt_keyBound_d (r : Record) {t : RTree} (ht : t ∈ r.rtrees) {κ : ℕ} (hκ : κ ∈ t.keys) : κ < r.keyBound := by
  have : κ ∈ r.usedKeys := List.mem_append_left _ (List.mem_flatMap.mpr ⟨t, ht, hκ⟩)
  have h₁ : ∀ {l : List ℕ} {x : ℕ}, x ∈ l → x ≤ l.foldr max 0 := by
    intro l
    induction l with
    | nil => intro x h; exact absurd h List.not_mem_nil
    | cons y l ih =>
      intro x h
      rcases List.mem_cons.mp h with rfl | h
      · exact le_max_left _ _
      · exact (ih h).trans (le_max_right _ _)
  have := h₁ this
  unfold Record.keyBound
  omega

/-- The trees of a stretch are trees of the record. -/
theorem stretch_mem_rtrees_d {i : ℕ} {g : Bool × RTree} (hg : g ∈ r.stretchOf i) : g.2 ∈ r.rtrees := by
  unfold Record.stretchOf at hg
  cases hl : r.stretches.lookup i with
  | none => rw [hl] at hg; simp at hg
  | some l =>
    rw [hl, Option.getD_some] at hg
    obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.mp hl
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨(i, l), by rw [e]; simp, List.mem_map_of_mem hg⟩)

/-- The tree at a dart is a tree of the record when its vertex has one. -/
theorem treeAt_mem_d {j : ℕ} (hj : ∃ v ∈ r.vertexTrees, r.atVertex v.1 j = true) :
    r.treeAt j ∈ r.vertexTrees := by
  obtain ⟨v, hv, ha⟩ := hj
  have hs : (r.vertexTrees.find? fun v => r.atVertex v.1 j).isSome := by
    rw [List.find?_isSome]; exact ⟨v, hv, ha⟩
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hs
  simp only [Record.treeAt, hw, Option.getD_some]
  exact List.mem_of_find?_eq_some hw

/-- **The trees of the moved interval are trees of the record.** -/
theorem interval_mem_d (hz : ∃ v ∈ r.vertexTrees, r.atVertex v.1 (r.m2z d) = true) {g : Bool × RTree}
    (hg : g ∈ r.m2Interval (r.m2z d)) : g.2 ∈ r.rtrees := by
  simp only [Record.m2Interval, List.mem_append] at hg
  rcases hg with (hg | hg) | hg
  · exact stretch_mem_rtrees_d hg
  · split at hg
    · simp at hg
    · simp only [List.mem_singleton] at hg
      subst hg
      exact List.mem_append_left _ (List.mem_map_of_mem (treeAt_mem_d hz))
  · exact stretch_mem_rtrees_d hg

/-- **The program written for the pieces** extends the old one and refers backwards; with pieces, its node reads the
string of the pieces. -/
theorem m2dWrite_facts (hI : RunInvCore K r) (hz : ∃ v ∈ r.vertexTrees, r.atVertex v.1 (r.m2z d) = true) :
    (∃ more, (r.m2dWy d).1 = r.program ++ more) ∧ Backward (r.m2dWy d).1 ∧
    (r.m2dPs d ≠ [] → (r.m2dWy d).2 < (r.m2dWy d).1.length ∧
      (r.m2dWy d).1.word (r.m2dWy d).2 = piecesWord r.program (r.m2dPs d)) := by
  by_cases hp : r.m2dPs d = []
  · have e : r.m2dWy d = (r.program, 0) := by simp [Record.m2dWy, m2Write, hp]
    rw [e]
    exact ⟨⟨[], by simp⟩, hI.backward, fun h => absurd hp h⟩
  · have e : r.m2dWy d = writePieces r.program (r.m2dPs d) := by simp [Record.m2dWy, m2Write, hp]
    have hb : ∀ x ∈ r.m2dPs d, x.1 < r.program.length := by
      intro x hx
      simp only [Record.m2dPs, intervalPieces, List.mem_flatMap] at hx
      obtain ⟨t, ht, hx⟩ := hx
      exact RTree.pieces_below_d t.2 (hI.treesBelow _ (interval_mem_d hz ht)) x hx
    obtain ⟨h₁, h₂, h₃, h₄, -⟩ := writePieces_spec hI.backward _ hp hb
    rw [e]
    exact ⟨h₁, h₂, fun _ => ⟨h₃, h₄⟩⟩

/-- The keys of a re-rooted tree lie below twice the bound. -/
theorem rerootAt_keys_d {j : ℕ} (hj : ∃ v ∈ r.vertexTrees, r.atVertex v.1 j = true) :
    ∀ κ ∈ (r.rerootAt r.keyBound j).keys, κ < 2 * r.keyBound := by
  have ht : (r.treeAt j).2 ∈ r.rtrees := List.mem_append_left _ (List.mem_map_of_mem (treeAt_mem_d hj))
  intro κ hκ
  unfold Record.rerootAt at hκ
  split at hκ
  · have := lt_keyBound_d r ht hκ; omega
  · obtain ⟨l₁, l₂, hp, hs⟩ := RTree.keys_rerootIn_subperm r.keyBound (r.graph.cornerNames.getD j 0) (r.treeAt j).2
      (.corner (r.graph.cornerNames.getD (r.treeAt j).1 0))
    have hm := hs.subset hκ
    simp only [List.mem_append, List.mem_map, RTree.keys, List.not_mem_nil, or_false] at hm
    rcases hm with hm | ⟨κ', hκ', rfl⟩
    · have := lt_keyBound_d r ht (hp.mem_iff.mpr (List.mem_append_left _ hm)); omega
    · have := lt_keyBound_d r ht (hp.mem_iff.mpr (List.mem_append_right _ hκ')); omega

variable (hI : RunInvCore K r) (hx : ∃ v ∈ r.vertexTrees, r.atVertex v.1 (r.graph.m2ra (r.m2z d)) = true)
  (hx' : ∃ v ∈ r.vertexTrees, r.atVertex v.1 (r.graph.R (r.graph.L (r.m2z d))) = true)
  (hz : ∃ v ∈ r.vertexTrees, r.atVertex v.1 (r.m2z d) = true)

include hI hx hx' hz in
/-- **The merged tree before its normal form** refers to the program written for the pieces, has its keys below the
next fresh key and its readout leaves fitting. -/
theorem m2dMerge_facts :
    (r.m2dMerge d).NodesBelow (r.m2dWy d).1.length ∧ (∀ κ ∈ (r.m2dMerge d).keys, κ < 2 * r.keyBound + 1) ∧
    (r.m2dMerge d).ReadoutsFit (r.m2dWy d).1 := by
  obtain ⟨⟨more, hm⟩, -, hy⟩ := m2dWrite_facts (d := d) hI hz
  have tx : (r.treeAt (r.graph.m2ra (r.m2z d))).2 ∈ r.rtrees :=
    List.mem_append_left _ (List.mem_map_of_mem (treeAt_mem_d hx))
  have tx' : (r.treeAt (r.graph.R (r.graph.L (r.m2z d)))).2 ∈ r.rtrees :=
    List.mem_append_left _ (List.mem_map_of_mem (treeAt_mem_d hx'))
  obtain ⟨b₁, f₁, -⟩ := rerootAt_facts (r := r) (ws := r.program) r.keyBound (r.graph.m2ra (r.m2z d))
    (hI.treesBelow _ tx) (hI.fit _ tx)
  obtain ⟨b₂, f₂, -⟩ := rerootAt_facts (r := r) (ws := r.program) r.keyBound (r.graph.R (r.graph.L (r.m2z d)))
    (hI.treesBelow _ tx') (hI.fit _ tx')
  have hlen : r.program.length ≤ (r.m2dWy d).1.length := by rw [hm, List.length_append]; omega
  have g₁ : (r.rerootAt r.keyBound (r.graph.m2ra (r.m2z d))).ReadoutsFit (r.m2dWy d).1 := by
    rw [hm]; exact RTree.readoutsFit_of_append _ _ hI.backward _ b₁ f₁
  have g₂ : (r.rerootAt r.keyBound (r.graph.R (r.graph.L (r.m2z d)))).ReadoutsFit (r.m2dWy d).1 := by
    rw [hm]; exact RTree.readoutsFit_of_append _ _ hI.backward _ b₂ f₂
  have k₁ := rerootAt_keys_d hx
  have k₂ := rerootAt_keys_d hx'
  unfold Record.m2dMerge m2Merge
  split
  · refine ⟨⟨RTree.nodesBelow_le hlen _ b₁, RTree.nodesBelow_le hlen _ b₂, trivial⟩, ?_, ⟨g₁, g₂, trivial⟩⟩
    intro κ hκ
    simp only [RTree.keys, RForest.keys, List.mem_append, List.not_mem_nil, or_false] at hκ
    rcases hκ with hκ | hκ
    · have := k₁ κ hκ; omega
    · have := k₂ κ hκ; omega
  · rename_i hp
    refine ⟨⟨⟨(hy hp).1, RTree.nodesBelow_le hlen _ b₁⟩, RTree.nodesBelow_le hlen _ b₂, trivial⟩, ?_,
      ⟨g₁, g₂, trivial⟩⟩
    intro κ hκ
    simp only [m2Raw, RTree.keys, RForest.keys, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hκ
    rcases hκ with (rfl | hκ) | hκ
    · omega
    · have := k₁ κ hκ; omega
    · have := k₂ κ hκ; omega

include hI hx hx' hz in
/-- **The normal form of the merged tree** grows the program, refers backwards and names only fresh keys. -/
theorem m2dMerge_normOK (Kt : OpenKit) :
    NormOK ((r.m2dWy d).1, 2 * r.keyBound + 1) (r.m2dNf d).2.1 (r.m2dNf d).2.2 := by
  obtain ⟨-, hB, -⟩ := m2dWrite_facts (d := d) hI hz
  obtain ⟨a₁, a₂, a₃⟩ := m2dMerge_facts hI hx hx' hz
  exact (RTree.norm_spec Kt false _ ((r.m2dWy d).1, 2 * r.keyBound + 1) hB a₁ a₂ a₃).1

end SymPlGH.Paper.Section14Record
