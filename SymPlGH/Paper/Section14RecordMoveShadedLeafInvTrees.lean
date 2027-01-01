module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafFields
public import SymPlGH.Paper.Section14RecordMoveShadedLeafReadouts
public import SymPlGH.Paper.Section14RecordMoveShadedInvTrees

/-!
# The shaded doubled leaf on records: the trees and the stretches after the move (Lemma 14.9(b), proof of Lemma 14.23)

After the shaded doubled leaf (`shadedLeafOpAt`) the vertex trees are those of the record before it but the trees of
the two ends of the bigon: the tree of the leaf is gone and the tree of the hub is its new tree in normal form
(`Record.slHubTree`); in the final digon no tree is left. The stretches are the surviving stretches renumbered by
rank. So the trees are in normal form (`shadedLeafOp_treesNormal`), refer to the program and their readout leaves
fit (`shadedLeafOp_treesBelow`, `shadedLeafOp_fit`), and the stretches are keyed by distinct darts of the code after
the move and lie on shaded faces (`shadedLeafOp_stretchesKeyed`, `shadedLeafOp_stretchesShaded`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

section Trees

variable (ops : KitFormOps K Kt letters bank Gen) (test : Bool × RTree × WordProgram → Option ℕ)
  (scale : ℕ → ℕ) {r r' : Record} {d : ℕ}

/-- **The vertex trees after the shaded doubled leaf** are the new tree of the hub and vertex trees of the record
before it. -/
theorem shadedLeafOp_vertex_cases (h : shadedLeafOpAt ops test scale r d = some r') :
    ∀ v ∈ r'.vertexTrees, v.2 = r.slHubTree d ∨ ∃ w ∈ r.vertexTrees, v.2 = w.2 := by
  obtain ⟨-, -, -, -, hc⟩ := shadedLeafOp_some ops test scale h
  intro v hv
  rcases hc with ⟨-, -, hvt, -⟩ | ⟨-, hvt, -⟩
  · rw [hvt] at hv; cases hv
  · rw [hvt] at hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    have hw' := List.mem_of_mem_eraseIdx hw
    rcases List.mem_or_eq_of_mem_set hw' with hw' | rfl
    · exact Or.inr ⟨w, hw', rfl⟩
    · exact Or.inl rfl

/-- **The stretches after the shaded doubled leaf** are surviving stretches of the record before it, renumbered. -/
theorem shadedLeafOp_stretch_mem (h : shadedLeafOpAt ops test scale r d = some r') :
    ∀ s ∈ r'.stretches, ∃ s' ∈ r.stretches, ubKeep r.graph d s'.1 = true ∧
      s = (rankBelow (ubKeep r.graph d) s'.1, s'.2) := by
  obtain ⟨-, -, -, -, hc⟩ := shadedLeafOp_some ops test scale h
  intro s hs
  rcases hc with ⟨-, -, -, hst, -⟩ | ⟨-, -, hst⟩
  · rw [hst] at hs; cases hs
  · rw [hst] at hs
    obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs
    exact ⟨s', (List.mem_filter.mp hs').1, (List.mem_filter.mp hs').2, rfl⟩

/-- **The trees after the shaded doubled leaf** are the new tree of the hub and trees of the record before it. -/
theorem shadedLeafOp_trees_cases (h : shadedLeafOpAt ops test scale r d = some r') :
    ∀ t ∈ r'.trees, t = r.slHubTree d ∨ t ∈ r.trees := by
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
    rcases shadedLeafOp_vertex_cases ops test scale h v hv with e | ⟨w, hw, e⟩
    · exact Or.inl e
    · exact Or.inr (List.mem_append_left _ (List.mem_map.mpr ⟨w, hw, e.symm⟩))
  · obtain ⟨s, hs, ht'⟩ := List.mem_flatMap.mp ht
    obtain ⟨s', hs', -, rfl⟩ := shadedLeafOp_stretch_mem ops test scale h s hs
    exact Or.inr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨s', hs', ht'⟩))

/-- **The trees after the shaded doubled leaf are in normal form.** -/
theorem shadedLeafOp_treesNormal (hn : r.TreesNormal) (h : shadedLeafOpAt ops test scale r d = some r') :
    r'.TreesNormal := by
  refine ⟨fun v hv => ?_, fun s hs t ht => ?_⟩
  · rcases shadedLeafOp_vertex_cases ops test scale h v hv with e | ⟨w, hw, e⟩
    · rw [e]
      obtain ⟨t, s, hts⟩ := sl_hubTree_norm r d
      rw [hts]; exact Record.norm_vertexNormal _ _
    · rw [e]; exact hn.1 w hw
  · obtain ⟨s', hs', -, rfl⟩ := shadedLeafOp_stretch_mem ops test scale h s hs
    exact hn.2 s' hs' t ht

/-- **The trees after the shaded doubled leaf refer to its program, and their readout leaves fit.** -/
theorem shadedLeafOp_trees_fine (hI : RunInv K r) (h : shadedLeafOpAt ops test scale r d = some r') :
    ∀ t ∈ r'.trees, t.NodesBelow r'.program.length ∧ t.ReadoutsFit r'.program := by
  obtain ⟨-, -, -, ⟨more, hm⟩, -⟩ := shadedLeafOp_some ops test scale h
  obtain ⟨m₀, hm₀⟩ := Record.slProgram_extends hI d
  have hB : Backward (r.slProgram d) := by
    show Backward (r.slParts d).ny.2.1.1
    exact (Record.sl_norm_y hI d shadedKit₀ false).backward
  obtain ⟨hhb, hhf⟩ := Record.slHubTree_fine hI d
  intro t ht
  rw [hm]
  rcases shadedLeafOp_trees_cases ops test scale h t ht with rfl | ht
  · exact ⟨RTree.nodesBelow_mono (by simp) _ hhb, RTree.readoutsFit_append _ _ hB _ hhb hhf⟩
  · have hb := hI.treesBelow t ht
    have hf := hI.fit t ht
    rw [hm₀, List.append_assoc]
    exact ⟨RTree.nodesBelow_mono (by simp) _ hb, RTree.readoutsFit_append _ _ hI.backward _ hb hf⟩

theorem shadedLeafOp_treesBelow (hI : RunInv K r) (h : shadedLeafOpAt ops test scale r d = some r') :
    ∀ t ∈ r'.trees, t.NodesBelow r'.program.length :=
  fun t ht => (shadedLeafOp_trees_fine ops test scale hI h t ht).1

theorem shadedLeafOp_fit (hI : RunInv K r) (h : shadedLeafOpAt ops test scale r d = some r') :
    ∀ t ∈ r'.trees, t.ReadoutsFit r'.program :=
  fun t ht => (shadedLeafOp_trees_fine ops test scale hI h t ht).2

/-- **The stretches after the shaded doubled leaf are keyed** by distinct darts of the code after the move. -/
theorem shadedLeafOp_stretchesKeyed (hI : RunInv K r) (h : shadedLeafOpAt ops test scale r d = some r') :
    (r'.stretches.map Prod.fst).Nodup ∧ ∀ s ∈ r'.stretches, s.1 < r'.graph.count := by
  obtain ⟨-, hg, -, -, hc⟩ := shadedLeafOp_some ops test scale h
  rcases hc with ⟨-, -, -, hst, -⟩ | ⟨-, -, hst⟩
  · rw [hst]; simp
  · rw [hst, hg]; exact sl_stretches_keyed hI d

/-- **The stretches after the shaded doubled leaf lie on edges of shaded faces.** -/
theorem shadedLeafOp_stretchesShaded (hI : RunInv K r) (h : shadedLeafOpAt ops test scale r d = some r') :
    ∀ s ∈ r'.stretches, r'.graph.shaded.getD s.1 false = true := by
  obtain ⟨-, hg, -, -, -⟩ := shadedLeafOp_some ops test scale h
  intro s hs
  obtain ⟨s', hs'', hk, rfl⟩ := shadedLeafOp_stretch_mem ops test scale h s hs
  rw [hg]
  show (((List.range r.graph.count).filter (ubKeep r.graph d)).map fun i => r.graph.shaded.getD i false).getD
    (rankBelow (ubKeep r.graph d) s'.1) false = true
  rw [getD_restrict_map _ _ _ _ (hI.stretchesKeyed.2 s' hs'') hk]
  exact hI.stretchesShaded s' hs''

end Trees

end SymPlGH.Paper.Section14Record
