module

public import SymPlGH.Paper.Section14RecordMoveShadedFormsCount
public import SymPlGH.Paper.Section14RecordMoveWBBareSpec

/-!
# The shaded bigon on records: the trees and the stretches after the move (Lemma 14.9(a), proof of Lemma 14.23)

After the shaded bigon (`Record.sb`, and `Record.sbF` with the stored forms) the trees are those of the record
before it, but the trees of `x` and `y`, which are the normal forms `nx` and `ny`. So the trees are in normal form
(`Record.sb_treesNormal`), every vertex tree has a leaf or is the empty equality tensor (`Record.sb_vertexLeaves`),
the trees refer to the program and their readout leaves fit (`Record.sbF_treesBelow`, `Record.sbF_fit`). The
stretches are the surviving stretches renumbered by rank: they are keyed by distinct darts of the code after the move
(`Record.sb_stretchesKeyed`) and lie on shaded faces (`Record.sb_stretchesShaded`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

namespace Record

/-- **The trees after the shaded bigon** are the two normal forms and trees of the record before it. -/
theorem sb_trees_cases (r : Record) (d : ℕ) :
    ∀ t ∈ (r.sb d).trees, t = (r.sbParts d).nx.1 ∨ t = (r.sbParts d).ny.1 ∨ t ∈ r.trees := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · rw [Record.sb_vertexTrees] at h
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    rcases List.mem_or_eq_of_mem_set hw with hw | rfl
    · rcases List.mem_or_eq_of_mem_set hw with hw | rfl
      · exact Or.inr (Or.inr (List.mem_append_left _ (List.mem_map.mpr ⟨w, hw, rfl⟩)))
      · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · rw [Record.sb_stretches] at h
    obtain ⟨s, hs, ht'⟩ := List.mem_flatMap.mp h
    obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs
    exact Or.inr (Or.inr (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨s', (List.mem_filter.mp hs').1, ht'⟩)))

/-- **The vertex trees after the shaded bigon** are the two normal forms and vertex trees of the record before it. -/
theorem sb_vertex_cases (r : Record) (d : ℕ) :
    ∀ v ∈ (r.sb d).vertexTrees, v.2 = (r.sbParts d).nx.1 ∨ v.2 = (r.sbParts d).ny.1 ∨
      ∃ w ∈ r.vertexTrees, v.2 = w.2 := by
  intro v hv
  rw [Record.sb_vertexTrees] at hv
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
  rcases List.mem_or_eq_of_mem_set hw with hw | rfl
  · rcases List.mem_or_eq_of_mem_set hw with hw | rfl
    · exact Or.inr (Or.inr ⟨w, hw, rfl⟩)
    · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)

/-- **The stretches after the shaded bigon** are stretches of the record before it. -/
theorem sb_stretch_mem (r : Record) (d : ℕ) :
    ∀ s ∈ (r.sb d).stretches, ∃ s' ∈ r.stretches, ubKeep r.graph d s'.1 = true ∧
      s = (rankBelow (ubKeep r.graph d) s'.1, s'.2) := by
  intro s hs
  rw [Record.sb_stretches] at hs
  obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs
  exact ⟨s', (List.mem_filter.mp hs').1, (List.mem_filter.mp hs').2, rfl⟩

theorem norm_vertexNormal (t : RTree) (s : WordProgram × ℕ) : (t.norm s).1.VertexNormal :=
  (RTree.norm_normal' t s).symm

/-- **The trees after the shaded bigon are in normal form.** -/
theorem sb_treesNormal {r : Record} (hn : r.TreesNormal) (d : ℕ) : (r.sb d).TreesNormal := by
  refine ⟨fun v hv => ?_, fun s hs t ht => ?_⟩
  · rcases sb_vertex_cases r d v hv with h | h | ⟨w, hw, h⟩
    · rw [h]; exact norm_vertexNormal _ _
    · rw [h]; exact norm_vertexNormal _ _
    · rw [h]; exact hn.1 w hw
  · obtain ⟨s', hs', -, rfl⟩ := sb_stretch_mem r d s hs
    exact hn.2 s' hs' t ht

/-- **Every vertex tree after the shaded bigon has a leaf or is the empty equality tensor.** -/
theorem sb_vertexLeaves {r : Record} (hn : r.TreesNormal) (d : ℕ) :
    ∀ v ∈ (r.sb d).vertexTrees, 0 < v.2.leaves ∨ v.2 = .equality .nil :=
  fun v hv => RTree.VertexNormal.leaves_pos_or_dead ((sb_treesNormal hn d).1 v hv)

/-- **The stretches after the shaded bigon are keyed** by distinct darts of the code after the move. -/
theorem sb_stretchesKeyed {r : Record} (hs : (r.stretches.map Prod.fst).Nodup ∧ ∀ s ∈ r.stretches, s.1 < r.graph.count)
    (d : ℕ) : ((r.sb d).stretches.map Prod.fst).Nodup ∧ ∀ s ∈ (r.sb d).stretches, s.1 < (r.sb d).graph.count := by
  refine ⟨?_, fun s hs' => ?_⟩
  · rw [Record.sb_stretches, List.map_map]
    have e : ((r.stretches.filter fun s => ubKeep r.graph d s.1).map
        (Prod.fst ∘ fun s : ℕ × List (Bool × RTree) => (rankBelow (ubKeep r.graph d) s.1, s.2))) =
        ((r.stretches.map Prod.fst).filter (ubKeep r.graph d)).map (rankBelow (ubKeep r.graph d)) := by
      rw [List.filter_map]; simp [Function.comp_def]
    rw [e]
    refine (hs.1.filter _).map_on fun x hx y hy hxy => ?_
    exact rankBelow_injective _ (List.mem_filter.mp hx).2 (List.mem_filter.mp hy).2 hxy
  · obtain ⟨s', hs'', hk, rfl⟩ := sb_stretch_mem r d s hs'
    rw [Record.sb_graph]
    exact rankBelow_lt _ (hs.2 s' hs'') hk

/-- **The stretches after the shaded bigon lie on edges of shaded faces.** -/
theorem sb_stretchesShaded {r : Record} (hc : ∀ s ∈ r.stretches, s.1 < r.graph.count)
    (hs : ∀ s ∈ r.stretches, r.graph.shaded.getD s.1 false = true) (d : ℕ) :
    ∀ s ∈ (r.sb d).stretches, (r.sb d).graph.shaded.getD s.1 false = true := by
  intro s hs'
  obtain ⟨s', hs'', hk, rfl⟩ := sb_stretch_mem r d s hs'
  rw [Record.sb_graph]
  show (((List.range r.graph.count).filter (ubKeep r.graph d)).map fun i => r.graph.shaded.getD i false).getD
    (rankBelow (ubKeep r.graph d) s'.1) false = true
  rw [getD_restrict_map _ _ _ _ (hc s' hs'') hk]
  exact hs s' hs''

section Program

variable {r : Record} (hI : RunInv K r) (d : ℕ)
include hI

/-- **The trees after the shaded bigon refer to its program, and their readout leaves fit.** -/
theorem sb_trees_fine : ∀ t ∈ (r.sb d).trees,
    t.NodesBelow (r.sb d).program.length ∧ t.ReadoutsFit (r.sb d).program := by
  have hx := Record.sb_pre_x hI d
  have hy := Record.sb_pre_y hI d
  obtain ⟨okx, bx, -, fx, -⟩ := RTree.norm_spec shadedKit₀ false
    (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2)
    ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length)
    (Record.sb_sLL_spec hI d).2.1 hx.1 hx.2.1 hx.2.2
  obtain ⟨oky, by', -, fy, -⟩ := RTree.norm_spec shadedKit₀ false
    (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2)
    (r.sbParts d).nx.2.1 (Record.sb_norm_x hI d shadedKit₀ false).backward hy.1 hy.2.1 hy.2.2
  have hp : (r.sb d).program = (r.sbParts d).ny.2.1.1 := Record.sb_program r d
  obtain ⟨more, hm₀⟩ := oky.grow
  have hm : (r.sbParts d).ny.2.1.1 = (r.sbParts d).nx.2.1.1 ++ more := hm₀
  have fx' : (r.sbParts d).nx.1.ReadoutsFit (r.sbParts d).nx.2.1.1 := fx
  obtain ⟨⟨c, hc⟩, -⟩ := Record.sb_extends hI d
  intro t ht
  rcases sb_trees_cases r d t ht with rfl | rfl | h
  · have hb : (r.sbParts d).nx.1.NodesBelow (r.sbParts d).nx.2.1.1.length := bx
    refine ⟨?_, ?_⟩
    · rw [hp, hm]; exact RTree.nodesBelow_mono (by simp) _ hb
    · rw [hp, hm]
      exact RTree.readoutsFit_append _ _ (Record.sb_norm_x hI d shadedKit₀ false).backward _ hb fx'
  · exact ⟨by rw [hp]; exact by', by rw [hp]; exact fy⟩
  · refine ⟨?_, ?_⟩
    · rw [hc]; exact RTree.nodesBelow_mono (by simp) t (hI.treesBelow t h)
    · rw [hc]; exact RTree.readoutsFit_append _ _ hI.backward t (hI.treesBelow t h) (hI.fit t h)

variable (ops : KitFormOps K Kt letters bank Gen)

/-- **The trees after the shaded bigon with its forms refer to its program.** -/
theorem sbF_treesBelow : ∀ t ∈ (r.sbF d ops).trees, t.NodesBelow (r.sbF d ops).program.length := by
  intro t ht
  obtain ⟨more, hm, -⟩ := sbF_program r d ops
  rw [hm]
  exact RTree.nodesBelow_mono (by simp) t (sb_trees_fine hI d t ht).1

/-- **The readout leaves of the trees after the shaded bigon with its forms fit their strings.** -/
theorem sbF_fit : ∀ t ∈ (r.sbF d ops).trees, t.ReadoutsFit (r.sbF d ops).program := by
  intro t ht
  obtain ⟨more, hm, -⟩ := sbF_program r d ops
  rw [hm]
  exact RTree.readoutsFit_append _ _ (Record.sb_backward hI d) t (sb_trees_fine hI d t ht).1
    (sb_trees_fine hI d t ht).2

end Program

end Record

end SymPlGH.Paper.Section14Record
