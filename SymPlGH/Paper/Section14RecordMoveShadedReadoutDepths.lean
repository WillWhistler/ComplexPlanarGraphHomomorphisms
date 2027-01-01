module

public import SymPlGH.Paper.Section14RecordMoveShadedReadouts
public import SymPlGH.Paper.Section14RecordStepInterface

/-!
# The depths of the readout leaves in the parts of a shaded bigon (Lemma 14.9, proof of Lemma 14.23)

The re-rooted trees of the two ends of the bigon and the two grafts have readout leaves of the old trees of the
record: of the trees of the ends and of the hanging trees of the bigon's stretches. The program of the parts only
grows. So when the readout leaves of the record have depths at most the length of its program
(`Record.ReadoutDepths`), the readout leaves of the parts have depths at most the length of the program after the
string of the left trees (`Record.sbParts_readoutDepths`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- The readout leaves of a vertex tree looked up (or of the default leg that ends nowhere) have depths at most the
length of the program. -/
theorem Record.readoutDepths_vertex {r : Record} (hD : r.ReadoutDepths) (i : ℕ) :
    ∀ y ∈ (r.vertexTrees.getD i (0, .equality .nil)).2.readoutLeaves, y.2.2.2 ≤ r.program.length := by
  intro y hy
  by_cases h : i < r.vertexTrees.length
  · rw [List.getD_eq_getElem _ _ h] at hy
    exact hD _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, List.getElem_mem h, rfl⟩)) y hy
  · rw [List.getD_eq_default _ _ (by omega)] at hy
    simp [RTree.readoutLeaves, RForest.readoutLeaves] at hy

/-- **The readout leaves of the parts of a shaded bigon read below the program of the parts**: those of the
re-rooted trees of both ends and of both grafts have depths at most the length of the program after the string of
the left trees. -/
theorem Record.sbParts_readoutDepths {K : RecordKit} {r : Record} (hI : RunInv K r) (hD : r.ReadoutDepths)
    (d : ℕ) :
    (∀ y ∈ (r.sbParts d).vx.1.2.readoutLeaves, y.2.2.2 ≤ (r.sbParts d).sLL.2.length) ∧
    (∀ y ∈ (r.sbParts d).vy.1.2.readoutLeaves, y.2.2.2 ≤ (r.sbParts d).sLL.2.length) ∧
    (∀ y ∈ (r.sbParts d).xg.readoutLeaves, y.2.2.2 ≤ (r.sbParts d).sLL.2.length) ∧
    (∀ y ∈ (r.sbParts d).yg.readoutLeaves, y.2.2.2 ≤ (r.sbParts d).sLL.2.length) := by
  obtain ⟨⟨more, hm⟩, -⟩ := Record.sb_sLL_spec hI d
  have hlen : r.program.length ≤ (r.sbParts d).sLL.2.length := by rw [hm, List.length_append]; omega
  have hs : ∀ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, ∀ y ∈ f.2.readoutLeaves, y.2.2.2 ≤ r.program.length := by
    intro f hf y hy
    rcases List.mem_append.mp hf with hf | hf
    · exact hD _ (r.mem_trees_lookup _ f hf) y hy
    · exact hD _ (r.mem_trees_lookup _ f hf) y hy
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · have := Record.readoutDepths_vertex hD (r.sbParts d).ix y
      (readoutLeaves_sbRerootAt_sub r.graph r.sbKeyBound
        (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil))
        (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d))) y hy)
    omega
  · have := Record.readoutDepths_vertex hD (r.sbParts d).iy y
      (readoutLeaves_sbRerootAt_sub r.graph r.sbKeyBound
        (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil))
        (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d))) y hy)
    omega
  · obtain ⟨f, hf, -, hyf⟩ :=
      readoutLeaves_xgR_sub (2 * r.sbKeyBound) (r.sbParts d).sI.1 ((r.sbParts d).J ++ (r.sbParts d).I) y hy
    have := hs f hf y hyf
    omega
  · obtain ⟨f, hf, -, hyf⟩ := readoutLeaves_ygR_sub ((r.sbParts d).J ++ (r.sbParts d).I)
      ((List.range (r.sbParts d).sL.1.length).map fun i => 2 * r.sbKeyBound + 1 + i) (r.sbParts d).sL.1 y hy
    have := hs f hf y hyf
    omega

end SymPlGH.Paper.Section14Record
