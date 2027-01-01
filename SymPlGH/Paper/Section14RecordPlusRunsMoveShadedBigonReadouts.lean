module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafReadouts
public import SymPlGH.Paper.Section14RecordMoveShadedInvTrees
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedPlus

/-!
# The shaded bigon keeps the readout leaves split (Lemma 14.9(a), proof of Lemma 14.23)

The readout leaves of the trees of the two ends of the bigon before their normal forms are readout leaves of the
trees of the record (`Record.sb_preX_readouts_mem`, `Record.sb_preY_readouts_mem`); the normal forms keep them split
(`Record.sb_nx_readoutsSplit`, `Record.sb_ny_readoutsSplit`), and so does the shaded bigon with its forms
(`sbF_moveSpecReadouts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

/-- **The readout leaves of the tree of the end `x` before its normal form are readout leaves of the trees of the
record.** -/
theorem Record.sb_preX_readouts_mem (r : Record) (d : ℕ) :
    ∀ o ∈ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2).readoutLeaves,
      ∃ u ∈ r.trees, o ∈ u.readoutLeaves := by
  intro o ho
  have hv := readoutLeaves_sbRerootAt_sub_slr r.graph r.sbKeyBound
    (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)) (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d)))
  have hg := readoutLeaves_xgR_sub_slr (2 * r.sbKeyBound) (r.sbParts d).sI.1 ((r.sbParts d).J ++ (r.sbParts d).I)
  rcases RTree.readoutLeaves_sbSubstCorner_sub_slr _ _ _ o ho with ho | ho
  · exact Record.vertex_getD_readouts (hv o ho)
  · obtain ⟨f, hf, -, ho'⟩ := hg o ho
    exact ⟨f.2, r.sb_JI_trees d hf, ho'⟩

/-- **The readout leaves of the tree of the end `y` before its normal form are readout leaves of the trees of the
record.** -/
theorem Record.sb_preY_readouts_mem (r : Record) (d : ℕ) :
    ∀ o ∈ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2).readoutLeaves,
      ∃ u ∈ r.trees, o ∈ u.readoutLeaves := by
  intro o ho
  have hv := readoutLeaves_sbRerootAt_sub_slr r.graph r.sbKeyBound
    (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)) (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d)))
  have hg := readoutLeaves_ygR_sub_slr ((r.sbParts d).J ++ (r.sbParts d).I)
    ((List.range (r.sbParts d).sL.1.length).map fun i => 2 * r.sbKeyBound + 1 + i) (r.sbParts d).sL.1
  rcases RTree.readoutLeaves_sbSubstCorner_sub_slr _ _ _ o ho with ho | ho
  · exact Record.vertex_getD_readouts (hv o ho)
  · obtain ⟨f, hf, -, ho'⟩ := hg o ho
    exact ⟨f.2, r.sb_JI_trees d hf, ho'⟩

section Parts

variable {K : RecordKit} {r : Record} (hI : RunInv K r) (hR : r.ReadoutsSplit) (d : ℕ)
include hI hR

/-- The normal form at `x` of the shaded bigon has split readout leaves over its program. -/
theorem Record.sb_nx_readoutsSplit : (r.sbParts d).nx.1.ReadoutsSplit (r.sbParts d).nx.2.1.1 := by
  obtain ⟨⟨m, hm⟩, -, -, -⟩ := Record.sb_sLL_spec hI d
  have hx := Record.sb_pre_x hI d
  refine RTree.readoutsSplit_norm _ _ hx.1 ?_
  show RTree.ReadoutsSplit (r.sbParts d).sLL.2 _
  rw [hm]
  exact RTree.readoutsSplit_of_sub (T := r.trees) (fun u hu => RTree.readoutsSplit_append m (hR u hu))
    (r.sb_preX_readouts_mem d)

/-- The normal form at `y` of the shaded bigon has split readout leaves over its program. -/
theorem Record.sb_ny_readoutsSplit : (r.sbParts d).ny.1.ReadoutsSplit (r.sbParts d).ny.2.1.1 := by
  obtain ⟨⟨m, hm⟩, -, -, -⟩ := Record.sb_sLL_spec hI d
  obtain ⟨m', hm'⟩ := (Record.sb_norm_x hI d shadedKit₀ false).grow
  have hy := Record.sb_pre_y hI d
  refine RTree.readoutsSplit_norm _ _ hy.1 ?_
  show RTree.ReadoutsSplit (r.sbParts d).nx.2.1.1 _
  rw [hm', hm, List.append_assoc]
  exact RTree.readoutsSplit_of_sub (T := r.trees) (fun u hu => RTree.readoutsSplit_append (m ++ m') (hR u hu))
    (r.sb_preY_readouts_mem d)

end Parts

section Move

variable {n : ℕ} {P : Presentation n n} {Rp : ResiduePalette P} (D : FramedProductData P Rp)
  {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The shaded bigon with its forms keeps the readout leaves split.** -/
theorem sbF_moveSpecReadouts (ops : KitFormOps K Kt letters bank Gen) :
    MoveSpecReadouts Cat K D Kt letters decs PM .shadedBigon (fun r d => some (r.sbF d ops)) := by
  intro x r d hH _ _ _ hR r' hop
  have hI := hH.1
  simp only [Option.some.injEq] at hop
  subst hop
  obtain ⟨more, hm, -⟩ := Record.sbF_program r d ops
  intro t ht
  rw [Record.sbF_trees] at ht
  rw [hm]
  rcases Record.sb_trees_cases r d t ht with rfl | rfl | ht
  · obtain ⟨m, hm'⟩ := Record.sb_program_grow_nx hI d
    rw [hm', List.append_assoc]
    exact RTree.readoutsSplit_append _ (Record.sb_nx_readoutsSplit hI hR d)
  · rw [Record.sb_program r d]
    exact RTree.readoutsSplit_append _ (Record.sb_ny_readoutsSplit hI hR d)
  · obtain ⟨⟨m, hm'⟩, -⟩ := Record.sb_extends hI d
    rw [hm', List.append_assoc]
    exact RTree.readoutsSplit_append _ (hR t ht)

end Move

end SymPlGH.Paper.Section14Record
