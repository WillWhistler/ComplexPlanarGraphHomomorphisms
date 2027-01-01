module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedBigonReadouts
public import SymPlGH.Paper.Section14RecordPlusRunsNodeShapeSpec

/-!
# The shaded bigon and the shaded doubled leaf keep the node shape of the readout leaves (Lemmas 14.9(a), 14.11,
# 14.17)

The readout leaves of the trees of the two ends before their normal forms are readout leaves of the trees of the
record (`Record.sb_preX_readouts_mem`, `Record.slTx_readouts_mem`, and at `y`); the normal forms keep the node shape
(`RTree.readoutsNodeShape_norm`): `Record.sb_nx_readoutsNodeShape`, `Record.sl_nx_readoutsNodeShape` and at `y`, the
tree of the hub and the leaf tree after the shaded doubled leaf (`Record.slHubTree_readoutsNodeShape`,
`Record.slLeafTree_readoutsNodeShape`). The other trees after the moves are trees of the record over a grown
program: `sbF_moveSpecNodeShape`, `sl_moveSpecNodeShape`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

section Parts

variable {K : RecordKit} {r : Record} (hI : RunInv K r) (hR : r.ReadoutsSplit) (hN : r.ReadoutsNodeShape) (d : ℕ)
include hI hR hN

/-- The normal form at `x` of the shaded bigon keeps the node shape over its program. -/
theorem Record.sb_nx_readoutsNodeShape : (r.sbParts d).nx.1.ReadoutsNodeShape (r.sbParts d).nx.2.1.1 := by
  obtain ⟨⟨m, hm⟩, -, -, -⟩ := Record.sb_sLL_spec hI d
  have hx := Record.sb_pre_x hI d
  refine RTree.readoutsNodeShape_norm _ _ hx.1 ?_ ?_
  · show RTree.ReadoutsSplit (r.sbParts d).sLL.2 _
    rw [hm]
    exact RTree.readoutsSplit_of_sub (T := r.trees) (fun u hu => RTree.readoutsSplit_append m (hR u hu))
      (r.sb_preX_readouts_mem d)
  · show RTree.ReadoutsNodeShape (r.sbParts d).sLL.2 _
    rw [hm]
    exact RTree.readoutsNodeShape_of_sub (T := r.trees) (fun u hu => RTree.readoutsNodeShape_append m (hN u hu))
      (r.sb_preX_readouts_mem d)

/-- The normal form at `y` of the shaded bigon keeps the node shape over its program. -/
theorem Record.sb_ny_readoutsNodeShape : (r.sbParts d).ny.1.ReadoutsNodeShape (r.sbParts d).ny.2.1.1 := by
  obtain ⟨⟨m, hm⟩, -, -, -⟩ := Record.sb_sLL_spec hI d
  obtain ⟨m', hm'⟩ := (Record.sb_norm_x hI d shadedKit₀ false).grow
  have hy := Record.sb_pre_y hI d
  refine RTree.readoutsNodeShape_norm _ _ hy.1 ?_ ?_
  · show RTree.ReadoutsSplit (r.sbParts d).nx.2.1.1 _
    rw [hm', hm, List.append_assoc]
    exact RTree.readoutsSplit_of_sub (T := r.trees) (fun u hu => RTree.readoutsSplit_append (m ++ m') (hR u hu))
      (r.sb_preY_readouts_mem d)
  · show RTree.ReadoutsNodeShape (r.sbParts d).nx.2.1.1 _
    rw [hm', hm, List.append_assoc]
    exact RTree.readoutsNodeShape_of_sub (T := r.trees)
      (fun u hu => RTree.readoutsNodeShape_append (m ++ m') (hN u hu)) (r.sb_preY_readouts_mem d)

/-- The normal form at `x` of the shaded doubled leaf keeps the node shape over its program. -/
theorem Record.sl_nx_readoutsNodeShape : (r.slParts d).nx.1.ReadoutsNodeShape (r.slParts d).nx.2.1.1 := by
  obtain ⟨⟨m, hm⟩, -, -, -⟩ := Record.sb_sLL_spec hI d
  have hx := Record.sl_pre_x hI d
  rw [Record.slParts_nx]
  refine RTree.readoutsNodeShape_norm _ _ hx.1 ?_ ?_
  · show (r.slTx d).ReadoutsSplit (r.sbParts d).sLL.2
    rw [hm]
    exact RTree.readoutsSplit_of_sub (T := r.trees) (fun u hu => RTree.readoutsSplit_append m (hR u hu))
      (r.slTx_readouts_mem d)
  · show (r.slTx d).ReadoutsNodeShape (r.sbParts d).sLL.2
    rw [hm]
    exact RTree.readoutsNodeShape_of_sub (T := r.trees) (fun u hu => RTree.readoutsNodeShape_append m (hN u hu))
      (r.slTx_readouts_mem d)

/-- The normal form at `y` of the shaded doubled leaf keeps the node shape over its program. -/
theorem Record.sl_ny_readoutsNodeShape : (r.slParts d).ny.1.ReadoutsNodeShape (r.slParts d).ny.2.1.1 := by
  obtain ⟨⟨m, hm⟩, -, -, -⟩ := Record.sb_sLL_spec hI d
  obtain ⟨m', hm'⟩ := (Record.sl_norm_x hI d shadedKit₀ false).grow
  have hy := Record.sl_pre_y hI d
  rw [Record.slParts_ny]
  refine RTree.readoutsNodeShape_norm _ _ hy.1 ?_ ?_
  · show (r.slTy d).ReadoutsSplit (r.slParts d).nx.2.1.1
    rw [hm', hm, List.append_assoc]
    exact RTree.readoutsSplit_of_sub (T := r.trees) (fun u hu => RTree.readoutsSplit_append (m ++ m') (hR u hu))
      (r.slTy_readouts_mem d)
  · show (r.slTy d).ReadoutsNodeShape (r.slParts d).nx.2.1.1
    rw [hm', hm, List.append_assoc]
    exact RTree.readoutsNodeShape_of_sub (T := r.trees)
      (fun u hu => RTree.readoutsNodeShape_append (m ++ m') (hN u hu)) (r.slTy_readouts_mem d)

/-- **The tree of the hub after the shaded doubled leaf keeps the node shape**, over every program extending the
program of the normal forms. -/
theorem Record.slHubTree_readoutsNodeShape {ws : WordProgram} (hws : ∃ more, ws = r.slProgram d ++ more) :
    (r.slHubTree d).ReadoutsNodeShape ws := by
  obtain ⟨more, rfl⟩ := hws
  obtain ⟨m, hm⟩ := (Record.sl_norm_y hI d shadedKit₀ false).grow
  have hy : r.slProgram d = (r.slParts d).ny.2.1.1 := rfl
  unfold Record.slHubTree
  split
  · rw [hy, hm, List.append_assoc]
    exact RTree.readoutsNodeShape_append _ (Record.sl_nx_readoutsNodeShape hI hR hN d)
  · rw [hy]
    exact RTree.readoutsNodeShape_append _ (Record.sl_ny_readoutsNodeShape hI hR hN d)

/-- **The leaf tree, in normal form, keeps the node shape** over every program extending the program of the normal
forms. -/
theorem Record.slLeafTree_readoutsNodeShape {ws : WordProgram} (hws : ∃ more, ws = r.slProgram d ++ more) :
    (r.slLeafTree d).ReadoutsNodeShape ws := by
  obtain ⟨more, rfl⟩ := hws
  obtain ⟨m, hm⟩ := (Record.sl_norm_y hI d shadedKit₀ false).grow
  have hy : r.slProgram d = (r.slParts d).ny.2.1.1 := rfl
  unfold Record.slLeafTree
  split
  · rw [hy]
    exact RTree.readoutsNodeShape_append _ (Record.sl_ny_readoutsNodeShape hI hR hN d)
  · rw [hy, hm, List.append_assoc]
    exact RTree.readoutsNodeShape_append _ (Record.sl_nx_readoutsNodeShape hI hR hN d)

end Parts

section Move

variable {n : ℕ} {P : Presentation n n} {Rp : ResiduePalette P} (D : FramedProductData P Rp)
  {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The shaded bigon with its forms keeps the node shape of the readout leaves.** -/
theorem sbF_moveSpecNodeShape (ops : KitFormOps K Kt letters bank Gen) :
    MoveSpecNodeShape Cat K D Kt letters decs PM .shadedBigon (fun r d => some (r.sbF d ops)) := by
  intro x r d hH _ _ _ hR hN r' hop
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
    exact RTree.readoutsNodeShape_append _ (Record.sb_nx_readoutsNodeShape hI hR hN d)
  · rw [Record.sb_program r d]
    exact RTree.readoutsNodeShape_append _ (Record.sb_ny_readoutsNodeShape hI hR hN d)
  · obtain ⟨⟨m, hm'⟩, -⟩ := Record.sb_extends hI d
    rw [hm', List.append_assoc]
    exact RTree.readoutsNodeShape_append _ (hN t ht)

/-- **The shaded doubled leaf keeps the node shape of the readout leaves.** -/
theorem sl_moveSpecNodeShape (ops : KitFormOps K Kt letters bank Gen) (test : Bool × RTree × WordProgram → Option ℕ)
    (scale : ℕ → ℕ) : MoveSpecNodeShape Cat K D Kt letters decs PM .shadedLeaf (shadedLeafOp ops test scale) := by
  intro x r d hH _ _ _ hR hN r' hop
  have hI := hH.1
  obtain ⟨-, -, -, ⟨more, hm⟩, hcase⟩ := shadedLeafOp_some ops test scale hop
  rcases hcase with ⟨-, -, hvt, hst, -⟩ | ⟨-, hvt, hst⟩
  · intro t ht
    simp [Record.trees, hvt, hst] at ht
  · intro t ht
    rw [hm]
    rcases List.mem_append.mp ht with ht | ht
    · rw [hvt] at ht
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      have hw' := List.mem_of_mem_eraseIdx hw
      rcases List.mem_or_eq_of_mem_set hw' with hw' | rfl
      · obtain ⟨m', hm'⟩ := Record.slProgram_extends hI (r.graph.slDart d)
        rw [hm', List.append_assoc]
        exact RTree.readoutsNodeShape_append _ (hN w.2 (vertex_mem_trees_sl (w := w) r hw'))
      · exact Record.slHubTree_readoutsNodeShape hI hR hN (r.graph.slDart d) ⟨more, rfl⟩
    · rw [hst] at ht
      obtain ⟨s, hs, ht⟩ := List.mem_flatMap.mp ht
      obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs
      have hs'' := (List.mem_filter.mp hs').1
      obtain ⟨m', hm'⟩ := Record.slProgram_extends hI (r.graph.slDart d)
      rw [hm', List.append_assoc]
      exact RTree.readoutsNodeShape_append _
        (hN t (List.mem_append_right _ (List.mem_flatMap.mpr ⟨s', hs'', ht⟩)))

end Move

end SymPlGH.Paper.Section14Record
