module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedLateNodes
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalHubRow
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteMergeAbsentPrefix
public import SymPlGH.Paper.Section14RecordMoveShadedLeafBudget
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalHubNodes
public import SymPlGH.Paper.Section14RecordPlusRunsCoveredShrink

/-!
# The nodes written after the strings of the trees, at the box of the hub (Lemma 14.40, (R3); Lemma 14.22)

In the final digon, at the record with the closed tree of the hub as one tree (`Record.slHubRec`), the nodes `q` of
the program written after the strings of the trees fall into two classes.

* A node of the normal form of the hub, or a node written with or after the box of the hub, occurs in no content of a
  face: the content left by the leaf (`Record.slRf₃`) avoids the nodes of the normal form of the hub, as the content
  of `W` rotated and the retirement of the closed tree of the leaf refer to nodes that do not reach them
  (`Record.slRf₃_free_hub`), and it is a node of a prefix of the record that precedes the box. The trees, with the
  fresh crossings of the hub, lie on the program of the strings (`Record.slHubBoxed_items_low`). So every
  occurrence of such a node stands in the box of the hub.
* Every other node (the normal form of the leaf, the nodes of the rotations, the box of the leaf and its retirement)
  occurs nowhere in the box of the hub, which refers to the normal form of the hub, to the contour of `th₀` and to its
  removed crossings (`Record.slBoxH_free`), nor in a node of an item of `th₀`.

(`Record.slHubBoxed_late_cases`.)
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.TwoSorted SymPlGH.Paper.Section14OpenUnmarked

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit}

section Hub

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ)

/-- **The content left by the leaf avoids the nodes of the normal form of the hub**, on the shore `R`. -/
theorem Record.slRf₃_free_hub (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hFR : Cat.FlatReach) {r : Record} {d N : ℕ} (hI : RunInv K r) (hWE : SLWEnds r d) (hcov : r.Covered Cat K)
    (hside : r.graph.slSide d = true) {T : Record} (hX₃ : (r.slRf₃ ops scale d N).1.Extends T)
    (hB : Backward T.program) {q : ℕ} (hL0 : (r.sbParts d).sLL.2.length ≤ q)
    (hhi : q < (r.slParts d).nx.2.1.1.length) :
    SlFree Cat K T q (r.slRf₃ ops scale d N) := by
  set G := VacGood T.program q with hG
  obtain ⟨⟨mr, hmr⟩, -, -, -⟩ := Record.sb_sLL_spec hI d
  have hr0 : r.program.length ≤ q := by
    have := congrArg List.length hmr; rw [List.length_append] at this; omega
  have hPq : q < (r.slProgram d).length := by
    have : (r.slParts d).nx.2.1.1.length ≤ (r.slProgram d).length := by
      obtain ⟨b, hb⟩ := RTree.norm_grow (r.slTy d) (r.slParts d).nx.2.1
      show _ ≤ (r.slParts d).ny.2.1.1.length
      rw [Record.slParts_ny, hb, List.length_append]; omega
    omega
  have hq : q < T.program.length := by
    obtain ⟨m, hm⟩ := hX₃.program
    obtain ⟨m₃, hm₃⟩ := (slExt_trans (slRotItems_extends ops _ _) (slExt_trans (slRotItems_extends ops _ _)
      (slRetire_ext ops scale _ _ _ N _ _ _ _ (r.slRf₂ ops d))) : (r.slRf₀ d).1.Extends (r.slRf₃ ops scale d N).1).program
    rw [hm, hm₃, List.length_append, List.length_append]
    have e : (r.slRf₀ d).1.program = r.slProgram d := rfl
    rw [e]; omega
  have pre : ∀ p, p < (r.sbParts d).sLL.2.length → G p := fun p hp => slGood_lt hB hq (by omega)
  have hTx : (r.slTx d).NodesBelow (r.sbParts d).sLL.2.length := (Record.sl_pre_x hI d).1
  have hTy : (r.slTy d).NodesBelow (r.sbParts d).sLL.2.length := (sl_pre_y₀ hI d).1
  have hTu : (r.slTu₀ d).NodesBelow (r.sbParts d).sLL.2.length := by
    rw [Record.slTu₀_side_true r d hside]; exact hTy
  -- the extensions along the pipeline
  have X₂ : (r.slRf₂ ops d).1.Extends T :=
    slExt_trans (slRetire_ext ops scale _ _ _ N _ _ _ _ (r.slRf₂ ops d)) hX₃
  have X₁ : (slRotItems ops ((r.slY₀ d).map r.slItemFlag) (r.slRf₀ d)).1.Extends T :=
    slExt_trans (slRotItems_extends ops _ _) X₂
  have X₀ : (r.slRf₀ d).1.Extends T := slExt_trans (slRotItems_extends ops _ _) X₁
  obtain ⟨mS, hmS⟩ := Record.slProgram_extends hI d
  have hextR : r.Extends T := slExt_trans (program_extends' r (r.slProgram d) ⟨mS, hmS⟩) X₀
  have hgrow : Record.ProgGrow r { r with program := T.program } := ⟨hextR.program, rfl, rfl, rfl, rfl, rfl⟩
  have E : Record.ExtOK Cat K r { r with program := T.program } := ⟨hCat, hNew, hK, hI.growInv, hcov, hgrow⟩
  have hon := itemsOn_of_wellTyped hI.typed
  have old : ∀ c < r.exprs.length, T.VacNodeFree Cat K q c ∧ T.VacLegsFree K q c := by
    intro c hc
    refine ⟨fun x hx => ?_, fun la hla i b hib => ?_⟩
    · have e₁ := nodeTagged_of_plusAt (Cat := Cat) (K := K) hx
      rw [nodeTagged_extend hCat hK hI hcov hextR hc] at e₁
      rw [← e₁]
      exact vacLeavesFree_rename E hr0 hq _
    · rw [exprLegs_extend hK hextR hI.backward hI.exprsBelow hon c hc] at hla
      have hin := Record.exprLegs_inProgram K r hI.typed c la hla _ hib
      exact slGood_lt hB hq (by simp only [Item.InProgram] at hin; omega)
  have hWlt : (r.slW d).2.2 < r.exprs.length := by
    obtain ⟨its, hl, -⟩ := hI.contentItems _ hWE.W_mem
    exact Record.exprLegs_lt hl
  have S₀ : SlFree Cat K T q (r.slRf₀ d) := by
    refine ⟨hPq, ?_, ?_⟩
    · show (r.slFormOf (r.slW d).2.2).node < r.exprs.length
      rw [Record.slFormOf_node]; exact hWlt
    · show T.VacNodeFree Cat K q (r.slFormOf (r.slW d).2.2).node ∧ T.VacLegsFree K q (r.slFormOf (r.slW d).2.2).node
      rw [Record.slFormOf_node]; exact old _ hWlt
  have S₁ := slFree_rotItems hB hFR hq ops _ _ X₁ S₀
  have S₂ : SlFree Cat K T q (r.slRf₂ ops d) := slFree_rotItems hB hFR hq ops _ _ X₂ S₁
  -- the nodes of the retirement
  have hstubs : ∀ y ∈ r.slStubs d, G y.2.1 := by
    intro y hy
    rw [Record.sl_stubs_eq] at hy
    rcases List.mem_append.mp hy with hy | hy
    · exact pre _ (RTree.deadCross_node _ hTx y hy)
    · exact pre _ (RTree.deadCross_node _ hTy y hy)
  have ht : (r.slLeafTree d).NodesOK G := by
    obtain ⟨mC, hmC⟩ : ∃ more, T.program = (r.slParts d).ny.2.1.1 ++ more := by
      obtain ⟨m, hm⟩ := X₀.program
      exact ⟨m, by rw [hm]; rfl⟩
    unfold Record.slLeafTree
    simp only [hside, ↓reduceIte]
    rw [Record.slParts_ny]
    refine RTree.norm_nodesOK (r.slTy d) (r.slParts d).nx.2.1 ⟨mC, by rw [hmC, Record.slParts_ny]⟩
      (fun a ha ha' => ?_) (RTree.nodesOK_of_below pre _ hTy)
    omega
  have hc : ∀ y ∈ (r.slTu₀ d).clearStubs.contour, G y.1 := fun y hy =>
    pre _ (RTree.contour_below _ (RTree.nodesBelow_clearStubs _ hTu) y hy)
  have hcups : ∀ c ∈ slStubCups (r.slRf₂ ops d).1.program (r.slTu₀ d) (r.slStubs d), G c.2.2.1 := by
    intro c hc'
    unfold slStubCups at hc'
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hc'
    exact hstubs y (List.mem_filter.mp (List.mem_mergeSort.mp hy)).1
  have hV : ∀ y ∈ r.slV d, G y.1 := fun y hy => pre _ (RTree.contour_below _ hTu y (List.mem_of_mem_take hy))
  have hJI : ∀ y ∈ stretchContour ((r.sbParts d).J ++ (r.sbParts d).I), G y.1 := by
    intro y hy
    obtain ⟨f, hf, hy⟩ := List.mem_flatMap.mp hy
    have := RTree.contour_below f.2 (Record.sb_JI_fine hI d f hf).1 y hy
    exact slGood_lt hB hq (by omega)
  have hsub : ∀ (fs : List (Bool × RTree)), (∀ f ∈ fs, f ∈ (r.sbParts d).J ++ (r.sbParts d).I) →
      ∀ y ∈ stretchContour fs, G y.1 := by
    intro fs hfs y hy
    obtain ⟨f, hf, hy⟩ := List.mem_flatMap.mp hy
    exact hJI y (List.mem_flatMap.mpr ⟨f, hfs f hf, hy⟩)
  have hdual : ∀ (l : List (ℕ × Bool)), (∀ y ∈ l, G y.1) → ∀ y ∈ dualList l, G y.1 := by
    intro l hl y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    exact hl z (List.mem_reverse.mp hz)
  have hCf : ∀ y ∈ r.slCfine d, G y.1 := by
    have hI' := hsub (r.sbParts d).I (fun f hf => List.mem_append_right _ hf)
    have hL' := hsub (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1)
      (fun f hf => (List.mem_filter.mp hf).1)
    intro y hy
    unfold Record.slCfine at hy
    split at hy <;> rcases List.mem_append.mp hy with hy | hy <;>
      first | exact hL' y hy | exact hI' y hy | exact hdual _ hI' y hy | exact hdual _ hL' y hy
  exact slFree_retire hB hFR hq ops scale _ _ _ N _ _ _ _ (r.slRf₂ ops d) hX₃ S₂ ht hc hcups hV
    (fun C hC => by cases hC; exact hCf)

/-- **The trees of the record with the closed tree of the hub as one tree lie on the program of the strings**, in
the final digon on the shore `R`. -/
theorem Record.slHubRec_belowLL {r : Record} (hI : RunInv K r) {d : ℕ} (hfin : r.graph.slFinal d = true)
    (hside : r.graph.slSide d = true) (R : Record) (N : ℕ) :
    ∀ t ∈ (r.slHubRec ops scale R d N).trees, t.NodesBelow (r.sbParts d).sLL.2.length := by
  obtain ⟨⟨mp, hmp⟩, -, -, -⟩ := Record.sb_sLL_spec hI d
  have hprog : r.program.length ≤ (r.sbParts d).sLL.2.length := by rw [hmp, List.length_append]; omega
  have hold : ∀ t ∈ r.trees, t.NodesBelow (r.sbParts d).sLL.2.length := fun t ht =>
    RTree.nodesBelow_le hprog _ (hI.treesBelow t ht)
  have hvx : (r.sbParts d).vx.1.2.NodesBelow (r.sbParts d).sLL.2.length :=
    RTree.nodesBelow_le hprog _ (rerootAt_fine r.graph _ _ (Record.fine_vertex hI _)).1
  have hvy : (r.sbParts d).vy.1.2.NodesBelow (r.sbParts d).sLL.2.length :=
    RTree.nodesBelow_le hprog _ (rerootAt_fine r.graph _ _ (Record.fine_vertex hI _)).1
  have hth : (r.slTh₀ d).NodesBelow (r.sbParts d).sLL.2.length := by
    rw [Record.slTh₀_eq r d hfin, if_pos hside]; exact (Record.sl_pre_x hI d).1
  intro t ht
  simp only [Record.trees, List.mem_append, List.mem_map, List.mem_flatMap] at ht
  rcases ht with ⟨v, hv, rfl⟩ | ⟨s, hs, g, hg, rfl⟩
  · change v ∈ ((r.sbRrTrees d).set (r.sbParts d).iy ((r.sbParts d).vy.1.1, .equality .nil)).set
      (r.sbParts d).ix ((r.sbParts d).vx.1.1, r.slTh₀ d) at hv
    rcases List.mem_or_eq_of_mem_set hv with hv | rfl
    · rcases List.mem_or_eq_of_mem_set hv with hv | rfl
      · unfold Record.sbRrTrees at hv
        rcases List.mem_or_eq_of_mem_set hv with hv | rfl
        · rcases List.mem_or_eq_of_mem_set hv with hv | rfl
          · exact hold v.2 (List.mem_append_left _ (List.mem_map.mpr ⟨v, hv, rfl⟩))
          · exact hvx
        · exact hvy
      · exact trivial
    · exact hth
  · obtain ⟨s₁, hs₁, rfl⟩ := List.mem_map.mp hs
    have hg₁ : g ∈ s₁.2 := by
      split_ifs at hg with h
      · exact (List.mem_filter.mp hg).1
      · exact hg
    unfold Record.slBoxStretches at hs₁
    obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs₁
    have hg₀ : g ∈ s₀.2 := by
      split_ifs at hg₁ with h
      · exact (List.mem_filter.mp hg₁).1
      · exact hg₁
    exact hold g.2 (List.mem_append_right _ (List.mem_flatMap.mpr ⟨s₀, hs₀, List.mem_map.mpr ⟨g, hg₀, rfl⟩⟩))

/-- **The crossings and readout leaves of the record with the closed tree of the hub put into the box lie on the
program of the strings.** -/
theorem Record.slHubBoxed_items_low {r : Record} (hI : RunInv K r) {d : ℕ} (hfin : r.graph.slFinal d = true)
    (hside : r.graph.slSide d = true) (R : Record) (N N' : ℕ) :
    ∀ κ p', ((κ, p') ∈ Record.crossingItems (r.slHubBoxed ops scale R d N N') ∨
      ∃ d', (κ, p', d') ∈ Record.readoutItems (r.slHubBoxed ops scale R d N N')) →
      p' < (r.sbParts d).sLL.2.length := by
  have hbel := Record.slHubRec_belowLL ops scale hI hfin hside R N
  have hth : (r.slTh₀ d).NodesBelow (r.sbParts d).sLL.2.length := by
    rw [Record.slTh₀_eq r d hfin, if_pos hside]; exact (Record.sl_pre_x hI d).1
  have hb : ∀ u ∈ (r.slHubBoxed ops scale R d N N').trees, u.NodesBelow (r.sbParts d).sLL.2.length := by
    intro u hu
    rcases Record.treeBoxed_trees_mem hu with hu | rfl | ⟨j, hj, rfl⟩
    · exact hbel u hu
    · exact trivial
    · exact ⟨RTree.ritems_node_lt _ hth _ (tItem_mem hj), trivial⟩
  rintro κ p' (h | ⟨d', h⟩)
  · unfold Record.crossingItems at h
    obtain ⟨u, hu, hm⟩ := List.mem_flatMap.mp h
    exact RTree.crossKN_below u (hb u hu) _ hm
  · unfold Record.readoutItems at h
    obtain ⟨u, hu, hm⟩ := List.mem_flatMap.mp h
    exact RTree.readKND_below u (hb u hu) _ hm

/-- **The box of the hub avoids every node written after the normal form of the hub and before the box**, on the
shore `R`. -/
theorem Record.slBoxH_free {r : Record} {d N N' : ℕ} (hI : RunInv K r) (hfin : r.graph.slFinal d = true)
    (hside : r.graph.slSide d = true) {T : Record} (hFR : Cat.FlatReach)
    (hXB : (r.slBoxH ops scale d N N').1.Extends T) (hB : Backward T.program) {q : ℕ}
    (hlo : (r.slParts d).nx.2.1.1.length ≤ q) (hhi : q < (r.slRf₃ ops scale d N).1.program.length) :
    SlFree Cat K T q (r.slBoxH ops scale d N N') := by
  set rf := r.slRf₃ ops scale d N with hrf
  set ws := rf.1.program with hws
  set rb := slBoxOf ops scale (!r.graph.slSide d) (r.slHubTree d) N' rf.1 with hrb
  set rbg := slRegroup (r.slTh₀ d).clearStubs.contour.reverse rb with hrbg
  set rbc := slCupChain ws (slStubCups ws (r.slTh₀ d) (r.slStubs d)) rbg with hrbc
  have e₃ : (slRegroupOut (r.slTh₀ d).contour none rbc).1.Extends T := hXB
  have e₂ : rbc.1.Extends T := slExt_trans (slRegroupOut_ext _ none rbc) e₃
  have e₁ : rbg.1.Extends T := slExt_trans (slCupChain_ext _ _ rbg) e₂
  have e₀ : rb.1.Extends T := slExt_trans (slRegroup_ext _ rb) e₁
  have eR : rf.1.Extends T := slExt_trans (slBoxOf_ext ops scale _ _ _ rf.1) e₀
  have hq : q < T.program.length := lt_of_lt_of_le hhi eR.programLength_le
  obtain ⟨⟨mp, hmp⟩, -, -, -⟩ := Record.sb_sLL_spec hI d
  have hnx : (r.sbParts d).sLL.2.length ≤ (r.slParts d).nx.2.1.1.length := by
    obtain ⟨b, hb⟩ := RTree.norm_grow (r.slTx d) ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length)
    rw [Record.slParts_nx, hb]; simp
  have pre : ∀ p, p < (r.sbParts d).sLL.2.length → VacGood T.program q p := fun p hp =>
    slGood_lt hB hq (by omega)
  have hTx : (r.slTx d).NodesBelow (r.sbParts d).sLL.2.length := (Record.sl_pre_x hI d).1
  have hTy : (r.slTy d).NodesBelow (r.sbParts d).sLL.2.length := (sl_pre_y₀ hI d).1
  have hth : (r.slTh₀ d).NodesBelow (r.sbParts d).sLL.2.length := by
    rw [Record.slTh₀_eq r d hfin, if_pos hside]; exact hTx
  -- the normal form of the hub
  have ht : (r.slHubTree d).NodesOK (VacGood T.program q) := by
    obtain ⟨mT, hmT⟩ : ∃ more, T.program = (r.slParts d).nx.2.1.1 ++ more := by
      obtain ⟨m₀, hm₀⟩ := (slExt_trans (slRotItems_extends ops _ _) (slExt_trans (slRotItems_extends ops _ _)
        (slRetire_ext ops scale _ _ _ N _ _ _ _ (r.slRf₂ ops d))) : (r.slRf₀ d).1.Extends rf.1).program
      obtain ⟨m, hm⟩ := eR.program
      obtain ⟨b, hb⟩ := RTree.norm_grow (r.slTy d) (r.slParts d).nx.2.1
      have e : (r.slRf₀ d).1.program = (r.slParts d).ny.2.1.1 := rfl
      refine ⟨b ++ m₀ ++ m, ?_⟩
      rw [hm, hm₀, e, Record.slParts_ny, hb]; simp [List.append_assoc]
    unfold Record.slHubTree
    simp only [hside, ↓reduceIte]
    rw [Record.slParts_nx]
    refine RTree.norm_nodesOK (r.slTx d) _ ⟨mT, by rw [hmT, Record.slParts_nx]⟩ (fun a _ ha' => ?_)
      (RTree.nodesOK_of_below pre _ hTx)
    rw [← Record.slParts_nx] at ha'
    omega
  have hstubs : ∀ y ∈ r.slStubs d, VacGood T.program q y.2.1 := by
    intro y hy
    rw [Record.sl_stubs_eq] at hy
    rcases List.mem_append.mp hy with hy | hy
    · exact pre _ (RTree.deadCross_node _ hTx y hy)
    · exact pre _ (RTree.deadCross_node _ hTy y hy)
  have hcups : ∀ c ∈ slStubCups ws (r.slTh₀ d) (r.slStubs d), VacGood T.program q c.2.2.1 := by
    intro c hc'
    unfold slStubCups at hc'
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hc'
    exact hstubs y (List.mem_filter.mp (List.mem_mergeSort.mp hy)).1
  have F₀ := slFree_boxOf hB hFR hq ops scale _ _ N' rf.1 e₀ hhi ht
  have F₁ := slFree_regroup hB hFR hq _ rb e₁ F₀ fun x hx =>
    pre _ (RTree.contour_below _ (RTree.nodesBelow_clearStubs _ hth) x (List.mem_reverse.mp hx))
  have F₂ := slFree_cupChain hB hFR hq ws _ rbg e₂ F₁ hcups
  exact slFree_regroupOut hB hFR hq _ none rbc e₃ F₂ (fun x hx => pre _ (RTree.contour_below _ hth x hx))
    (fun C hC => by cases hC)

theorem not_occAt_of_vacFree {T : Record} {q c : ℕ} (h : T.VacNodeFree Cat K q c) (hq : q < T.program.length)
    (B : OccBlock) : ¬ OccAt (Cat.plusProgram T.program) (Record.nodeTagged Cat K T c) (Cat.flatAddr T.program q) B := by
  intro hO
  have hv := h.tagged hq
  obtain ⟨e, he, -, bp, hbp, -, hkd⟩ := hO
  rw [hv e he bp hbp] at hkd
  simp at hkd

set_option maxHeartbeats 1000000 in
/-- **The two classes of the nodes written after the strings of the trees, at the box of the hub** (see the head
of the file). -/
theorem Record.slHubBoxed_late_cases (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hFR : Cat.FlatReach) (hF : Cat.FlatCat) {r R : Record} {d N N' : ℕ} (hI : RunInv K r) (hWE : SLWEnds r d)
    (hcov : r.Covered Cat K) (hfin : r.graph.slFinal d = true) (hside : r.graph.slSide d = true)
    (hX₃ : (r.slRf₃ ops scale d N).1.Extends R) (hXB : (r.slBoxH ops scale d N N').1.Extends R)
    (hRB : Backward R.program) (hRE : R.ExprsBackward) (hcovR : R.Covered Cat K)
    (hg₃ : WlpGood (r.slRf₃ ops scale d N).1) (hn₃ : (r.slRf₃ ops scale d N).2.node < (r.slRf₃ ops scale d N).1.exprs.length)
    {q : ℕ} (hlo : (r.sbParts d).sLL.2.length ≤ q) (hq : q < R.program.length) :
    ((∀ f, f < (r.slHubRec ops scale R d N).faces.length → ∀ B,
        ¬ OccAt (Cat.plusProgram (r.slHubRec ops scale R d N).program)
          (Record.nodeTagged Cat K (r.slHubRec ops scale R d N) (Record.faceContent (r.slHubRec ops scale R d N) f))
          (Cat.flatAddr (r.slHubRec ops scale R d N).program q) B) ∧
      ∀ κ p', ((κ, p') ∈ Record.crossingItems (r.slHubBoxed ops scale R d N N') ∨
        ∃ d', (κ, p', d') ∈ Record.readoutItems (r.slHubBoxed ops scale R d N N')) → ∀ b,
        portOccs (Cat.plusProgram (r.slHubRec ops scale R d N).program)
          (Cat.flatAddr (r.slHubRec ops scale R d N).program q)
          (Cat.flatAddr (r.slHubRec ops scale R d N).program p', b) = []) ∨
    ((∀ B, ¬ Record.WBlockAt Cat K (r.slHubBoxed ops scale R d N N') q
        (.content (r.slHubRec ops scale R d N).faces.length B)) ∧
      ∀ i, i < (r.slTh₀ d).ritems.length → ∀ b,
        portOccs (Cat.plusProgram (r.slHubRec ops scale R d N).program)
          (Cat.flatAddr (r.slHubRec ops scale R d N).program q)
          (Cat.flatAddr (r.slHubRec ops scale R d N).program (tItem (r.slTh₀ d) i).node, b) = []) := by
  set S := r.slHubRec ops scale R d N with hS
  set S' := r.slHubBoxed ops scale R d N N' with hS'
  have hSp : S.program = R.program := rfl
  have hSe : S.exprs = R.exprs := rfl
  have hS'p : S'.program = R.program := rfl
  have hS'e : S'.exprs = R.exprs := rfl
  have hX₃S : (r.slRf₃ ops scale d N).1.Extends S := ⟨hX₃.program, hX₃.exprs⟩
  have hfl : S.faces.length = 1 := rfl
  have hc0 : Record.faceContent S 0 = (r.slRf₃ ops scale d N).2.node := rfl
  have hth : (r.slTh₀ d).NodesBelow (r.sbParts d).sLL.2.length := by
    rw [Record.slTh₀_eq r d hfin, if_pos hside]; exact (Record.sl_pre_x hI d).1
  have hitems : ∀ κ p', ((κ, p') ∈ Record.crossingItems S' ∨ ∃ d', (κ, p', d') ∈ Record.readoutItems S') → ∀ b,
      portOccs (Cat.plusProgram S.program) (Cat.flatAddr S.program q) (Cat.flatAddr S.program p', b) = [] := by
    intro κ p' hp b
    have := Record.slHubBoxed_items_low ops scale hI hfin hside R N N' κ p' hp
    exact portOccs_node_later (Cat := Cat) hF hRB hq (by omega) b
  have hold : (∀ B, ¬ OccAt (Cat.plusProgram S.program) (Record.nodeTagged Cat K S (r.slRf₃ ops scale d N).2.node)
      (Cat.flatAddr S.program q) B) →
      ∀ f, f < S.faces.length → ∀ B, ¬ OccAt (Cat.plusProgram S.program)
        (Record.nodeTagged Cat K S (Record.faceContent S f)) (Cat.flatAddr S.program q) B := by
    intro h f hf B
    have : f = 0 := by rw [hfl] at hf; omega
    subst this; rw [hc0]; exact h B
  by_cases h₁ : q < (r.slParts d).nx.2.1.1.length
  · -- a node of the normal form of the hub
    left
    refine ⟨hold fun B => ?_, hitems⟩
    have hF₃ := Record.slRf₃_free_hub ops scale hCat hNew hK hFR hI hWE hcov hside hX₃S hRB hlo h₁
    exact not_occAt_of_vacFree hF₃.2.2.1 hq B
  by_cases h₂ : (r.slRf₃ ops scale d N).1.program.length ≤ q
  · -- a node written with or after the box of the hub
    left
    refine ⟨hold fun B => ?_, hitems⟩
    exact (Record.absent_of_prefix hCat hNew hK hg₃ hX₃S hRE (by unfold Record.Covered; rw [hSe, hSp]; exact hcovR)
      hn₃ h₂ hq).1 B
  · -- every other node: nowhere in the box of the hub
    right
    refine ⟨fun B hB => ?_, fun i hi b => ?_⟩
    · have hXB' : (r.slBoxH ops scale d N N').1.Extends S' := ⟨hXB.program, hXB.exprs⟩
      have hfree := Record.slBoxH_free ops scale (d := d) (N := N) (N' := N') hI hfin hside hFR hXB' hRB
        (q := q) (by omega) (by omega)
      obtain ⟨-, hO⟩ := hB
      have hc : Record.faceContent S' S.faces.length = (r.slBoxH ops scale d N N').2.node := by
        unfold Record.faceContent; rw [hS', hS]; unfold Record.slHubBoxed; rw [Record.treeBoxed_getD_box]
      rw [hc] at hO
      exact not_occAt_of_vacFree hfree.2.2.1 hq B hO
    · have hlt := RTree.ritems_node_lt _ hth _ (tItem_mem hi)
      exact portOccs_node_later (Cat := Cat) hF hRB hq (by omega) b

end Hub

section Run

variable {n : ℕ} {Pr : Presentation n n} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp}
  {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  {ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f)}
  {test : Bool × RTree × WordProgram → Option ℕ} {scale : ℕ → ℕ}

set_option maxHeartbeats 1000000 in
/-- **The two classes of the nodes written after the strings of the trees, at the box of the hub**, at a record of
the run in the final digon. -/
theorem slHubBoxed_late_cases_of (laws : KitLaws Kt letters decs) (hK : K.DetachedLocal) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters (kgen K)) (hbl : ∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters)
    (hBF : DetachedBoxForm K Kt letters decs test scale) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (hFR : Cat.FlatReach) (hF : Cat.FlatCat)
    {x : Input D} {r r' : Record} {d N N' : ℕ} (hH : Holds D K Kt letters decs PM x r)
    (ha : Applies r .shadedLeaf d) (hPG : PlusInv Cat K (r.slGrow d))
    (hop : shadedLeafOpAt ops test scale r d = some r') (hH' : Holds D K Kt letters decs PM x r')
    (hcov' : Record.Covered Cat K r') (hfin : r.graph.slFinal d = true) (hside : r.graph.slSide d = true)
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (hN' : test (!r.graph.slSide d, r.slHubTree d, r.slProgram d) = some N')
    {q : ℕ} (hlo : (r.sbParts d).sLL.2.length ≤ q) (hq : q < r'.program.length) :
    ((∀ f, f < (r.slHubRec ops scale r' d N).faces.length → ∀ B,
        ¬ OccAt (Cat.plusProgram (r.slHubRec ops scale r' d N).program)
          (Record.nodeTagged Cat K (r.slHubRec ops scale r' d N) (Record.faceContent (r.slHubRec ops scale r' d N) f))
          (Cat.flatAddr (r.slHubRec ops scale r' d N).program q) B) ∧
      ∀ κ p', ((κ, p') ∈ Record.crossingItems (r.slHubBoxed ops scale r' d N N') ∨
        ∃ d', (κ, p', d') ∈ Record.readoutItems (r.slHubBoxed ops scale r' d N N')) → ∀ b,
        portOccs (Cat.plusProgram (r.slHubRec ops scale r' d N).program)
          (Cat.flatAddr (r.slHubRec ops scale r' d N).program q)
          (Cat.flatAddr (r.slHubRec ops scale r' d N).program p', b) = []) ∨
    ((∀ B, ¬ Record.WBlockAt Cat K (r.slHubBoxed ops scale r' d N N') q
        (.content (r.slHubRec ops scale r' d N).faces.length B)) ∧
      ∀ i, i < (r.slTh₀ d).ritems.length → ∀ b,
        portOccs (Cat.plusProgram (r.slHubRec ops scale r' d N).program)
          (Cat.flatAddr (r.slHubRec ops scale r' d N).program q)
          (Cat.flatAddr (r.slHubRec ops scale r' d N).program (tItem (r.slTh₀ d) i).node, b) = []) := by
  have hI := hH.1
  have hI' := hH'.1
  have hH₀ := hH
  obtain ⟨-, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -, -, -, -⟩ := hH₀
  obtain ⟨e, hde⟩ := hden.exists_e
  have hWE := slWEnds_of_denotes hde hu hI ha
  obtain ⟨m₀, hm₀⟩ := Record.slProgram_extends hI d
  have hcov : r.Covered Cat K :=
    Record.covered_shrink (r' := r.slGrow d) hCat hK hI.backward hI.exprsBelow ⟨m₀, hm₀⟩ rfl hPG.covered
  obtain ⟨nm₁, Dt₁, _, _, e₁, st₁, ds₁, c₁, y₁, k₁, hAt, -⟩ := slAt_of_holds D hH ha (.inr hside)
  obtain ⟨hok, -, hbe, -⟩ := hAt.hub_pipe laws hK PL ops M hbl hBF hfin hside hN hN'
  obtain ⟨N₁, N₁', h₁, h₁', hp', he', -, -⟩ := shadedLeafOpAt_final_pipeline ops test scale hop hfin
  rw [hN] at h₁; cases h₁
  rw [hN'] at h₁'; cases h₁'
  obtain ⟨⟨⟨m₁, hm₁⟩, ⟨n₁, hn₁⟩⟩, -⟩ := slRetBox_ext_retire ops scale (!r.graph.slSide d) (r.slHubTree d)
    (r.slTh₀ d) N' (r.slStubs d) (r.slTh₀ d).contour 0 none (r.slRf₃ ops scale d N)
  have hXB : (r.slBoxH ops scale d N N').1.Extends r' :=
    ⟨⟨m₁, by rw [hp']; exact hm₁⟩, ⟨n₁, by rw [he']; exact hn₁⟩⟩
  exact Record.slHubBoxed_late_cases ops scale hCat hNew hK hFR hF hI hWE hcov hfin hside (slExt_trans hbe hXB) hXB
    hI'.backward hI'.exprBackward hcov' ⟨hok.backward, hok.below⟩ hok.sound.1 hlo hq

end Run

end SymPlGH.Paper.Section14Record
