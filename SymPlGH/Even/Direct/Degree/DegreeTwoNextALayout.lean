module

public import SymPlGH.Even.Direct.Degree.DegreeTwoNextADrawing

/-!
# The node layout after the degree-two move of case A

See Section 14. The nodes of the drawing after the move of case A are the
nodes of the live map after the cut (`tag0WriteASwept_layout`): the corners of the survivors (the fused corner at
`dx'`), the COPY nodes (the fused COPY node at the merged vertex), the physical material of `physicalA` and the old
nodes of `oldA`. The exchange of names of the fusion fixes every node away from the fusion (`awayA_fix`), so the old
nodes are the old nodes renamed by the contraction of `z` and the junctions of the pass and of the two clearings
(`oldA_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The leg of the fused corner of case A before the exchange of names names no ribbon of the new drawing, and the
two legs are distinct. -/
theorem tag0WriteASwept_legA (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d) (b : ℕ)
    (hb : ∀ e ∈ m.2.1.map Prod.fst, e < b) :
    tag0LegA M hostIn root stem fringe d b ≠
      linkEnd (root (M.face (M.degreeTwoBlack d))) (stem (M.face (M.degreeTwoBlack d))) ∧
    tag0LegA M hostIn root stem fringe d b ∉
      (T.tag0WriteASwept M hostIn legs root stem fringe d b m).2.1.map Prod.fst := by
  obtain ⟨-,-,-,-,sPhys,-,-,-,-,-,-⟩ := degreeTwo_separation T M m W.wf hostIn legs physical old
    root stem fringe W.coloured W.nodes W.phys W.ends W.copyLegs W.paths W.shored W.stemOld W.stemYs W.stemsApart
    W.leafOlds d z
  have D := tagB_darts W.coloured z
  dsimp only at D
  obtain ⟨-,dxB,dx'B,-⟩ := D
  obtain ⟨stX,-⟩ := W.stem_in dxB
  obtain ⟨stX',-⟩ := W.stem_in dx'B
  set dz := M.degreeTwoBlack d with hdz
  set dx := M.pair (M.rot dz) with hdx
  set dx' := M.face dz with hdx'
  set fs := tag0PathA M hostIn stem fringe d with hfs
  have phys := List.nodup_append.mp sPhys
  have physL := List.nodup_append.mp phys.1
  have endX' : linkEnd (root dx') (stem dx') ∈ linkLegs (root dx') (stem dx') := linkEnd_mem _ _
  have ne : tag0LegA M hostIn root stem fringe d b ≠ linkEnd (root dx') (stem dx') := by
    unfold tag0LegA
    rw [linkEnd_passLinks]
    split_ifs
    · intro h
      exact physL.2.2 _ (List.mem_append_right _ (linkEnd_mem _ _)) _ (List.mem_append_right _ endX') h
    · intro h
      have := hb _ (stX' _ (List.mem_append_left _ endX'))
      have := sweepName_ge b 0 0
      rw [← h] at *; omega
  refine ⟨ne,fun hin => ?_⟩
  set ℓA := tag0LegA M hostIn root stem fringe d b with hℓA
  set m₃ := T.clearOpt (T.tag0ClearXA M hostIn legs root stem fringe d b m) (M.shore dx) (root dx') (stem dx')
    (chainX'A M legs root d b) (sweepName b 3 0) (chainOut (sweepName b 3 0) (chainX'A M legs root d b)) m.1.length
    with hm₃
  have eqn : (T.tag0WriteASwept M hostIn legs root stem fringe d b m).2.1 =
      (m₃.replaceRegion [] [] [ℓA,linkEnd (root dx') (stem dx'),
        mergeRename (stemPairs (hostIn dz) (hostName (M.name dz)) (stem dz)) (hostIn dx')]
        [(ℓA,(m₃.2.1.lookup ℓA).getD 0)]).2.1.map fun r => (Equiv.swap ℓA (linkEnd (root dx') (stem dx')) r.1,r.2) :=
    congrArg (fun L => L.map fun r => (Equiv.swap ℓA (linkEnd (root dx') (stem dx')) r.1,r.2))
      (T.permCopy_names_eq _ _ _)
  rw [eqn] at hin
  simp only [List.map_map,List.mem_map,Function.comp_def] at hin
  obtain ⟨r,hr,hrA⟩ := hin
  have hr' : r.1 ∈ (m₃.replaceRegion [] [] [ℓA,linkEnd (root dx') (stem dx'),
      mergeRename (stemPairs (hostIn dz) (hostName (M.name dz)) (stem dz)) (hostIn dx')]
      [(ℓA,(m₃.2.1.lookup ℓA).getD 0)]).2.1.map Prod.fst := List.mem_map_of_mem hr
  have e : r.1 = linkEnd (root dx') (stem dx') := by
    have := congrArg (Equiv.swap ℓA (linkEnd (root dx') (stem dx'))) hrA
    rw [Equiv.swap_apply_self,Equiv.swap_apply_left] at this
    exact this
  rw [e] at hr'
  rcases (mem_names_replaceRegion _ _ _ _ _ _).mp hr' with ⟨-,hI⟩ | hF
  · exact hI (by simp)
  · simp at hF; exact ne hF.symm

/-- The host ribbon read by the corner of a black dart other than `dx'` is not renamed by the contraction of `z`. -/
theorem hostIn_keptZ (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (dzB : M.degreeTwoBlack d ∈ M.blackDarts) (rr : M.rot (M.rot (M.degreeTwoBlack d)) = M.degreeTwoBlack d) :
    ∀ o ∈ M.blackDarts, o ≠ M.face (M.degreeTwoBlack d) → KeptZ M hostIn root stem d (hostIn o) := by
  intro o oB ox
  have col := W.coloured
  have K₀ := keptZ_of_written T M m hostIn legs physical old root stem fringe W d dzB rr
  obtain ⟨olt,ob⟩ := (M.mem_blackDarts o).mp oB
  obtain ⟨p,plt,hp⟩ := col.face_surj o olt
  have pB : p ∈ M.blackDarts := (M.mem_blackDarts p).mpr ⟨plt,by rw [← col.blackFace p plt,hp]; exact ob⟩
  have pz : p ≠ M.degreeTwoBlack d := fun e => ox (by rw [← hp,e])
  have path := W.paths p pB
  rw [hp] at path
  rcases hostPath_end _ _ _ path with h | ⟨f,hf,h⟩
  · rw [h]; exact (K₀.2.2 p pB pz).2
  · rw [h]; exact K₀.1 p pB f hf _ (by simp [leafRibbons])

/-- The nodes of the fringe leaves of a black dart other than `dz` are not renamed by the contraction of `z`. -/
theorem fringe_fixZ (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (dzB : M.degreeTwoBlack d ∈ M.blackDarts) (rr : M.rot (M.rot (M.degreeTwoBlack d)) = M.degreeTwoBlack d) :
    ∀ j ∈ M.blackDarts, j ≠ M.degreeTwoBlack d → ∀ x ∈ portList ((fringe j).flatMap (FringeLeaf.nodes T)),
      KeptZ M hostIn root stem d x := by
  intro j hj jz x hx
  have K₀ := keptZ_of_written T M m hostIn legs physical old root stem fringe W d dzB rr
  rw [portList_flatMap] at hx
  obtain ⟨f,hf,hx⟩ := List.mem_flatMap.mp hx
  have := (leafNodes_portList T f).subset hx
  simp only [List.mem_cons,List.mem_append] at this
  have inR : ∀ y ∈ leafRibbons f, KeptZ M hostIn root stem d y := K₀.1 j hj f hf
  rcases this with h | h | h | h | h
  · rw [h]
    rcases hostIn_of_hostPath _ _ _ (W.paths j hj) f hf with h' | h'
    · rw [h']; exact (K₀.2.2 j hj jz).2
    · obtain ⟨g,hg,hx'⟩ := List.mem_flatMap.mp h'
      exact K₀.1 j hj g hg _ hx'
  · rw [h]; exact inR _ (by simp [leafRibbons])
  · exact inR _ (by simp [leafRibbons,h])
  · exact inR _ (by simp [leafRibbons,h])
  · exact inR _ (leafOld_mem_ribbons f x h)

/-- The nodes of the stem of a black dart other than `dz` are not renamed by the contraction of `z`. -/
theorem stem_fixZ (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (dzB : M.degreeTwoBlack d ∈ M.blackDarts) (rr : M.rot (M.rot (M.degreeTwoBlack d)) = M.degreeTwoBlack d)
    (label : ℕ) :
    ∀ j ∈ M.blackDarts, j ≠ M.degreeTwoBlack d → ∀ x ∈ portList (linkNodes label (root j) (stem j)),
      KeptZ M hostIn root stem d x := by
  intro j hj jz x hx
  have K₀ := keptZ_of_written T M m hostIn legs physical old root stem fringe W d dzB rr
  have := (linkNodes_portList label (root j) (stem j)).subset hx
  refine K₀.2.1 j hj jz x ?_
  rcases List.mem_append.mp this with h | h
  · exact List.mem_append_left _ (List.dropLast_subset _ h)
  · rcases List.mem_append.mp h with h | h
    · exact List.mem_append_left _ (List.mem_of_mem_tail h)
    · exact List.mem_append_right _ h

/-- **The material away from the move is not renamed by the contraction of `z`**: the fringe leaves of `dx'`, and the
corners, COPY nodes, stems and fringe leaves away from the three darts. -/
theorem tag0RestA_fix (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d) :
    let dz := M.degreeTwoBlack d
    let dx := M.pair (M.rot dz)
    let dx' := M.face dz
    let L := (fringe dx').flatMap (FringeLeaf.nodes T) ++
      ((M.blackDarts.filter fun i => decide (i ∉ [dz,dx,dx'])).map (M.cornerOf T.L hostIn) ++
        (M.vertexReps.filter fun v => decide (v ∉ [M.vertex dz,M.vertex dx,M.vertex dx'])).map
          (fun v => copyNode T.L (legs v)) ++
        (M.blackDarts.filter fun i => decide (i ∉ [dz,dx,dx'])).flatMap (fun i =>
          linkNodes (T.strip (M.shore i)) (root i) (stem i) ++ (fringe i).flatMap (FringeLeaf.nodes T)))
    L.map (renameNode (mergeRename (stemPairs (hostIn dz) (hostName (M.name dz)) (stem dz)))) = L := by
  intro dz dx dx' L
  have col := W.coloured
  have D := tagB_darts col z
  dsimp only at D
  obtain ⟨dzB,-,dx'B,-,vzx',-,-,-,-,rr,-,-⟩ := D
  have K₀ := keptZ_of_written T M m hostIn legs physical old root stem fringe W d dzB rr
  have dzx' : dz ≠ dx' := fun e => vzx' (congrArg M.vertex e)
  refine map_renameNode_eq_self _ _ fun x hx => ?_
  suffices KeptZ M hostIn root stem d x from this.rename
  simp only [L,portList_append,List.mem_append] at hx
  rcases hx with h | ((h | h) | h)
  · exact fringe_fixZ T M m hostIn legs physical old root stem fringe W d dzB rr dx' dx'B (Ne.symm dzx') x h
  · obtain ⟨v,hv,hx⟩ := List.mem_flatMap.mp h
    obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hv
    obtain ⟨oB,hon⟩ := List.mem_filter.mp ho
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or,decide_eq_true_eq] at hon
    simp only [LiveMap.cornerOf,cornerNode,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact (K₀.2.2 o oB hon.1).1
    · exact hostIn_keptZ T M m hostIn legs physical old root stem fringe W d dzB rr o oB hon.2.2
    · exact (K₀.2.2 o oB hon.1).2
  · obtain ⟨v,hv,hx⟩ := List.mem_flatMap.mp h
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hv
    obtain ⟨cR,hcn⟩ := List.mem_filter.mp hc
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or,decide_eq_true_eq] at hcn
    simp only [copyNode,List.map_map,List.mem_map,Function.comp_def] at hx
    obtain ⟨l,hl,rfl⟩ := hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ((W.copyLegs c cR).subset hl)
    obtain ⟨jB,jv⟩ := List.mem_filter.mp hj
    have jv' : M.vertex j = c := by simpa using jv
    have jz : j ≠ dz := fun e => hcn.1 (by rw [← jv',e])
    exact K₀.2.1 j jB jz _ (List.mem_append_left _ (head_mem_linkLegs _ _))
  · rw [portList_flatMap] at h
    obtain ⟨i,hi,hx⟩ := List.mem_flatMap.mp h
    obtain ⟨iB,hin⟩ := List.mem_filter.mp hi
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or,decide_eq_true_eq] at hin
    rw [portList_append] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact stem_fixZ T M m hostIn legs physical old root stem fringe W d dzB rr _ i iB hin.1 x hx
    · exact fringe_fixZ T M m hostIn legs physical old root stem fringe W d dzB rr i iB hin.1 x hx

/-- A flat map of a conditional is the flat map over the filtered list. -/
theorem flatMap_ite_eq_filter {α β : Type} (P : α → Prop) [DecidablePred P] (f : α → List β) : ∀ l : List α,
    l.flatMap (fun o => if P o then f o else []) = (l.filter fun o => decide (P o)).flatMap f
  | [] => rfl
  | a :: l => by
      by_cases h : P a
      · simp [h,flatMap_ite_eq_filter P f l]
      · simp [h,flatMap_ite_eq_filter P f l]

/-- The darts at a neighbour of `z` other than its own dart, read by their roots, are the other legs of the COPY node.
-/
theorem roots_at_vertex {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M : LiveMap) (m : Macro)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (j : ℕ) (hj : j ∈ M.blackDarts)
    (Bo : List ℕ) (hBo : ∀ o, o ∈ Bo ∧ M.vertex o = M.vertex j ↔ o ∈ M.blackDarts ∧ M.vertex o = M.vertex j ∧ o ≠ j)
    (ndBo : Bo.Nodup) :
    ((Bo.filter fun o => decide (M.vertex o = M.vertex j)).map root).Perm ((rotateAt (root j) (legs (M.vertex
        j))).tail) := by
  have p := W.copyLegs (M.vertex j) (W.coloured.vertex_mem_reps j ((M.mem_blackDarts j).mp hj).1)
  have hjF : j ∈ M.blackDarts.filter fun i => M.vertex i = M.vertex j := List.mem_filter.mpr ⟨hj,by simp⟩
  refine List.Perm.trans ?_ ((erase_roots _ _ root j hjF p).symm.trans
    (rotateAt_tail_perm (p.symm.subset (List.mem_map_of_mem hjF))).symm)
  refine List.Perm.map _ ((List.perm_ext_iff_of_nodup (ndBo.filter _)
    ((M.blackDarts_nodup.filter _).erase _)).mpr fun o => ?_)
  rw [List.Nodup.mem_erase_iff (M.blackDarts_nodup.filter _)]
  simp only [List.mem_filter,decide_eq_true_eq]
  constructor
  · intro h; obtain ⟨oB,ov,on⟩ := (hBo o).mp h; exact ⟨on,oB,ov⟩
  · rintro ⟨on,oB,ov⟩; exact (hBo o).mpr ⟨oB,ov,on⟩

/-- The strip moved onto a dart at `x` by the clearing of `x`. -/
def newStripXA (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d b o : ℕ) : List MacroVertex :=
  if M.vertex o = M.vertex (M.pair (M.rot (M.degreeTwoBlack d))) ∧ stemXA M hostIn stem fringe d b ≠ [] then
    linkNodes (T.strip (M.shore (M.pair (M.rot (M.degreeTwoBlack d))))) (clearLeg (revChain (chainXA M legs root d b))
        (root o))
      ((clearLinks (sweepName b 2 0) (revChain (chainXA M legs root d b))).lookup (root o)).toList
  else []

/-- The strip moved onto a dart at `x'` by the clearing of `x'`. -/
def newStripX'A (M : LiveMap) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (d b o : ℕ) :
    List MacroVertex :=
  if M.vertex o = M.vertex (M.face (M.degreeTwoBlack d)) ∧ stem (M.face (M.degreeTwoBlack d)) ≠ [] then
    linkNodes (T.strip (M.shore (M.pair (M.rot (M.degreeTwoBlack d))))) (clearLeg (revChain (chainX'A M legs root d
        b)) (root o))
      ((clearLinks (sweepName b 3 0) (revChain (chainX'A M legs root d b))).lookup (root o)).toList
  else []

/-- The shifted passed leaves at the dart before `dx`. -/
def shiftNodesA (M : LiveMap) (hostIn : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b o : ℕ) :
    List MacroVertex :=
  if M.face o = M.pair (M.rot (M.degreeTwoBlack d)) then (shiftedA M hostIn stem fringe d b).flatMap (FringeLeaf.nodes
      T)
  else []

/-- The physical material of a dart after the cut, read on its dart before the cut. -/
theorem physicalA_dart (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d) (b : ℕ)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    (k : ℕ) (hk : k ∈ M'.blackDarts) :
    linkNodes (T.strip (M'.shore k)) (rootA M hostIn legs root stem fringe d b k) (stemA M hostIn legs root stem
        fringe d b k) ++
        (fringeA M hostIn stem fringe d b k).flatMap (FringeLeaf.nodes T) =
      if srcA M d k = M.face (M.degreeTwoBlack d) then
        (fringe (srcA M d k)).flatMap (FringeLeaf.nodes T) ++ T.shiftNodesA M hostIn stem fringe d b (srcA M d k)
      else T.newStripXA M hostIn legs root stem fringe d b (srcA M d k) ++
          T.newStripX'A M legs root stem d b (srcA M d k) ++
        (linkNodes (T.strip (M.shore (srcA M d k))) (root (srcA M d k)) (stem (srcA M d k)) ++
          (fringe (srcA M d k)).flatMap (FringeLeaf.nodes T)) ++
        T.shiftNodesA M hostIn stem fringe d b (srcA M d k) := by
  have col := W.coloured
  obtain ⟨-,-,shAt⟩ := z.shores col W.shored
  have D := tagB_darts col z
  dsimp only at D
  obtain ⟨-,-,-,-,-,vxx',-⟩ := D
  obtain ⟨klt,oB,-,-⟩ := tagB_survivor col z step hk
  have fr : (fringeA M hostIn stem fringe d b k).flatMap (FringeLeaf.nodes T) =
      (fringe (srcA M d k)).flatMap (FringeLeaf.nodes T) ++ T.shiftNodesA M hostIn stem fringe d b (srcA M d k) := by
    unfold fringeA shiftNodesA
    rw [List.flatMap_append]
    split_ifs <;> simp
  have sh : M'.shore k = M.shore (srcA M d k) := step.shore k klt
  rw [fr,sh]
  by_cases h₀ : srcA M d k = M.face (M.degreeTwoBlack d)
  · rw [ite_eq_left_iff.mpr fun h => absurd h₀ h,rootA_dx' _ _ _ _ _ _ _ _ _ h₀,stemA_dx' _ _ _ _ _ _ _ _ _ h₀]
    simp [linkNodes]
  rw [ite_eq_right_iff.mpr fun h => absurd h h₀]
  by_cases cx : M.vertex (srcA M d k) = M.vertex (M.pair (M.rot (M.degreeTwoBlack d))) ∧ stemXA M hostIn stem fringe d
      b ≠ []
  · have sho : M.shore (srcA M d k) = M.shore (M.pair (M.rot (M.degreeTwoBlack d))) := shAt _ oB (Or.inl cx.1)
    have n' : ¬(M.vertex (srcA M d k) = M.vertex (M.face (M.degreeTwoBlack d)) ∧ stem (M.face (M.degreeTwoBlack d)) ≠
        []) :=
      fun h => vxx' (cx.1.symm.trans h.1)
    rw [rootA_x _ _ _ _ _ _ _ _ _ h₀ cx,stemA_x _ _ _ _ _ _ _ _ _ h₀ cx,linkNodes_clearPrefix]
    unfold newStripXA newStripX'A
    rw [ite_eq_left_iff.mpr fun h => absurd cx h,ite_eq_right_iff.mpr fun h => absurd h n',sho]
    simp only [List.append_assoc,List.nil_append]
  · by_cases cx' : M.vertex (srcA M d k) = M.vertex (M.face (M.degreeTwoBlack d)) ∧ stem (M.face (M.degreeTwoBlack d))
      ≠ []
    · have sho : M.shore (srcA M d k) = M.shore (M.pair (M.rot (M.degreeTwoBlack d))) := shAt _ oB (Or.inr cx'.1)
      rw [rootA_x' _ _ _ _ _ _ _ _ _ h₀ cx cx',stemA_x' _ _ _ _ _ _ _ _ _ h₀ cx cx',linkNodes_clearPrefix]
      unfold newStripXA newStripX'A
      rw [ite_eq_right_iff.mpr fun h => absurd h cx,ite_eq_left_iff.mpr fun h => absurd cx' h,sho]
      simp only [List.append_assoc,List.nil_append]
    · rw [rootA_else _ _ _ _ _ _ _ _ _ h₀ cx cx',stemA_else _ _ _ _ _ _ _ _ _ h₀ cx cx']
      unfold newStripXA newStripX'A
      rw [ite_eq_right_iff.mpr fun h => absurd h cx,ite_eq_right_iff.mpr fun h => absurd h cx']
      simp only [List.append_assoc,List.nil_append]

/-- The strips moved by a clearing, summed over the darts at the cleared vertex, form the moved chain. -/
theorem newStrips_sum (label yIn : ℕ) (ts : List (ℕ × ℕ × ℕ))
    (nd : (ts.map (·.1)).Nodup) (roots : List ℕ) (hp : roots.Perm (ts.map (·.1))) :
    (roots.flatMap fun r => linkNodes label (clearLeg ts r) ((clearLinks yIn ts).lookup r).toList).Perm
      (stripChain label yIn ts) := by
  rw [stripChain_clearLinks label yIn ts nd]
  exact hp.flatMap_right _

/-- **The physical material after the move of case A**: the fringe leaves of `dx'`, the shifted passed leaves, the
stems and fringe leaves away from the three darts, and the moved chains of the two clearings. -/
theorem physicalA_perm (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d) (b : ℕ)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    (T.physicalA M M' hostIn legs root stem fringe d b).Perm
      ((fringe (M.face (M.degreeTwoBlack d))).flatMap (FringeLeaf.nodes T) ++
        (shiftedA M hostIn stem fringe d b).flatMap (FringeLeaf.nodes T) ++
        (M.blackDarts.filter fun i => decide (i ∉ [M.degreeTwoBlack d,M.pair (M.rot (M.degreeTwoBlack d)),
          M.face (M.degreeTwoBlack d)])).flatMap (fun i =>
          linkNodes (T.strip (M.shore i)) (root i) (stem i) ++ (fringe i).flatMap (FringeLeaf.nodes T)) ++
        (if stemXA M hostIn stem fringe d b = [] then [] else
          stripChain (T.strip (M.shore (M.pair (M.rot (M.degreeTwoBlack d))))) (sweepName b 2 0) (revChain (chainXA M
              legs root d b))) ++
        (if stem (M.face (M.degreeTwoBlack d)) = [] then [] else
          stripChain (T.strip (M.shore (M.pair (M.rot (M.degreeTwoBlack d))))) (sweepName b 3 0) (revChain (chainX'A M
              legs root d b)))) := by
  have col := W.coloured
  obtain ⟨-,-,sX,sX',-,-,-,-,-,-,-⟩ := degreeTwo_separation T M m W.wf hostIn legs physical old
    root stem fringe W.coloured W.nodes W.phys W.ends W.copyLegs W.paths W.shored W.stemOld W.stemYs W.stemsApart
    W.leafOlds d z
  have D := tagB_darts col z
  dsimp only at D
  obtain ⟨dzB,dxB,dx'B,vzx,vzx',vxx',-⟩ := D
  obtain ⟨p,pB,pdz,pdx,hp,pUniq⟩ := tagB_before col z
  have hBmap := tagB_survivors col z step
  set dz := M.degreeTwoBlack d with hdz
  set dx := M.pair (M.rot dz) with hdx
  set dx' := M.face dz with hdx'
  have dzx : dz ≠ dx := fun e => vzx (congrArg M.vertex e)
  have dzx' : dz ≠ dx' := fun e => vzx' (congrArg M.vertex e)
  have dxx' : dx ≠ dx' := fun e => vxx' (congrArg M.vertex e)
  set Bk := M.blackDarts.filter fun i => decide (i ∉ [dz,dx]) with hBk
  set Bo := M.blackDarts.filter fun i => decide (i ∉ [dz,dx,dx']) with hBo
  have memBk : ∀ o, o ∈ Bk ↔ o ∈ M.blackDarts ∧ o ≠ dz ∧ o ≠ dx := by intro o; simp [hBk]
  have memBo : ∀ o, o ∈ Bo ↔ o ∈ M.blackDarts ∧ o ≠ dz ∧ o ≠ dx ∧ o ≠ dx' := by intro o; simp [hBo]
  set G : ℕ → List MacroVertex := fun o => if o = dx' then
      (fringe o).flatMap (FringeLeaf.nodes T) ++ T.shiftNodesA M hostIn stem fringe d b o
    else T.newStripXA M hostIn legs root stem fringe d b o ++ T.newStripX'A M legs root stem d b o ++
      (linkNodes (T.strip (M.shore o)) (root o) (stem o) ++ (fringe o).flatMap (FringeLeaf.nodes T)) ++
        T.shiftNodesA M hostIn stem fringe d b o with hG
  have e₁ : T.physicalA M M' hostIn legs root stem fringe d b = Bk.flatMap G := by
    unfold physicalA
    rw [List.flatMap_congr fun k hk => T.physicalA_dart M M' m hostIn legs physical old root stem fringe W d z b step
        k hk,
      ← hBmap,List.flatMap_map]
    rfl
  rw [e₁]
  have BkPerm : Bk.Perm (dx' :: Bo) := by
    have sp := perm_split Bk [dx'] (M.blackDarts_nodup.filter _) (List.nodup_singleton _) (by
      intro i hi; rw [List.mem_singleton.mp hi]; exact (memBk dx').mpr ⟨dx'B,Ne.symm dzx',Ne.symm dxx'⟩)
    have e : (Bk.filter fun x => decide (x ∉ [dx'])) = Bo := by
      rw [hBk,hBo,List.filter_filter]
      refine List.filter_congr fun i _ => ?_
      by_cases a : i = dz <;> by_cases c : i = dx <;> by_cases e : i = dx' <;> simp [a,c,e]
    rw [e] at sp
    exact sp
  have gDx : G dx' = (fringe dx').flatMap (FringeLeaf.nodes T) ++ T.shiftNodesA M hostIn stem fringe d b dx' := by
    simp only [hG,↓reduceIte]
  have gBo : ∀ o ∈ Bo, G o = T.newStripXA M hostIn legs root stem fringe d b o ++
      T.newStripX'A M legs root stem d b o ++
      (linkNodes (T.strip (M.shore o)) (root o) (stem o) ++ (fringe o).flatMap (FringeLeaf.nodes T)) ++
        T.shiftNodesA M hostIn stem fringe d b o := fun o ho => by
    have : o ≠ dx' := ((memBo o).mp ho).2.2.2
    simp only [hG,this,↓reduceIte]
  -- the shifted leaves appear once
  have sn : (Bk.flatMap fun o => T.shiftNodesA M hostIn stem fringe d b o) =
      (shiftedA M hostIn stem fringe d b).flatMap (FringeLeaf.nodes T) := by
    unfold shiftNodesA
    exact flatMap_ite_single _ _ p Bk ((memBk p).mpr ⟨pB,pdz,pdx⟩) (M.blackDarts_nodup.filter _)
      (fun o ho e => pUniq o ((memBk o).mp ho).1 e) hp
  -- the moved strips
  have ndOx : ((rotateAt (root dx) (legs (M.vertex dx))).tail).Nodup := ((List.nodup_append.mp sX).1)
  have ndOx' : ((rotateAt (root dx') (legs (M.vertex dx'))).tail).Nodup := ((List.nodup_append.mp sX').1)
  have nx : (Bo.flatMap fun o => T.newStripXA M hostIn legs root stem fringe d b o).Perm
      (if stemXA M hostIn stem fringe d b = [] then [] else
        stripChain (T.strip (M.shore dx)) (sweepName b 2 0) (revChain (chainXA M legs root d b))) := by
    unfold newStripXA
    by_cases hL : stemXA M hostIn stem fringe d b = []
    · rw [ite_eq_left_iff.mpr fun h => absurd hL h]
      simp [hL]
    rw [ite_eq_right_iff.mpr fun h => absurd h hL]
    have : (Bo.flatMap fun o => if M.vertex o = M.vertex dx ∧ stemXA M hostIn stem fringe d b ≠ [] then
        linkNodes (T.strip (M.shore dx)) (clearLeg (revChain (chainXA M legs root d b)) (root o))
          ((clearLinks (sweepName b 2 0) (revChain (chainXA M legs root d b))).lookup (root o)).toList else []) =
        Bo.flatMap fun o => if M.vertex o = M.vertex dx then
        linkNodes (T.strip (M.shore dx)) (clearLeg (revChain (chainXA M legs root d b)) (root o))
          ((clearLinks (sweepName b 2 0) (revChain (chainXA M legs root d b))).lookup (root o)).toList else [] :=
      List.flatMap_congr fun o _ => by simp [hL]
    rw [this,flatMap_ite_eq_filter,← List.flatMap_map root (fun r => linkNodes (T.strip (M.shore dx))
      (clearLeg (revChain (chainXA M legs root d b)) r) ((clearLinks (sweepName b 2 0) (revChain (chainXA M legs root
          d b))).lookup r).toList)]
    have fst : (revChain (chainXA M legs root d b)).map (·.1) = ((rotateAt (root dx) (legs (M.vertex
        dx))).tail).reverse := by
      rw [revChain_fst]; exact congrArg List.reverse (clearChain_fst _ _ _ _)
    refine newStrips_sum _ _ _ (by rw [fst]; exact List.nodup_reverse.mpr ndOx) _ ?_
    rw [fst]
    refine List.Perm.trans ?_ (List.reverse_perm _).symm
    refine T.roots_at_vertex M m hostIn legs physical old root stem fringe W dx dxB Bo (fun o => ⟨fun ⟨h,v⟩ => ?_,
      fun ⟨oB,v,on⟩ => ⟨(memBo o).mpr ⟨oB,fun e => vzx (by rw [← e,v]),on,fun e => vxx' (by rw [← e,v])⟩,v⟩⟩)
      (M.blackDarts_nodup.filter _)
    obtain ⟨oB,-,on,-⟩ := (memBo o).mp h
    exact ⟨oB,v,on⟩
  have nx' : (Bo.flatMap fun o => T.newStripX'A M legs root stem d b o).Perm
      (if stem dx' = [] then [] else stripChain (T.strip (M.shore dx)) (sweepName b 3 0) (revChain (chainX'A M legs
          root d b))) := by
    unfold newStripX'A
    by_cases hL : stem dx' = []
    · rw [ite_eq_left_iff.mpr fun h => absurd hL h]
      exact List.Perm.of_eq (List.flatMap_eq_nil_iff.mpr fun o _ => ite_eq_right_iff.mpr fun h => absurd hL h.2)
    rw [ite_eq_right_iff.mpr fun h => absurd h hL]
    have : (Bo.flatMap fun o => if M.vertex o = M.vertex dx' ∧ stem dx' ≠ [] then
        linkNodes (T.strip (M.shore dx)) (clearLeg (revChain (chainX'A M legs root d b)) (root o))
          ((clearLinks (sweepName b 3 0) (revChain (chainX'A M legs root d b))).lookup (root o)).toList else []) =
        Bo.flatMap fun o => if M.vertex o = M.vertex dx' then
        linkNodes (T.strip (M.shore dx)) (clearLeg (revChain (chainX'A M legs root d b)) (root o))
          ((clearLinks (sweepName b 3 0) (revChain (chainX'A M legs root d b))).lookup (root o)).toList else [] :=
      List.flatMap_congr fun o _ => by simp [hL]
    rw [this,flatMap_ite_eq_filter,← List.flatMap_map root (fun r => linkNodes (T.strip (M.shore dx))
      (clearLeg (revChain (chainX'A M legs root d b)) r) ((clearLinks (sweepName b 3 0) (revChain (chainX'A M legs
          root d b))).lookup r).toList)]
    have fst : (revChain (chainX'A M legs root d b)).map (·.1) = ((rotateAt (root dx') (legs (M.vertex
        dx'))).tail).reverse := by
      rw [revChain_fst]; exact congrArg List.reverse (clearChain_fst _ _ _ _)
    refine newStrips_sum _ _ _ (by rw [fst]; exact List.nodup_reverse.mpr ndOx') _ ?_
    rw [fst]
    refine List.Perm.trans ?_ (List.reverse_perm _).symm
    refine T.roots_at_vertex M m hostIn legs physical old root stem fringe W dx' dx'B Bo (fun o => ⟨fun ⟨h,v⟩ => ?_,
      fun ⟨oB,v,on⟩ => ⟨(memBo o).mpr ⟨oB,fun e => vzx' (by rw [← e,v]),fun e => vxx' (by rw [← e,v]),on⟩,v⟩⟩)
      (M.blackDarts_nodup.filter _)
    obtain ⟨oB,-,-,on⟩ := (memBo o).mp h
    exact ⟨oB,v,on⟩
  -- assembly
  have s₁ := BkPerm.flatMap_right G
  rw [List.flatMap_cons,gDx,List.flatMap_congr gBo] at s₁
  have s₂ := (BkPerm.flatMap_right fun o => T.shiftNodesA M hostIn stem fringe d b o)
  rw [sn,List.flatMap_cons] at s₂
  refine s₁.trans ?_
  have a₁ := List.flatMap_append_perm Bo (fun o => T.newStripXA M hostIn legs root stem fringe d b o ++
    T.newStripX'A M legs root stem d b o ++ (linkNodes (T.strip (M.shore o)) (root o) (stem o) ++
      (fringe o).flatMap (FringeLeaf.nodes T))) (fun o => T.shiftNodesA M hostIn stem fringe d b o)
  have a₂ := List.flatMap_append_perm Bo (fun o => T.newStripXA M hostIn legs root stem fringe d b o ++
    T.newStripX'A M legs root stem d b o) (fun o => linkNodes (T.strip (M.shore o)) (root o) (stem o) ++
      (fringe o).flatMap (FringeLeaf.nodes T))
  have a₃ := List.flatMap_append_perm Bo (fun o => T.newStripXA M hostIn legs root stem fringe d b o)
    (fun o => T.newStripX'A M legs root stem d b o)
  rw [List.perm_iff_count]; intro v
  have c₁ := a₁.count_eq v
  have c₂ := a₂.count_eq v
  have c₃ := a₃.count_eq v
  have c₄ := s₂.count_eq v
  have c₅ := nx.count_eq v
  have c₆ := nx'.count_eq v
  simp only [List.count_append] at c₁ c₂ c₃ c₄ c₅ c₆ ⊢
  omega

/-- The exchange of names of the fusion fixes the host ribbons of the fused corner and the other legs of the fused COPY
node. -/
theorem swapA_fixes (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d) (b : ℕ)
    (hb : ∀ e ∈ m.2.1.map Prod.fst, e < b) :
    ∀ e ∈ hostIn (M.pair (M.rot (M.degreeTwoBlack d))) :: hostName (M.name (M.pair (M.rot (M.degreeTwoBlack d)))) ::
        hostName (M.name (M.face (M.degreeTwoBlack d))) ::
        (clearOthers (stemXA M hostIn stem fringe d b) ((rotateAt (root (M.pair (M.rot (M.degreeTwoBlack d)))) (legs
            (M.vertex (M.pair (M.rot (M.degreeTwoBlack d)))))).tail) (chainXA M legs root d b) ++
        clearOthers (stem (M.face (M.degreeTwoBlack d))) ((rotateAt (root (M.face (M.degreeTwoBlack d))) (legs
            (M.vertex (M.face (M.degreeTwoBlack d))))).tail) (chainX'A M legs root d b)),
      Equiv.swap (tag0LegA M hostIn root stem fringe d b)
        (linkEnd (root (M.face (M.degreeTwoBlack d))) (stem (M.face (M.degreeTwoBlack d)))) e = e := by
  obtain ⟨-,-,-,-,sPhys,-,-,-,-,-,-⟩ := degreeTwo_separation T M m W.wf hostIn legs physical old
    root stem fringe W.coloured W.nodes W.phys W.ends W.copyLegs W.paths W.shored W.stemOld W.stemYs W.stemsApart
    W.leafOlds d z
  have D := tagB_darts W.coloured z
  dsimp only at D
  obtain ⟨-,dxB,dx'B,-⟩ := D
  obtain ⟨stX,-⟩ := W.stem_in dxB
  obtain ⟨stX',-⟩ := W.stem_in dx'B
  set dz := M.degreeTwoBlack d with hdz
  set dx := M.pair (M.rot dz) with hdx
  set dx' := M.face dz with hdx'
  set Ox := (rotateAt (root dx) (legs (M.vertex dx))).tail with hOx
  set Ox' := (rotateAt (root dx') (legs (M.vertex dx'))).tail with hOx'
  have phys := List.nodup_append.mp sPhys
  have physL := List.nodup_append.mp phys.1
  have physL₁ := List.nodup_append.mp physL.1
  have physL₂ := List.nodup_append.mp physL.2.1
  have low : ∀ e, e ∈ m.2.1.map Prod.fst → ∀ k j, sweepName b k j ≠ e := fun e he k j h => by
    have := hb e he; have := sweepName_ge b k j; omega
  have endX' : linkEnd (root dx') (stem dx') ∈ linkLegs (root dx') (stem dx') := linkEnd_mem _ _
  -- the leg of the fused corner before the exchange
  have ℓAin : tag0LegA M hostIn root stem fringe d b ∈ linkLegs (root dx) (stem dx) ∨
      tag0LegA M hostIn root stem fringe d b = sweepName b 0 0 := by
    unfold tag0LegA; rw [linkEnd_passLinks]
    split_ifs
    · exact Or.inl (linkEnd_mem _ _)
    · exact Or.inr rfl
  -- a ribbon of the state apart from the legs of `dx` and `dx'`
  have fixLow : ∀ e, e ∈ m.2.1.map Prod.fst → e ∉ linkLegs (root dx) (stem dx) → e ∉ linkLegs (root dx') (stem dx') →
      Equiv.swap (tag0LegA M hostIn root stem fringe d b) (linkEnd (root dx') (stem dx')) e = e := by
    intro e hm h₁ h₂
    refine Equiv.swap_apply_of_ne_of_ne (fun h => ?_) (fun h => h₂ (h ▸ endX'))
    rcases ℓAin with h' | h'
    · exact h₁ (h ▸ h')
    · exact low e hm 0 0 (h'.symm.trans h.symm)
  have fixHigh : ∀ k j, k ≠ 0 → Equiv.swap (tag0LegA M hostIn root stem fringe d b) (linkEnd (root dx') (stem dx'))
      (sweepName b k j) = sweepName b k j := by
    intro k j hk
    refine Equiv.swap_apply_of_ne_of_ne (fun h => ?_) (fun h => low _ (stX' _ (List.mem_append_left _ endX')) _ _ h)
    rcases ℓAin with h' | h'
    · exact low _ (stX _ (List.mem_append_left _ h')) _ _ (h.trans rfl)
    · exact hk (sweepName_injective b (h.trans h')).1
  have hostGroup : ∀ e ∈ hostIn dx :: hostName (M.name dx) :: (fringe dx ++ fringe dz).flatMap leafRibbons ++
      [hostName (M.name dx')], e ∉ linkLegs (root dx) (stem dx) ∧ e ∉ linkLegs (root dx') (stem dx') := by
    intro e he
    exact ⟨fun h => phys.2.2 e (List.mem_append_left _ (List.mem_append_right _ h)) e he rfl,
      fun h => phys.2.2 e (List.mem_append_right _ (List.mem_append_right _ h)) e he rfl⟩
  have hostIn_m : hostIn dx ∈ m.2.1.map Prod.fst := by
    have := W.wf.ports _ (W.nodes.symm.subset (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_map_of_mem dxB)))))) (hostIn dx,false) (by simp [LiveMap.cornerOf,cornerNode])
    simpa [Macro.ribbonNames] using this
  have copyIn : ∀ j ∈ M.blackDarts, ∀ e ∈ legs (M.vertex j), e ∈ m.2.1.map Prod.fst := by
    intro j hj e he
    have hv := W.coloured.vertex_mem_reps j ((M.mem_blackDarts j).mp hj).1
    have := W.wf.ports _ (W.nodes.symm.subset (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map_of_mem hv)))))) (e,false) (by simp [copyNode,he])
    simpa [Macro.ribbonNames] using this
  intro e he
  simp only [List.mem_cons,List.mem_append] at he
  rcases he with h | h | h | h | h
  · rw [h]; exact fixLow _ hostIn_m (hostGroup _ List.mem_cons_self).1 (hostGroup _ List.mem_cons_self).2
  · rw [h]
    have g := hostGroup _ (List.mem_cons_of_mem _ List.mem_cons_self)
    exact fixLow _ (W.names_of_black T dxB).2 g.1 g.2
  · rw [h]
    have g := hostGroup (hostName (M.name dx')) (by simp)
    exact fixLow _ (W.names_of_black T dx'B).2 g.1 g.2
  · unfold clearOthers at h
    split_ifs at h
    · exact fixLow _ (copyIn dx dxB e (mem_of_mem_rotateAt_tail h))
        (fun h' => physL₁.2.2 e h e h' rfl) (fun h' => physL.2.2 e (List.mem_append_left _ h) e
          (List.mem_append_right _ h') rfl)
    · obtain ⟨j,-,hj⟩ := (clearChain_fresh b 2 Ox 0).2 e (List.mem_append_left _ h)
      rw [hj]; exact fixHigh 2 j (by omega)
  · unfold clearOthers at h
    split_ifs at h
    · exact fixLow _ (copyIn dx' dx'B e (mem_of_mem_rotateAt_tail h))
        (fun h' => physL.2.2 e (List.mem_append_right _ h') e (List.mem_append_left _ h) rfl)
        (fun h' => physL₂.2.2 e h e h' rfl)
    · obtain ⟨j,-,hj⟩ := (clearChain_fresh b 3 Ox' 0).2 e (List.mem_append_left _ h)
      rw [hj]; exact fixHigh 3 j (by omega)

/-- **The corners after the move of case A**: the fused corner at `dx'` (renamed by the exchange) and the corners of the
other survivors. -/
theorem cornersA_perm (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d) (b : ℕ)
    (hb : ∀ e ∈ m.2.1.map Prod.fst, e < b)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    (M'.corners T.L (hostInA M hostIn stem fringe d)).Perm
      (renameNode (Equiv.swap (tag0LegA M hostIn root stem fringe d b)
          (linkEnd (root (M.face (M.degreeTwoBlack d))) (stem (M.face (M.degreeTwoBlack d)))))
        (cornerNode (T.L.corner (M.shore (M.pair (M.rot (M.degreeTwoBlack d))))) (tag0LegA M hostIn root stem fringe d
            b)
          (passIn (tag0PathA M hostIn stem fringe d) (hostIn (M.pair (M.rot (M.degreeTwoBlack d))))
            (hostName (M.name (M.pair (M.rot (M.degreeTwoBlack d)))))) (hostName (M.name (M.face (M.degreeTwoBlack
                d))))) ::
        (M.blackDarts.filter fun i => decide (i ∉ [M.degreeTwoBlack d,M.pair (M.rot (M.degreeTwoBlack d)),
          M.face (M.degreeTwoBlack d)])).map (M.cornerOf T.L hostIn)) := by
  have col := W.coloured
  obtain ⟨-,shX',-⟩ := z.shores col W.shored
  have D := tagB_darts col z
  dsimp only at D
  obtain ⟨dzB,dxB,dx'B,vzx,vzx',vxx',-⟩ := D
  have hBmap := tagB_survivors col z step
  have fixes := T.swapA_fixes M m hostIn legs physical old root stem fringe W d z b hb
  set dz := M.degreeTwoBlack d with hdz
  set dx := M.pair (M.rot dz) with hdx
  set dx' := M.face dz with hdx'
  have dzx' : dz ≠ dx' := fun e => vzx' (congrArg M.vertex e)
  have dxx' : dx ≠ dx' := fun e => vxx' (congrArg M.vertex e)
  set Bk := M.blackDarts.filter fun i => decide (i ∉ [dz,dx]) with hBk
  set Bo := M.blackDarts.filter fun i => decide (i ∉ [dz,dx,dx']) with hBo
  have memBk : ∀ o, o ∈ Bk ↔ o ∈ M.blackDarts ∧ o ≠ dz ∧ o ≠ dx := by intro o; simp [hBk]
  set C : ℕ → MacroVertex := fun o => if o = dx' then
      cornerNode (T.L.corner (M.shore dx)) (legName (M.name dx'))
        (passIn (tag0PathA M hostIn stem fringe d) (hostIn dx) (hostName (M.name dx))) (hostName (M.name dx'))
    else M.cornerOf T.L hostIn o with hC
  have e₁ : M'.corners T.L (hostInA M hostIn stem fringe d) = Bk.map C := by
    unfold LiveMap.corners
    rw [← hBmap,List.map_map]
    refine List.map_congr_left fun k hk => ?_
    obtain ⟨klt,-⟩ := tagB_survivor col z step hk
    have hl : M'.cornerLabel T.L k = T.L.corner (M.shore (srcA M d k)) := by
      rw [LiveMap.cornerLabel_eq,step.shore k klt]; rfl
    have hn : M'.name k = M.name (srcA M d k) := step.name k klt
    show cornerNode (M'.cornerLabel T.L k) (legName (M'.name k)) (hostInA M hostIn stem fringe d k)
      (hostName (M'.name k)) = C (srcA M d k)
    rw [hl,hn,hC]
    by_cases h₁ : srcA M d k = dx'
    · have hi : hostInA M hostIn stem fringe d k =
          passIn (tag0PathA M hostIn stem fringe d) (hostIn dx) (hostName (M.name dx)) := by
        unfold hostInA; exact ite_eq_left_iff.mpr fun h => absurd h₁ h
      show _ = if srcA M d k = dx' then _ else _
      rw [hi,ite_eq_left_iff.mpr fun h => absurd h₁ h,h₁,shX']
    · have hi : hostInA M hostIn stem fringe d k = hostIn (srcA M d k) := by
        unfold hostInA; exact ite_eq_right_iff.mpr fun h => absurd h h₁
      show _ = if srcA M d k = dx' then _ else _
      rw [hi,ite_eq_right_iff.mpr fun h => absurd h h₁,LiveMap.cornerOf,LiveMap.cornerLabel_eq]
  rw [e₁]
  have BkPerm : Bk.Perm (dx' :: Bo) := by
    have sp := perm_split Bk [dx'] (M.blackDarts_nodup.filter _) (List.nodup_singleton _) (by
      intro i hi; rw [List.mem_singleton.mp hi]; exact (memBk dx').mpr ⟨dx'B,Ne.symm dzx',Ne.symm dxx'⟩)
    have e : (Bk.filter fun x => decide (x ∉ [dx'])) = Bo := by
      rw [hBk,hBo,List.filter_filter]
      refine List.filter_congr fun i _ => ?_
      by_cases a : i = dz <;> by_cases c : i = dx <;> by_cases e : i = dx' <;> simp [a,c,e]
    rw [e] at sp
    exact sp
  refine (BkPerm.map C).trans (List.Perm.of_eq ?_)
  rw [List.map_cons]
  congr 1
  · simp only [hC,↓reduceIte,renameNode_cornerNode,Equiv.swap_apply_left]
    have pIn : passIn (tag0PathA M hostIn stem fringe d) (hostIn dx) (hostName (M.name dx)) = hostIn dx ∨
        passIn (tag0PathA M hostIn stem fringe d) (hostIn dx) (hostName (M.name dx)) = hostName (M.name dx) := by
      unfold passIn; split_ifs <;> simp
    rw [fixes (hostName (M.name dx')) (by simp)]
    rcases pIn with h | h <;> rw [h]
    · rw [fixes (hostIn dx) (by simp),W.ends dx' dx'B]
    · rw [fixes (hostName (M.name dx)) (by simp),W.ends dx' dx'B]
  · refine List.map_congr_left fun o ho => ?_
    have : o ≠ dx' := by simp [hBo] at ho; exact ho.2.2.2
    simp only [hC,this,↓reduceIte]

/-- **The COPY nodes after the move of case A**: the fused COPY node (renamed by the exchange) at the merged vertex and
the COPY nodes of the vertices away from the cut. -/
theorem copiesA_perm (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d) (b : ℕ)
    (hb : ∀ e ∈ m.2.1.map Prod.fst, e < b) (col' : M'.Coloured)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    (M'.copies T.L (legsA M hostIn legs root stem fringe d b)).Perm
      (renameNode (Equiv.swap (tag0LegA M hostIn root stem fringe d b)
          (linkEnd (root (M.face (M.degreeTwoBlack d))) (stem (M.face (M.degreeTwoBlack d)))))
        (copyNode T.L (tag0LegA M hostIn root stem fringe d b ::
          (clearOthers (stem (M.face (M.degreeTwoBlack d))) ((rotateAt (root (M.face (M.degreeTwoBlack d))) (legs
              (M.vertex (M.face (M.degreeTwoBlack d))))).tail) (chainX'A M legs root d b) ++
          clearOthers (stemXA M hostIn stem fringe d b) ((rotateAt (root (M.pair (M.rot (M.degreeTwoBlack d)))) (legs
              (M.vertex (M.pair (M.rot (M.degreeTwoBlack d)))))).tail) (chainXA M legs root d b)))) ::
        (M.vertexReps.filter fun v => decide (v ∉ [M.vertex (M.degreeTwoBlack d),
          M.vertex (M.pair (M.rot (M.degreeTwoBlack d))),M.vertex (M.face (M.degreeTwoBlack d))])).map
          fun v => copyNode T.L (legs v)) := by
  have col := W.coloured
  have D := tagB_darts col z
  dsimp only at D
  obtain ⟨-,dxB,dx'B,vzx,vzx',vxx',-,vface,vdz,-,-,mates⟩ := D
  have fixes := T.swapA_fixes M m hostIn legs physical old root stem fringe W d z b hb
  set dz := M.degreeTwoBlack d with hdz
  set dx := M.pair (M.rot dz) with hdx
  set dx' := M.face dz with hdx'
  set rest := clearOthers (stem dx') ((rotateAt (root dx') (legs (M.vertex dx'))).tail) (chainX'A M legs root d b) ++
    clearOthers (stemXA M hostIn stem fringe d b) ((rotateAt (root dx) (legs (M.vertex dx))).tail) (chainXA M legs
        root d b) with hrest
  have vertexD : ∀ v, v ∈ [M.vertex d,M.vertex (M.pair d),M.vertex (M.pair (M.rot d))] ↔
      v ∈ [M.vertex dz,M.vertex dx,M.vertex dx'] := by
    intro v
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rw [vdz,vface]
    rcases mates with ⟨e₁,e₂⟩ | ⟨e₁,e₂⟩
    · rw [e₁,e₂]; tauto
    · rw [e₁,e₂]
  have VoEq : (M.vertexReps.filter fun v => decide (v ∉ [M.vertex d,M.vertex (M.pair d),M.vertex (M.pair (M.rot d))])) =
      M.vertexReps.filter fun v => decide (v ∉ [M.vertex dz,M.vertex dx,M.vertex dx']) :=
    List.filter_congr fun v _ => by simp only [vertexD v]
  have mergedIff : ∀ t, (M.vertex t = M.vertex (M.pair d) ∨ M.vertex t = M.vertex (M.pair (M.rot d))) ↔
      (M.vertex t = M.vertex dx ∨ M.vertex t = M.vertex dx') := by
    intro t
    rcases mates with ⟨e₁,e₂⟩ | ⟨e₁,e₂⟩
    · rw [vface,e₁,e₂]; tauto
    · rw [vface,e₁,e₂]
  have reps := (cut_reps col col' z step).map (fun c => copyNode T.L
    (if c = M.vertex (M.pair d) then legName (M.name dx') :: rest else legs c))
  rw [List.map_map] at reps
  have mergedNode : renameNode (Equiv.swap (tag0LegA M hostIn root stem fringe d b) (linkEnd (root dx') (stem dx')))
      (copyNode T.L (tag0LegA M hostIn root stem fringe d b :: rest)) =
        copyNode T.L (legName (M.name dx') :: rest) := by
    have rf : rest.map (Equiv.swap (tag0LegA M hostIn root stem fringe d b) (linkEnd (root dx') (stem dx'))) =
        rest := by
      conv_rhs => rw [← List.map_id rest]
      exact List.map_congr_left fun e he => fixes e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.perm_append_comm.mem_iff.mp he))))
    rw [renameNode_copyNode,List.map_cons,Equiv.swap_apply_left,rf,W.ends dx' dx'B]
  rw [mergedNode]
  refine (List.Perm.of_eq ?_).trans (reps.trans (List.Perm.of_eq ?_))
  · unfold LiveMap.copies legsA srcA
    refine List.map_congr_left fun v _ => ?_
    simp only [Function.comp_def]
    split_ifs <;> rfl
  · rw [VoEq,List.map_cons,ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    congr 1
    refine List.map_congr_left fun v hv => ?_
    obtain ⟨-,hvn⟩ := List.mem_filter.mp hv
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or,decide_eq_true_eq] at hvn
    have na : v ≠ M.vertex (M.pair d) := fun e => by
      rcases (mergedIff (M.pair d)).mp (Or.inl rfl) with h | h
      · exact hvn.2.1 (by rw [e,h])
      · exact hvn.2.2 (by rw [e,h])
    simp only [na,↓reduceIte]

section Pieces

variable (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
  (fringe : ℕ → List FringeLeaf) (old : List MacroVertex) (d b : ℕ) (m : Macro)

/-- The exchange of names of the fusion of case A. -/
def swapA : Equiv.Perm ℕ :=
  Equiv.swap (tag0LegA M hostIn root stem fringe d b) (linkEnd (root (M.face (M.degreeTwoBlack d)))
    (stem (M.face (M.degreeTwoBlack d))))

/-- The legs of the fused COPY node besides the fused leg. -/
def restA : List ℕ :=
  clearOthers (stem (M.face (M.degreeTwoBlack d))) ((rotateAt (root (M.face (M.degreeTwoBlack d))) (legs (M.vertex
      (M.face (M.degreeTwoBlack d))))).tail) (chainX'A M legs root d b) ++
    clearOthers (stemXA M hostIn stem fringe d b) ((rotateAt (root (M.pair (M.rot (M.degreeTwoBlack d)))) (legs
        (M.vertex (M.pair (M.rot (M.degreeTwoBlack d)))))).tail) (chainXA M legs root d b)

/-- The fused COPY node of case A before the exchange of names. -/
def copyFA : MacroVertex := copyNode T.L (tag0LegA M hostIn root stem fringe d b :: restA M hostIn legs root stem
    fringe d b)

/-- The fused corner of case A before the exchange of names. -/
def cornerFA : MacroVertex :=
  cornerNode (T.L.corner (M.shore (M.pair (M.rot (M.degreeTwoBlack d))))) (tag0LegA M hostIn root stem fringe d b)
    (passIn (tag0PathA M hostIn stem fringe d) (hostIn (M.pair (M.rot (M.degreeTwoBlack d))))
      (hostName (M.name (M.pair (M.rot (M.degreeTwoBlack d)))))) (hostName (M.name (M.face (M.degreeTwoBlack d))))

/-- The junctions of the pass of case A. -/
def junPA : List MacroVertex :=
  if tag0PathA M hostIn stem fringe d = [] then [] else
    [bundleNode m.1.length ((T.tag0ZA M hostIn legs root stem d m).crossAt (pathCrossings (tag0PathA M hostIn stem
        fringe d)))
        (sweepName b 0 2) (pathCrossings (tag0PathA M hostIn stem fringe d)),
      unbundleNode m.1.length ((T.tag0ZA M hostIn legs root stem d m).crossAt
        (pathCrossings (tag0PathA M hostIn stem fringe d))) (sweepName b 0 1) (tag0Rename M hostIn stem fringe d b)
        (pathCrossings (tag0PathA M hostIn stem fringe d))]

/-- The junctions of the clearing of `x`. -/
def junXA : List MacroVertex :=
  if stemXA M hostIn stem fringe d b = [] then [] else
    [bundleNode m.1.length ((T.tag0PassA M hostIn legs root stem fringe d b m).crossAt
        (chainCross (stemXA M hostIn stem fringe d b))) (chainOut (sweepName b 2 0) (chainXA M legs root d b))
        (chainCross (stemXA M hostIn stem fringe d b)),
      unbundleNode m.1.length ((T.tag0PassA M hostIn legs root stem fringe d b m).crossAt
        (chainCross (stemXA M hostIn stem fringe d b))) (sweepName b 2 0)
        (chainPartner (stemXA M hostIn stem fringe d b)) (chainCross (stemXA M hostIn stem fringe d b))]

/-- The junctions of the clearing of `x'`. -/
def junX'A : List MacroVertex :=
  if stem (M.face (M.degreeTwoBlack d)) = [] then [] else
    [bundleNode m.1.length ((T.tag0ClearXA M hostIn legs root stem fringe d b m).crossAt
        (chainCross (stem (M.face (M.degreeTwoBlack d))))) (chainOut (sweepName b 3 0) (chainX'A M legs root d b))
        (chainCross (stem (M.face (M.degreeTwoBlack d)))),
      unbundleNode m.1.length ((T.tag0ClearXA M hostIn legs root stem fringe d b m).crossAt
        (chainCross (stem (M.face (M.degreeTwoBlack d))))) (sweepName b 3 0)
        (chainPartner (stem (M.face (M.degreeTwoBlack d)))) (chainCross (stem (M.face (M.degreeTwoBlack d))))]

/-- The moved chain of the clearing of `x`. -/
def chainNodesXA : List MacroVertex :=
  if stemXA M hostIn stem fringe d b = [] then [] else
    stripChain (T.strip (M.shore (M.pair (M.rot (M.degreeTwoBlack d))))) (sweepName b 2 0) (revChain (chainXA M legs
        root d b))

/-- The moved chain of the clearing of `x'`. -/
def chainNodesX'A : List MacroVertex :=
  if stem (M.face (M.degreeTwoBlack d)) = [] then [] else
    stripChain (T.strip (M.shore (M.pair (M.rot (M.degreeTwoBlack d))))) (sweepName b 3 0) (revChain (chainX'A M legs
        root d b))

/-- The nodes of a written state away from the move of case A, old nodes excluded. -/
def restLA : List MacroVertex :=
  (fringe (M.face (M.degreeTwoBlack d))).flatMap (FringeLeaf.nodes T) ++
    ((M.blackDarts.filter fun i => decide (i ∉ [M.degreeTwoBlack d,M.pair (M.rot (M.degreeTwoBlack d)),
        M.face (M.degreeTwoBlack d)])).map (M.cornerOf T.L hostIn) ++
      (M.vertexReps.filter fun v => decide (v ∉ [M.vertex (M.degreeTwoBlack d),M.vertex (M.pair (M.rot
          (M.degreeTwoBlack d))),
        M.vertex (M.face (M.degreeTwoBlack d))])).map (fun v => copyNode T.L (legs v)) ++
      (M.blackDarts.filter fun i => decide (i ∉ [M.degreeTwoBlack d,M.pair (M.rot (M.degreeTwoBlack d)),
        M.face (M.degreeTwoBlack d)])).flatMap (fun i =>
        linkNodes (T.strip (M.shore i)) (root i) (stem i) ++ (fringe i).flatMap (FringeLeaf.nodes T)))

/-- The nodes of the drawing after the move of case A away from the fusion, before the exchange of names: the nodes
outside the region renamed by the contraction of `z`, and the nodes written by the pass and by the two clearings. -/
def awayA : List MacroVertex :=
  (T.tag0RestA M hostIn legs root stem fringe old d).map
      (renameNode (mergeRename (stemPairs (hostIn (M.degreeTwoBlack d)) (hostName (M.name (M.degreeTwoBlack d)))
        (stem (M.degreeTwoBlack d))))) ++
    T.passExtra (T.tag0ZA M hostIn legs root stem d m) (tag0Rename M hostIn stem fringe d b)
      (tag0PathA M hostIn stem fringe d) (hostIn (M.pair (M.rot (M.degreeTwoBlack d))))
      (hostName (M.name (M.pair (M.rot (M.degreeTwoBlack d))))) (sweepName b 0 1) (sweepName b 0 2) m.1.length ++
    T.clearExtra (T.tag0PassA M hostIn legs root stem fringe d b m) (M.shore (M.pair (M.rot (M.degreeTwoBlack d))))
      (stemXA M hostIn stem fringe d b) (chainXA M legs root d b) (sweepName b 2 0)
      (chainOut (sweepName b 2 0) (chainXA M legs root d b)) m.1.length ++
    T.clearExtra (T.tag0ClearXA M hostIn legs root stem fringe d b m) (M.shore (M.pair (M.rot (M.degreeTwoBlack d))))
      (stem (M.face (M.degreeTwoBlack d))) (chainX'A M legs root d b) (sweepName b 3 0)
      (chainOut (sweepName b 3 0) (chainX'A M legs root d b)) m.1.length

/-- The nodes after the move of case A: the nodes away from the fusion, the fused COPY node and the fused corner, all
renamed by the exchange of names of the fusion. -/
theorem tag0NodesA_eq : T.tag0NodesA M hostIn legs root stem fringe old d b m =
    (T.awayA M hostIn legs root stem fringe old d b m).map (renameNode (swapA M hostIn root stem fringe d b)) ++
      [renameNode (swapA M hostIn root stem fringe d b) (T.copyFA M hostIn legs root stem fringe d b),
        renameNode (swapA M hostIn root stem fringe d b) (T.cornerFA M hostIn root stem fringe d b)] := by
  simp only [tag0NodesA,awayA,List.map_append,List.map_cons,List.map_nil]; rfl

/-- The nodes written by the pass of case A: its junctions and the shifted leaves. -/
theorem passExtraA_eq : T.passExtra (T.tag0ZA M hostIn legs root stem d m) (tag0Rename M hostIn stem fringe d b)
    (tag0PathA M hostIn stem fringe d) (hostIn (M.pair (M.rot (M.degreeTwoBlack d))))
    (hostName (M.name (M.pair (M.rot (M.degreeTwoBlack d))))) (sweepName b 0 1) (sweepName b 0 2) m.1.length =
    T.junPA M hostIn legs root stem fringe d b m ++ (shiftedA M hostIn stem fringe d b).flatMap (FringeLeaf.nodes
        T) := by
  unfold passExtra junPA shiftedA
  by_cases h : tag0PathA M hostIn stem fringe d = []
  · simp [h]
  · simp [h]

/-- The nodes written by the clearing of `x`: its junctions and the moved chain. -/
theorem clearExtraXA_eq : T.clearExtra (T.tag0PassA M hostIn legs root stem fringe d b m)
    (M.shore (M.pair (M.rot (M.degreeTwoBlack d)))) (stemXA M hostIn stem fringe d b) (chainXA M legs root d b)
    (sweepName b 2 0) (chainOut (sweepName b 2 0) (chainXA M legs root d b)) m.1.length =
    T.junXA M hostIn legs root stem fringe d b m ++ T.chainNodesXA M hostIn legs root stem fringe d b := by
  unfold clearExtra junXA chainNodesXA
  by_cases h : stemXA M hostIn stem fringe d b = []
  · simp [h]
  · simp [h]

/-- The nodes written by the clearing of `x'`: its junctions and the moved chain. -/
theorem clearExtraX'A_eq : T.clearExtra (T.tag0ClearXA M hostIn legs root stem fringe d b m)
    (M.shore (M.pair (M.rot (M.degreeTwoBlack d)))) (stem (M.face (M.degreeTwoBlack d))) (chainX'A M legs root d b)
    (sweepName b 3 0) (chainOut (sweepName b 3 0) (chainX'A M legs root d b)) m.1.length =
    T.junX'A M hostIn legs root stem fringe d b m ++ T.chainNodesX'A M legs root stem d b := by
  unfold clearExtra junX'A chainNodesX'A
  by_cases h : stem (M.face (M.degreeTwoBlack d)) = []
  · simp [h]
  · simp [h]

end Pieces

/-- **The exchange of names of the fusion of case A fixes every node away from the fusion** (Section 14): the leg of
`x'` is read by the fused COPY node and by the fused corner, and the leg of the fused corner before the exchange names
no ribbon of the new drawing. -/
theorem awayA_fix (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (h₁ : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length ≠ 1)
    (h₂ : (legs (M.vertex (M.face (M.degreeTwoBlack d)))).length ≠ 1)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (b : ℕ) (hb : ∀ e ∈ m.2.1.map Prod.fst, e < b) :
    ∀ x ∈ T.awayA M hostIn legs root stem fringe old d b m, renameNode (swapA M hostIn root stem fringe d b) x = x := by
  have wf' := (T.tag0WriteASwept_value M m hostIn legs physical old root stem fringe W d z h₁ h₂ mates b hb).2
  have nodes := T.tag0WriteASwept_nodes M m hostIn legs physical old root stem fringe W d z b
  obtain ⟨-,ℓAout⟩ := T.tag0WriteASwept_legA M m hostIn legs physical old root stem fringe W d z b hb
  rw [T.tag0NodesA_eq] at nodes
  have hu : linkEnd (root (M.face (M.degreeTwoBlack d))) (stem (M.face (M.degreeTwoBlack d))) ∈
      (renameNode (swapA M hostIn root stem fringe d b) (T.copyFA M hostIn legs root stem fringe d b)).2.map
          Prod.fst := by
    simp [copyFA,swapA,renameNode,copyNode]
  have hv : linkEnd (root (M.face (M.degreeTwoBlack d))) (stem (M.face (M.degreeTwoBlack d))) ∈
      (renameNode (swapA M hostIn root stem fringe d b) (T.cornerFA M hostIn root stem fringe d b)).2.map Prod.fst := by
    simp [cornerFA,swapA,renameNode,cornerNode]
  have hc : linkEnd (root (M.face (M.degreeTwoBlack d))) (stem (M.face (M.degreeTwoBlack d))) ∈
      (T.tag0WriteASwept M hostIn legs root stem fringe d b m).2.1.map Prod.fst := by
    obtain ⟨p,hp,hpe⟩ := List.mem_map.mp hv
    have := wf'.ports _ (nodes.symm.subset (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr
        rfl))))
      p hp
    rw [hpe] at this
    simpa [Macro.ribbonNames] using this
  exact swap_fixes_of_twice _ wf' _ _ _ _ _ nodes hc hu hv ℓAout

/-- **The old nodes after the move of case A** are the old nodes renamed by the contraction of `z` and the junctions
of the pass and of the two clearings: the exchange of names of the fusion fixes them. -/
theorem oldA_eq (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (h₁ : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length ≠ 1)
    (h₂ : (legs (M.vertex (M.face (M.degreeTwoBlack d)))).length ≠ 1)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (b : ℕ) (hb : ∀ e ∈ m.2.1.map Prod.fst, e < b) :
    T.oldA M hostIn legs root stem fringe old d b m =
      old.map (renameNode (mergeRename (stemPairs (hostIn (M.degreeTwoBlack d)) (hostName (M.name (M.degreeTwoBlack d)))
        (stem (M.degreeTwoBlack d))))) ++ (T.junPA M hostIn legs root stem fringe d b m ++
          T.junXA M hostIn legs root stem fringe d b m ++ T.junX'A M hostIn legs root stem fringe d b m) := by
  have fixX := T.awayA_fix M m hostIn legs physical old root stem fringe W d z h₁ h₂ mates b hb
  have junEq : T.junctionsA M hostIn legs root stem fringe d b m = T.junPA M hostIn legs root stem fringe d b m ++
      T.junXA M hostIn legs root stem fringe d b m ++ T.junX'A M hostIn legs root stem fringe d b m := rfl
  have RestEq : T.tag0RestA M hostIn legs root stem fringe old d = T.restLA M hostIn legs root stem fringe d ++ old :=
    (List.append_assoc _ _ _).symm
  rw [awayA,RestEq,T.passExtraA_eq,T.clearExtraXA_eq,T.clearExtraX'A_eq,List.map_append] at fixX
  unfold oldA
  rw [junEq]
  conv_rhs => rw [← List.map_id (old.map _ ++ _)]
  refine List.map_congr_left fun x hx => fixX x ?_
  simp only [List.mem_append] at hx ⊢
  tauto

/-- **The node layout after the move of case A** (Section 14): the drawing written by `tag0WriteASwept` has the
nodes of the live map after the cut. -/
theorem tag0WriteASwept_layout (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (h₁ : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length ≠ 1)
    (h₂ : (legs (M.vertex (M.face (M.degreeTwoBlack d)))).length ≠ 1)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (b : ℕ) (hb : ∀ e ∈ m.2.1.map Prod.fst, e < b) (col' : M'.Coloured)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    (T.tag0WriteASwept M hostIn legs root stem fringe d b m).2.2.Perm
      (M'.corners T.L (hostInA M hostIn stem fringe d) ++ M'.copies T.L (legsA M hostIn legs root stem fringe d b) ++
        ([] : List (List ℕ)).map (copyNode T.L) ++ T.physicalA M M' hostIn legs root stem fringe d b ++
        T.oldA M hostIn legs root stem fringe old d b m) := by
  have nodes := T.tag0WriteASwept_nodes M m hostIn legs physical old root stem fringe W d z b
  rw [T.tag0NodesA_eq] at nodes
  have fixX := T.awayA_fix M m hostIn legs physical old root stem fringe W d z h₁ h₂ mates b hb
  rw [List.map_congr_left fun x hx => fixX x hx,List.map_id'] at nodes
  refine nodes.trans ?_
  -- the pieces
  have cornersP : (M'.corners T.L (hostInA M hostIn stem fringe d)).Perm
      (renameNode (swapA M hostIn root stem fringe d b) (T.cornerFA M hostIn root stem fringe d b) ::
        (M.blackDarts.filter fun i => decide (i ∉ [M.degreeTwoBlack d,M.pair (M.rot (M.degreeTwoBlack d)),
          M.face (M.degreeTwoBlack d)])).map (M.cornerOf T.L hostIn)) :=
    T.cornersA_perm M M' m hostIn legs physical old root stem fringe W d z b hb step
  have copiesP : (M'.copies T.L (legsA M hostIn legs root stem fringe d b)).Perm
      (renameNode (swapA M hostIn root stem fringe d b) (T.copyFA M hostIn legs root stem fringe d b) ::
        (M.vertexReps.filter fun v => decide (v ∉ [M.vertex (M.degreeTwoBlack d),
          M.vertex (M.pair (M.rot (M.degreeTwoBlack d))),M.vertex (M.face (M.degreeTwoBlack d))])).map
          fun v => copyNode T.L (legs v)) :=
    T.copiesA_perm M M' m hostIn legs physical old root stem fringe W d z b hb col' step
  have physP : (T.physicalA M M' hostIn legs root stem fringe d b).Perm
      ((fringe (M.face (M.degreeTwoBlack d))).flatMap (FringeLeaf.nodes T) ++
        (shiftedA M hostIn stem fringe d b).flatMap (FringeLeaf.nodes T) ++
        (M.blackDarts.filter fun i => decide (i ∉ [M.degreeTwoBlack d,M.pair (M.rot (M.degreeTwoBlack d)),
          M.face (M.degreeTwoBlack d)])).flatMap (fun i =>
          linkNodes (T.strip (M.shore i)) (root i) (stem i) ++ (fringe i).flatMap (FringeLeaf.nodes T)) ++
        T.chainNodesXA M hostIn legs root stem fringe d b ++ T.chainNodesX'A M legs root stem d b) :=
    T.physicalA_perm M M' m hostIn legs physical old root stem fringe W d z b step
  have restFix : (T.restLA M hostIn legs root stem fringe d).map
      (renameNode (mergeRename (stemPairs (hostIn (M.degreeTwoBlack d)) (hostName (M.name (M.degreeTwoBlack d)))
        (stem (M.degreeTwoBlack d))))) = T.restLA M hostIn legs root stem fringe d :=
    T.tag0RestA_fix M m hostIn legs physical old root stem fringe W d z
  have RestEq : T.tag0RestA M hostIn legs root stem fringe old d = T.restLA M hostIn legs root stem fringe d ++ old :=
    (List.append_assoc _ _ _).symm
  rw [awayA,RestEq,T.passExtraA_eq,T.clearExtraXA_eq,T.clearExtraX'A_eq,List.map_append,restFix,
    T.oldA_eq M m hostIn legs physical old root stem fringe W d z h₁ h₂ mates b hb]
  refine List.Perm.symm ?_
  have big := ((((cornersP.append copiesP).append (List.Perm.refl ([] : List MacroVertex))).append physP).append
    (List.Perm.refl (old.map (renameNode (mergeRename (stemPairs (hostIn (M.degreeTwoBlack d))
      (hostName (M.name (M.degreeTwoBlack d))) (stem (M.degreeTwoBlack d))))) ++
      (T.junPA M hostIn legs root stem fringe d b m ++ T.junXA M hostIn legs root stem fringe d b m ++
        T.junX'A M hostIn legs root stem fringe d b m))))
  refine big.trans ?_
  rw [List.perm_iff_count]; intro v
  simp only [restLA,List.map_nil,List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]
  omega

end ReplayTable

end SymPlGH.Record.Direct
