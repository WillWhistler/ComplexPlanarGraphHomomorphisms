module

public import SymPlGH.Even.Direct.Degree.DegreeTwoNextCData

/-!
# The nodes of the drawing after a degree-two move whose neighbour `x'` has degree two

See Section 14. Every node of the drawing written by `tag0WriteC` is a node
of the drawing before the move, outside the two contracted stems, renamed by `renameC`; read on the live map
after the cut (`tag0WriteC_nodes`), these are the corners of the survivors (the survivor `dx'` with the corner of
`dx`), the COPY nodes after the cut (the merged vertex keeps the COPY node of `x`), the stems and fringe leaves of
the survivors (`dx'` with the stem of `dx` and the fringe leaves of `dx`, `dz` and `dx'`), and the old nodes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- Renaming a copy node renames its legs. -/
theorem renameNode_copyNode (L : PhysicalLabels) (ρ : ℕ → ℕ) (l : List ℕ) :
    renameNode ρ (copyNode L l) = copyNode L (l.map ρ) := by
  simp [renameNode,copyNode,List.map_map,Function.comp_def]

/-- Renaming a corner node renames its three ports. -/
theorem renameNode_cornerNode (ρ : ℕ → ℕ) (label a b c : ℕ) :
    renameNode ρ (cornerNode label a b c) = cornerNode label (ρ a) (ρ b) (ρ c) := rfl

/-- The source of the fringe leaves of a survivor after the move of case C. -/
def fringeSrcC (M : LiveMap) (fringe : ℕ → List FringeLeaf) (d o : ℕ) : List FringeLeaf :=
  if o = M.face (M.degreeTwoBlack d) then
    fringe (M.pair (M.rot (M.degreeTwoBlack d))) ++ fringe (M.degreeTwoBlack d) ++ fringe (M.face (M.degreeTwoBlack d))
  else fringe o

/-- The corners after the move are the corners of the sources of the survivors, renamed. -/
theorem tagC_corners {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M M' : LiveMap) (m : Macro)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (one : (legs (M.vertex (M.face (M.degreeTwoBlack d)))).length = 1)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    M'.corners T.L (hostInC M hostIn stem d) =
      ((M.blackDarts.filter fun i => decide (i ∉ [M.degreeTwoBlack d,M.pair (M.rot (M.degreeTwoBlack d))])).map
        (fun o => M.cornerOf T.L hostIn (physC M d o))).map (renameNode (renameC M hostIn stem d)) := by
  have K₀ := keptC_of_written T M m hostIn legs physical old root stem fringe W d z one
  have D := tagB_darts W.coloured z
  dsimp only at D
  obtain ⟨dzB,dxB,-,vzx,-,vxx',-⟩ := D
  obtain ⟨-,shX',-⟩ := z.shores W.coloured W.shored
  unfold LiveMap.corners
  rw [← tagB_survivors W.coloured z step,List.map_map,List.map_map]
  refine List.map_congr_left fun k hk => ?_
  obtain ⟨klt,oB,oz,ox⟩ := tagB_survivor W.coloured z step hk
  simp only [Function.comp_def,LiveMap.cornerOf,renameNode_cornerNode,hostInC,srcC]
  by_cases h' : (dartCrosswalk M.count (M.vertexErased d)).getD k 0 = M.face (M.degreeTwoBlack d)
  · have dxz : M.pair (M.rot (M.degreeTwoBlack d)) ≠ M.degreeTwoBlack d := fun e => vzx (by rw [e])
    have dxx : M.pair (M.rot (M.degreeTwoBlack d)) ≠ M.face (M.degreeTwoBlack d) := fun e => vxx' (by rw [e])
    obtain ⟨kl,kh,-⟩ := K₀.2.2 _ dxB dxz dxx
    simp only [physC,h',↓reduceIte,LiveMap.cornerLabel,step.shore k klt,step.name k klt,kl.rename,kh.rename,
      swapC_leg,swapC_host,shX']
  · have p : physC M d ((dartCrosswalk M.count (M.vertexErased d)).getD k 0) =
        (dartCrosswalk M.count (M.vertexErased d)).getD k 0 := by
      unfold physC; exact ite_eq_right_iff.mpr fun h => absurd h h'
    obtain ⟨-,-,fx⟩ := K₀.2.2 _ oB oz h'
    obtain ⟨f₁,f₂⟩ := fx ox
    rw [p]
    simp only [LiveMap.cornerLabel,step.shore k klt,step.name k klt,f₁,f₂]

/-- The COPY nodes after the move: the COPY node of `x` for the merged vertex and the COPY nodes of the
vertices away from the cut, all renamed. -/
theorem tagC_copies {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M M' : LiveMap) (m : Macro)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (col' : M'.Coloured)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    (M'.copies T.L (legsC M hostIn legs stem d)).Perm
      ((copyNode T.L (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))) ::
        (M.vertexReps.filter fun v => decide (v ∉ [M.vertex (M.degreeTwoBlack d),
          M.vertex (M.pair (M.rot (M.degreeTwoBlack d))),M.vertex (M.face (M.degreeTwoBlack d))])).map
          fun v => copyNode T.L (legs v)).map (renameNode (renameC M hostIn stem d))) := by
  have col := W.coloured
  have D := tagB_darts col z
  dsimp only at D
  obtain ⟨-,dxB,dx'B,vzx,vzx',vxx',-,vface,vdz,-,-,mates⟩ := D
  set dz := M.degreeTwoBlack d with hdz
  set dx := M.pair (M.rot dz) with hdx
  set dx' := M.face dz with hdx'
  set ρ := renameC M hostIn stem d with hρ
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
    (if c = M.vertex (M.pair d) then legs (M.vertex dx) else legs c))
  rw [List.map_map] at reps
  have eL : M'.copies T.L (legsC M hostIn legs stem d) =
      (M'.vertexReps.map ((fun c => copyNode T.L (if c = M.vertex (M.pair d) then legs (M.vertex dx) else legs c)) ∘
        fun v' => M.cutClass d ((dartCrosswalk M.count (M.vertexErased d)).getD v' 0))).map (renameNode ρ) := by
    unfold LiveMap.copies legsC
    rw [List.map_map]
    refine List.map_congr_left fun v _ => ?_
    simp only [Function.comp_def,renameNode_copyNode]
    split_ifs <;> rfl
  rw [eL]
  refine List.Perm.map _ (reps.trans (List.Perm.of_eq ?_))
  rw [VoEq,List.map_cons,ite_eq_left_of_eq_true _ _ (eq_self _)]
  congr 1
  refine List.map_congr_left fun v hv => ?_
  obtain ⟨-,hvn⟩ := List.mem_filter.mp hv
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or,decide_eq_true_eq] at hvn
  have na : v ≠ M.vertex (M.pair d) := fun e => by
    rcases (mergedIff (M.pair d)).mp (Or.inl rfl) with h | h
    · exact hvn.2.1 (by rw [e,h])
    · exact hvn.2.2 (by rw [e,h])
  simp only [na,↓reduceIte]

/-- The physical material after the move, read back on the sources of the survivors and renamed. -/
theorem tagC_phys {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M M' : LiveMap) (m : Macro)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    physicalC T M M' hostIn root stem fringe d =
      ((M.blackDarts.filter fun i => decide (i ∉ [M.degreeTwoBlack d,M.pair (M.rot (M.degreeTwoBlack d))])).flatMap
        fun o => linkNodes (T.strip (M.shore o)) (root (physC M d o)) (stem (physC M d o)) ++
          (fringeSrcC M fringe d o).flatMap (FringeLeaf.nodes T)).map (renameNode (renameC M hostIn stem d)) := by
  unfold physicalC fringeC
  rw [List.map_flatMap,← tagB_survivors W.coloured z step,List.flatMap_map]
  refine List.flatMap_congr fun k hk => ?_
  obtain ⟨klt,-⟩ := tagB_survivor W.coloured z step hk
  rw [step.shore k klt,List.map_append (f := renameNode (renameC M hostIn stem d)),linkNodes_renameAll]
  refine congrArg₂ (fun a b : List MacroVertex => a ++ b) rfl ?_
  rw [List.map_flatMap,List.flatMap_map]
  exact List.flatMap_congr fun g _ => (fringeNodes_renameAll T _ g).symm

/-- **The node layout after the move of case C** (Section 14): the drawing written by `tag0WriteC` has the
nodes of the live map after the cut, with the renamed old nodes. -/
theorem tag0WriteC_nodes {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M M' : LiveMap) (m : Macro)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (one : (legs (M.vertex (M.face (M.degreeTwoBlack d)))).length = 1) (col' : M'.Coloured)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    (T.tag0WriteC M hostIn root stem d m).2.2.Perm
      (M'.corners T.L (hostInC M hostIn stem d) ++ M'.copies T.L (legsC M hostIn legs stem d) ++
        ([] : List (List ℕ)).map (copyNode T.L) ++ physicalC T M M' hostIn root stem fringe d ++
        old.map (renameNode (renameC M hostIn stem d))) := by
  have col := W.coloured
  obtain ⟨-,shX',-⟩ := z.shores col W.shored
  have D := tagB_darts col z
  dsimp only at D shX'
  obtain ⟨-,-,dx'B,-,vzx',vxx',-,-,-,-,-,-⟩ := D
  rw [tagC_corners T M M' m hostIn legs physical old root stem fringe W d z one step,
    tagC_phys T M M' m hostIn legs physical old root stem fringe W d z step]
  have copiesPerm := tagC_copies T M M' m hostIn legs physical old root stem fringe W d z col' step
  have h := T.tag0WriteC_leafHyps_at M m hostIn legs physical old root stem fringe W d z one
  set dz := M.degreeTwoBlack d with hdz
  set dx := M.pair (M.rot dz) with hdx
  set dx' := M.face dz with hdx'
  set ρ := renameC M hostIn stem d with hρ
  have dzx' : dz ≠ dx' := fun e => vzx' (by rw [e])
  have dxx' : dx ≠ dx' := fun e => vxx' (by rw [e])
  set Bk := M.blackDarts.filter fun i => decide (i ∉ [dz,dx]) with hBk
  set Bo := M.blackDarts.filter fun i => decide (i ∉ [dz,dx,dx']) with hBo
  set Vo := M.vertexReps.filter fun v => decide (v ∉ [M.vertex dz,M.vertex dx,M.vertex dx']) with hVo
  set Lk := fun i => linkNodes (T.strip (M.shore i)) (root i) (stem i) with hLk
  set Fk := fun i => (fringe i).flatMap (FringeLeaf.nodes T) with hFk
  set X₀ := (M.cornerOf T.L hostIn dx :: (Fk dx ++ Fk dz)) ++ ((copyNode T.L (legs (M.vertex dx)) :: Lk dx) ++
    (Fk dx' ++ (Bo.map (M.cornerOf T.L hostIn) ++ Vo.map (fun v => copyNode T.L (legs v)) ++
      Bo.flatMap (fun i => Lk i ++ Fk i) ++ old))) with hX₀
  have hX : T.tag0RestC M hostIn legs root stem fringe old dz dx dx' = X₀ := rfl
  rw [hX] at h
  have spec := T.degreeTwoLeaf_spec _ (m.wellFormed_extendWords W.wf _) _ _ _ _ _ _ _ _ _ X₀ h.nodes h.ndz h.cwz
    h.waz h.wbz h.ndy h.cwy h.way h.why h.fixed
  have nodes₀ := (spec.2.2).map (renameNode (swapC M d))
  rw [List.map_map,List.map_map] at nodes₀
  rw [show ((renameNode (swapC M d) ∘
      renameNode (mergeRename (stemPairs (hostIn dz) (hostName (M.name dz)) (stem dz)))) ∘
    renameNode (mergeRename (stemPairs (hostIn dx') (hostName (M.name dx')) (stem dx')))) = renameNode ρ from
      funext fun v => by simp only [Function.comp_apply,renameNode_comp]; rfl] at nodes₀
  rw [tag0WriteC_eq]
  refine nodes₀.trans ?_
  have memBk : ∀ o, o ∈ Bk ↔ o ∈ M.blackDarts ∧ o ≠ dz ∧ o ≠ dx := by
    intro o; simp [hBk]
  have BkPerm : Bk.Perm (dx' :: Bo) := by
    have sp := perm_split Bk [dx'] (M.blackDarts_nodup.filter _) (List.nodup_singleton _) (by
      intro i hi; rw [List.mem_singleton.mp hi]; exact (memBk dx').mpr ⟨dx'B,Ne.symm dzx',Ne.symm dxx'⟩)
    have e : (Bk.filter fun x => decide (x ∉ [dx'])) = Bo := by
      rw [hBk,hBo,List.filter_filter]
      refine List.filter_congr fun i _ => ?_
      by_cases a : i = dz <;> by_cases b : i = dx <;> by_cases c : i = dx' <;> simp [a,b,c]
    rw [e] at sp
    exact sp
  have physD : physC M d dx' = dx := by unfold physC; exact ite_eq_left_iff.mpr fun h => absurd rfl h
  have physO : ∀ o ∈ Bo, physC M d o = o := fun o ho => by
    have : o ≠ dx' := by simp [hBo] at ho; exact ho.2.2.2
    unfold physC; exact ite_eq_right_iff.mpr fun h => absurd h this
  have fsD : fringeSrcC M fringe d dx' = fringe dx ++ fringe dz ++ fringe dx' := by
    unfold fringeSrcC; exact ite_eq_left_iff.mpr fun h => absurd rfl h
  have fsO : ∀ o ∈ Bo, fringeSrcC M fringe d o = fringe o := fun o ho => by
    have : o ≠ dx' := by simp [hBo] at ho; exact ho.2.2.2
    unfold fringeSrcC; exact ite_eq_right_iff.mpr fun h => absurd h this
  have cornersP : (Bk.map fun o => M.cornerOf T.L hostIn (physC M d o)).Perm
      (M.cornerOf T.L hostIn dx :: Bo.map (M.cornerOf T.L hostIn)) := by
    refine (BkPerm.map _).trans (List.Perm.of_eq ?_)
    rw [List.map_cons,physD]
    congr 1
    exact List.map_congr_left fun o ho => by rw [physO o ho]
  have physP : (Bk.flatMap fun o => linkNodes (T.strip (M.shore o)) (root (physC M d o)) (stem (physC M d o)) ++
      (fringeSrcC M fringe d o).flatMap (FringeLeaf.nodes T)).Perm
      ((Lk dx ++ (Fk dx ++ Fk dz ++ Fk dx')) ++ Bo.flatMap fun i => Lk i ++ Fk i) := by
    refine (BkPerm.flatMap_right _).trans (List.Perm.of_eq ?_)
    rw [List.flatMap_cons,physD,fsD,shX']
    congr 1
    · simp [hLk,hFk,List.flatMap_append]
    · exact List.flatMap_congr fun o ho => by rw [physO o ho,fsO o ho]
  rw [List.map_nil,List.append_nil]
  refine List.Perm.trans ?_ (((((List.Perm.refl _).append copiesPerm).append (List.Perm.refl _)).append
    (List.Perm.refl _)).symm)
  rw [← List.map_append,← List.map_append,← List.map_append]
  refine List.Perm.map _ ?_
  have big := ((cornersP.append (List.Perm.refl (copyNode T.L (legs (M.vertex dx)) ::
    Vo.map fun v => copyNode T.L (legs v)))).append physP).append (List.Perm.refl old)
  refine List.Perm.trans ?_ big.symm
  rw [List.perm_iff_count]; intro v
  simp only [hX₀,List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append,List.map_cons]
  omega

end SymPlGH.Record.Direct
