module

public import SymPlGH.Even.Direct.Degree.DegreeTwoNextBData

/-!
# The nodes of the drawing after a degree-two move whose neighbour `x` has degree two

See Section 14. The drawing written by `tag0WriteB` has the node layout
of the live map after the cut (`tag0WriteB_nodes`): the corners of the surviving black darts with renamed
host ribbons, the COPY nodes of the vertices after the cut (the merged vertex keeps the COPY node of `x'`),
the stems and fringe leaves of the survivors (the dart before `dx` receives the fringe leaves of `dx` and
`dz`), and the old nodes renamed by the two contractions.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- The corners after the move are the corners of the survivors with renamed host ribbons. -/
theorem tagB_corners {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M M' : LiveMap) (m : Macro)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (one : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length = 1)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    M'.corners T.L (hostInB M hostIn stem d) =
      ((M.blackDarts.filter fun i => decide (i ∉ [M.degreeTwoBlack d,M.pair (M.rot (M.degreeTwoBlack d))])).map
        (M.cornerOf T.L hostIn)).map (renameNode (renameB M hostIn stem d)) := by
  have K₀ := keptB_of_written T M m hostIn legs physical old root stem fringe W d z one
  unfold LiveMap.corners
  rw [← tagB_survivors W.coloured z step,List.map_map,List.map_map]
  refine List.map_congr_left fun k hk => ?_
  obtain ⟨klt,oB,oz,ox⟩ := tagB_survivor W.coloured z step hk
  obtain ⟨k₁,k₂⟩ := K₀.2.2 _ oB oz ox
  simp only [Function.comp_def,LiveMap.cornerOf,LiveMap.cornerLabel,step.shore k klt,step.name k klt,renameNode,
    cornerNode,List.map_cons,List.map_nil,k₁.rename,k₂.rename,hostInB]

/-- The COPY node of a vertex away from `z` and `x` is not renamed. -/
theorem tagB_copyFix {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M : LiveMap) (m : Macro)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (one : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length = 1) :
    ∀ v ∈ M.vertexReps, v ≠ M.vertex (M.degreeTwoBlack d) → v ≠ M.vertex (M.pair (M.rot (M.degreeTwoBlack d))) →
      renameNode (renameB M hostIn stem d) (copyNode T.L (legs v)) = copyNode T.L (legs v) := by
  have K₀ := keptB_of_written T M m hostIn legs physical old root stem fringe W d z one
  intro v hv vz vx
  refine renameNode_eq_self _ _ fun q hq => ?_
  simp only [copyNode,List.mem_map] at hq
  obtain ⟨l,hl,rfl⟩ := hq
  obtain ⟨o,ho,rfl⟩ := List.mem_map.mp ((W.copyLegs v hv).subset hl)
  obtain ⟨oB,ov⟩ := List.mem_filter.mp ho
  have ov' : M.vertex o = v := by simpa using ov
  exact (K₀.2.1 o oB (fun e => vz (by rw [← ov',e])) (fun e => vx (by rw [← ov',e])) _
    (List.mem_append_left _ (head_mem_linkLegs _ _))).rename

/-- The COPY nodes after the move: the COPY node of `x'` for the merged vertex and the COPY nodes of the
vertices away from the cut, all renamed. -/
theorem tagB_copies {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M M' : LiveMap) (m : Macro)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (one : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length = 1) (col' : M'.Coloured)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    (M'.copies T.L (legsB M legs d)).Perm
      ((copyNode T.L (legs (M.vertex (M.face (M.degreeTwoBlack d)))) ::
        (M.vertexReps.filter fun v => decide (v ∉ [M.vertex (M.degreeTwoBlack d),
          M.vertex (M.pair (M.rot (M.degreeTwoBlack d))),M.vertex (M.face (M.degreeTwoBlack d))])).map
          fun v => copyNode T.L (legs v)).map (renameNode (renameB M hostIn stem d))) := by
  have col := W.coloured
  have D := tagB_darts col z
  dsimp only at D
  obtain ⟨-,dxB,dx'B,vzx,vzx',vxx',-,vface,vdz,-,-,mates⟩ := D
  have copyFix := tagB_copyFix T M m hostIn legs physical old root stem fringe W d z one
  set dz := M.degreeTwoBlack d with hdz
  set dx := M.pair (M.rot dz) with hdx
  set dx' := M.face dz with hdx'
  have dx'lt := ((M.mem_blackDarts _).mp dx'B).1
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
    (if c = M.vertex (M.pair d) then legs (M.vertex dx') else legs c))
  rw [List.map_map] at reps
  refine (List.Perm.of_eq rfl).trans (reps.trans (List.Perm.of_eq ?_))
  rw [VoEq,List.map_cons,List.map_cons,List.map_map,ite_eq_left_of_eq_true _ _ (eq_self _)]
  congr 1
  · exact (copyFix _ (col.vertex_mem_reps _ dx'lt) (fun e => vzx' e.symm) (fun e => vxx' e.symm)).symm
  · refine List.map_congr_left fun v hv => ?_
    obtain ⟨hvR,hvn⟩ := List.mem_filter.mp hv
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or,decide_eq_true_eq] at hvn
    have na : v ≠ M.vertex (M.pair d) := fun e => by
      rcases (mergedIff (M.pair d)).mp (Or.inl rfl) with h | h
      · exact hvn.2.1 (by rw [e,h])
      · exact hvn.2.2 (by rw [e,h])
    simp only [Function.comp_def,na,↓reduceIte]
    exact (copyFix v hvR hvn.1 hvn.2.1).symm

/-- The physical material after the move, read back on the survivors and renamed. -/
theorem tagB_phys {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M M' : LiveMap) (m : Macro)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (one : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length = 1)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    physicalB T M M' hostIn root stem fringe d =
      ((M.blackDarts.filter fun i => decide (i ∉ [M.degreeTwoBlack d,M.pair (M.rot (M.degreeTwoBlack d))])).flatMap
        fun o => linkNodes (T.strip (M.shore o)) (root o) (stem o) ++
          (fringe o ++ (if M.face o = M.pair (M.rot (M.degreeTwoBlack d)) then
            fringe (M.pair (M.rot (M.degreeTwoBlack d))) ++ fringe (M.degreeTwoBlack d) else [])).flatMap
            (FringeLeaf.nodes T)).map (renameNode (renameB M hostIn stem d)) := by
  have K₀ := keptB_of_written T M m hostIn legs physical old root stem fringe W d z one
  unfold physicalB fringeB
  rw [List.map_flatMap,← tagB_survivors W.coloured z step,List.flatMap_map]
  refine List.flatMap_congr fun k hk => ?_
  obtain ⟨klt,oB,oz,ox⟩ := tagB_survivor W.coloured z step hk
  rw [step.shore k klt,List.map_append (f := renameNode (renameB M hostIn stem d))]
  refine congrArg₂ (fun a b : List MacroVertex => a ++ b) ?_ ?_
  · refine (map_renameNode_eq_self _ _ fun x hx => ?_).symm
    have := (linkNodes_portList _ _ _).subset hx
    refine (K₀.2.1 _ oB oz ox x ?_).rename
    rcases List.mem_append.mp this with h | h
    · exact List.mem_append_left _ (List.dropLast_subset _ h)
    · rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ (by rw [linkLegs_eq_cons_tail]; exact List.mem_cons_of_mem _ h)
      · exact List.mem_append_right _ h
  · rw [List.map_flatMap,List.flatMap_map]
    exact List.flatMap_congr fun g _ => (fringeNodes_renameAll T _ g).symm

/-- **The node layout after the move of case B** (Section 14): the drawing written by `tag0WriteB` has the
nodes of the live map after the cut, with the renamed old nodes. -/
theorem tag0WriteB_nodes {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M M' : LiveMap) (m : Macro)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (one : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length = 1) (col' : M'.Coloured)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    (T.tag0WriteB M hostIn root stem d m).2.2.Perm
      (M'.corners T.L (hostInB M hostIn stem d) ++ M'.copies T.L (legsB M legs d) ++
        ([] : List (List ℕ)).map (copyNode T.L) ++ physicalB T M M' hostIn root stem fringe d ++
        old.map (renameNode (renameB M hostIn stem d))) := by
  have col := W.coloured
  have D := tagB_darts col z
  dsimp only at D
  obtain ⟨-,-,dx'B,-,vzx',vxx',-,-,-,-,-,-⟩ := D
  obtain ⟨p,pB,pdz,pdx,hp,pUniq⟩ := tagB_before col z
  rw [tagB_corners T M M' m hostIn legs physical old root stem fringe W d z one step,
    tagB_phys T M M' m hostIn legs physical old root stem fringe W d z one step]
  have copiesPerm := tagB_copies T M M' m hostIn legs physical old root stem fringe W d z one col' step
  have h := T.tag0WriteB_leafHyps_at M m hostIn legs physical old root stem fringe W d z one
  set dz := M.degreeTwoBlack d with hdz
  set dx := M.pair (M.rot dz) with hdx
  set dx' := M.face dz with hdx'
  set ρ := renameB M hostIn stem d with hρ
  have dzx' : dz ≠ dx' := fun e => vzx' (by rw [e])
  have dxx' : dx ≠ dx' := fun e => vxx' (by rw [e])
  set Bk := M.blackDarts.filter fun i => decide (i ∉ [dz,dx]) with hBk
  set Bo := M.blackDarts.filter fun i => decide (i ∉ [dz,dx,dx']) with hBo
  set Vo := M.vertexReps.filter fun v => decide (v ∉ [M.vertex dz,M.vertex dx,M.vertex dx']) with hVo
  set Lk := fun i => linkNodes (T.strip (M.shore i)) (root i) (stem i) with hLk
  set Fk := fun i => (fringe i).flatMap (FringeLeaf.nodes T) with hFk
  have spec := T.degreeTwoLeaf_spec _ (m.wellFormed_extendWords W.wf _) _ _ _ _ _ _ _ _ _ _ h.nodes h.ndz h.cwz
    h.waz h.wbz h.ndy h.cwy h.way h.why h.fixed
  have nodes₀ := spec.2.2
  rw [List.map_map,show (renameNode (mergeRename (stemPairs (hostIn dx) (hostName (M.name dx)) (stem dx))) ∘
    renameNode (mergeRename (stemPairs (hostIn dz) (hostName (M.name dz)) (stem dz)))) = renameNode ρ from
      funext fun v => renameNode_comp _ _ v] at nodes₀
  show (T.degreeTwoWriteLeaf (m.extendWords [.empty]) (M.shore dx) (root dz) (stem dz) (hostIn dz)
    (hostName (M.name dz)) (root dx) (stem dx) (hostIn dx) (hostName (M.name dx))).2.2.Perm _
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
  have physSplit := ite_split_perm Bk Bo dx' p Lk fringe (FringeLeaf.nodes T) (fun o => M.face o = dx)
    (fringe dx ++ fringe dz) BkPerm ((memBk p).mpr ⟨pB,pdz,pdx⟩) (M.blackDarts_nodup.filter _)
    (fun o ho e => pUniq o ((memBk o).mp ho).1 e) hp
  rw [List.flatMap_append] at physSplit
  rw [List.map_nil,List.append_nil]
  refine List.Perm.trans ?_ (((((List.Perm.refl _).append copiesPerm).append (List.Perm.refl _)).append
    (List.Perm.refl _)).symm)
  rw [← List.map_append,← List.map_append,← List.map_append]
  refine List.Perm.map _ ?_
  exact List.Perm.symm <| degreeTwo_rearrange Bk Bo (M.cornerOf T.L hostIn) dx' (copyNode T.L (legs (M.vertex dx')))
    (Vo.map fun v => copyNode T.L (legs v)) (Lk dx') (Fk dx') (Bo.flatMap fun i => Lk i ++ Fk i)
    (Fk dx ++ Fk dz) old _ BkPerm physSplit

end SymPlGH.Record.Direct
