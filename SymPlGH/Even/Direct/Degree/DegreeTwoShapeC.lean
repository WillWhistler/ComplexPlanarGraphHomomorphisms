module

public import SymPlGH.Even.Direct.Degree.DegreeTwoNextCWritten
public import SymPlGH.Even.Direct.Degree.DegreeTwoShapeB

/-!
# The state after the degree-two move of case C writes the live map after the cut

Lemmas 14.8 and 14.23. After the move of case C
the replay state `tag0StateC` is a `Shape` of the live map after the cut (`tag0StateC_shape`): the written data
after the cut (`tag0WriteC_written`) give the nodes and the physical clause; the old nodes are the old nodes
renamed by `renameC`, with the same words at their ports (`tag0WriteC_portWords`), so they stay record nodes,
natural and in normal form; the record clauses carry over (`tag0StateC_record`); the new drawing is plane
(`tag0WriteC_isPlanar`) with the nesting record of its components; every old ribbon keeps a port with each flag
(`tag0WriteC_opposite`). The face assignment of the old ribbons after the cut is the clause of
Lemma 14.23 that this theorem
takes as a hypothesis on the new drawing.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The two ends of the old ribbons after the move of case C** (Section 14). -/
theorem tag0WriteC_opposite (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (one : (legs (M.vertex (M.face (M.degreeTwoBlack d)))).length = 1)
    (opp : ∀ e ∈ m.2.1.map Prod.fst, (∀ x ∈ macroWord m e, x.1 ∈ T.oldLetters) →
      (e,false) ∈ m.2.2.flatMap Prod.snd ∧ (e,true) ∈ m.2.2.flatMap Prod.snd) :
    ∀ e ∈ (T.tag0WriteC M hostIn root stem d m).2.1.map Prod.fst,
      (∀ x ∈ macroWord (T.tag0WriteC M hostIn root stem d m) e, x.1 ∈ T.oldLetters) →
      (e,false) ∈ (T.tag0WriteC M hostIn root stem d m).2.2.flatMap Prod.snd ∧
      (e,true) ∈ (T.tag0WriteC M hostIn root stem d m).2.2.flatMap Prod.snd := by
  obtain ⟨sZ,-,-,-,-,-,-,-,sCx',-,fixedZ'⟩ := degreeTwo_separation T M m W.wf hostIn legs physical old
    root stem fringe W.coloured W.nodes W.phys W.ends W.copyLegs W.paths W.shored W.stemOld W.stemYs W.stemsApart
    W.leafOlds d z
  obtain ⟨shZ,shX',-⟩ := z.shores W.coloured W.shored
  have hostIn' := hostInWord_of T M m hostIn fringe W.coloured W.paths W.hostWord W.hostOutWord
  have col := W.coloured
  have D := tagB_darts col z
  dsimp only at D sZ sCx' fixedZ' shZ shX'
  obtain ⟨dzB,dxB,dx'B,vzx,vzx',vxx',-,-,-,rr,-,-⟩ := D
  set dz := M.degreeTwoBlack d with hdz
  set dx := M.pair (M.rot dz) with hdx
  set dx' := M.face dz with hdx'
  have dzx : dz ≠ dx := fun e => vzx (by rw [e])
  have dzx' : dz ≠ dx' := fun e => vzx' (by rw [e])
  have dxx' : dx ≠ dx' := fun e => vxx' (by rw [e])
  have darts : [dz,dx,dx'].Nodup := by simp [dzx,dzx',dxx']
  have inV : ∀ v ∈ [M.vertex dz,M.vertex dx,M.vertex dx'], v ∈ M.vertexReps := by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact col.vertex_mem_reps _ ((M.mem_blackDarts _).mp dzB).1
    · exact col.vertex_mem_reps _ ((M.mem_blackDarts _).mp dxB).1
    · exact col.vertex_mem_reps _ ((M.mem_blackDarts _).mp dx'B).1
  have inB : ∀ i ∈ [dz,dx,dx'], i ∈ M.blackDarts := by
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl <;> assumption
  have vertsNd : [M.vertex dz,M.vertex dx,M.vertex dx'].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,
      not_false_eq_true]
    exact ⟨⟨vzx,vzx'⟩,vxx'⟩
  have sx'z : M.shore dx' = !M.shore dz := by rw [shX',shZ,Bool.not_not]
  set m₀ := m.extendWords [.empty] with hm₀
  have wf₀ : m₀.WellFormed := m.wellFormed_extendWords W.wf _
  have wm : ∀ e, macroWord m₀ e = macroWord m e := fun e => macroWord_extendEmpty m W.wf e
  have wfun : macroWord m₀ = macroWord m := funext wm
  have opp₀ : ∀ e ∈ m₀.2.1.map Prod.fst, (∀ x ∈ macroWord m₀ e, x.1 ∈ T.oldLetters) →
      (e,false) ∈ m₀.2.2.flatMap Prod.snd ∧ (e,true) ∈ m₀.2.2.flatMap Prod.snd := fun e he ho =>
    opp e he (by rw [← wm e]; exact ho)
  have layout := degreeTwo_nodes T M m₀.2.2 hostIn legs physical old root stem fringe W.nodes W.phys dz dx dx'
    (M.vertex dz) (M.vertex dx) (M.vertex dx') darts inB vertsNd inV
  dsimp only at layout
  have eZ := stemRegion_of T M hostIn legs root stem dz (W.ends dz dzB)
    (legs_degreeTwo M legs root col W.copyLegs dz dzB rr)
  have eX' := stemRegion_of T M hostIn legs root stem dx' (W.ends dx' dx'B)
    (legs_single M legs root col W.copyLegs dx' dx'B one)
  have hn' : m₀.2.2.Perm (T.stemRegion (!M.shore dz) (root dx') (hostIn dx') (hostName (M.name dx')) (stem dx') ++
      (T.stemRegion (M.shore dz) (root dz) (hostIn dz) (hostName (M.name dz)) (stem dz) ++
        ((M.cornerOf T.L hostIn dx :: ((fringe dx).flatMap (FringeLeaf.nodes T) ++
            (fringe dz).flatMap (FringeLeaf.nodes T))) ++
          ((copyNode T.L (legs (M.vertex dx)) :: linkNodes (T.strip (M.shore dx)) (root dx) (stem dx)) ++
            ((fringe dx').flatMap (FringeLeaf.nodes T) ++
              ((M.blackDarts.filter fun i => decide (i ∉ [dz,dx,dx'])).map (M.cornerOf T.L hostIn) ++
              (M.vertexReps.filter fun v => decide (v ∉ [M.vertex dz,M.vertex dx,M.vertex dx'])).map
                (fun v => copyNode T.L (legs v)) ++
              (M.blackDarts.filter fun i => decide (i ∉ [dz,dx,dx'])).flatMap (fun i =>
                linkNodes (T.strip (M.shore i)) (root i) (stem i) ++ (fringe i).flatMap (FringeLeaf.nodes T)) ++
                old)))))) := by
    rw [← sx'z,← eZ,← eX']
    refine layout.trans ?_
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]
    omega
  have opp₁ := degreeTwoLeaf_opposite T m₀ wf₀ (M.shore dz) (root dx') (stem dx') (hostIn dx') (hostName (M.name dx'))
    (root dz) (stem dz) (hostIn dz) (hostName (M.name dz)) _ hn' sCx'
    (by rw [wfun,← sx'z]; exact W.chains dx' dx'B) (by rw [wm]; exact hostIn' dx' dx'B)
    (by rw [wm]; exact W.hostWord dx' dx'B) sZ (by rw [wfun]; exact W.chains dz dzB) (by rw [wm]; exact hostIn' dz dzB)
    fixedZ' opp₀
  set m₁ := T.degreeTwoWriteLeaf m₀ (M.shore dz) (root dx') (stem dx') (hostIn dx') (hostName (M.name dx'))
    (root dz) (stem dz) (hostIn dz) (hostName (M.name dz)) with hm₁
  rw [tag0WriteC_eq]
  intro e he ho
  simp only [Macro.rename,List.map_map,List.mem_map,Function.comp_def] at he
  obtain ⟨r,hr,rfl⟩ := he
  have hr' : r.1 ∈ m₁.2.1.map Prod.fst := List.mem_map_of_mem hr
  rw [macroWord_rename (swapC M d).injective] at ho
  obtain ⟨o₁,o₂⟩ := opp₁ r.1 hr' ho
  have lift : ∀ b, (r.1,b) ∈ m₁.2.2.flatMap Prod.snd →
      (swapC M d r.1,b) ∈ (m₁.rename (swapC M d)).2.2.flatMap Prod.snd := by
    intro b hb
    obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp hb
    refine List.mem_flatMap.mpr ⟨renameNode (swapC M d) v,List.mem_map_of_mem hv,?_⟩
    simp only [renameNode,List.mem_map]
    exact ⟨(r.1,b),hp,rfl⟩
  exact ⟨lift false o₁,lift true o₂⟩

/-- **The port words after the move of case C** (Section 14): a node of the old drawing renamed by `renameC` has
the same words at its ports in the new drawing. -/
theorem tag0WriteC_portWords (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (one : (legs (M.vertex (M.face (M.degreeTwoBlack d)))).length = 1)
    (v : MacroVertex) (hv' : renameNode (renameC M hostIn stem d) v ∈ (T.tag0WriteC M hostIn root stem d m).2.2) :
    (renameNode (renameC M hostIn stem d) v).2.flatMap (portWord (macroWord (T.tag0WriteC M hostIn root stem d m))) =
      v.2.flatMap (portWord (macroWord m)) := by
  have col := W.coloured
  have D := tagB_darts col z
  dsimp only at D
  obtain ⟨dzB,-,dx'B,-⟩ := D
  have hostIn' := hostInWord_of T M m hostIn fringe col W.paths W.hostWord W.hostOutWord
  have wf' := (T.tag0WriteC_value M m hostIn legs physical old root stem fringe W d z one).2
  have pairsSame : ∀ j ∈ M.blackDarts, ∀ p ∈ stemPairs (hostIn j) (hostName (M.name j)) (stem j),
      macroWord m p.1 = macroWord m p.2 := by
    intro j hj p hp
    simp only [stemPairs,List.mem_cons,List.mem_map] at hp
    rcases hp with rfl | ⟨l,hl,rfl⟩
    · exact (hostIn' j hj).trans (W.hostWord j hj).symm
    · exact ((W.chains j hj).2 l hl).1.symm
  set dz := M.degreeTwoBlack d with hdz
  set dx' := M.face dz with hdx'
  set m₁ := T.degreeTwoWriteLeaf (m.extendWords [.empty]) (M.shore dz) (root dx') (stem dx') (hostIn dx')
    (hostName (M.name dx')) (root dz) (stem dz) (hostIn dz) (hostName (M.name dz)) with hm₁
  set ρ := mergeRename (stemPairs (hostIn dz) (hostName (M.name dz)) (stem dz)) ∘
    mergeRename (stemPairs (hostIn dx') (hostName (M.name dx')) (stem dx')) with hρ
  have eq : T.tag0WriteC M hostIn root stem d m = m₁.rename (swapC M d) := rfl
  have ρWord : ∀ e, macroWord m (ρ e) = macroWord m e := fun e => by
    rw [hρ,Function.comp_apply,macroWord_mergeRename _ _ (pairsSame _ dzB),
      macroWord_mergeRename _ _ (pairsSame _ dx'B)]
  refine portWords_rename _ m _ v fun p hp => ?_
  have inNew : swapC M d (ρ p.1) ∈ (m₁.rename (swapC M d)).2.1.map Prod.fst := by
    have := wf'.ports _ hv' (renameC M hostIn stem d p.1,p.2) (by
      simp only [renameNode,List.mem_map]
      exact ⟨p,hp,rfl⟩)
    rw [eq] at this
    have h : renameC M hostIn stem d p.1 = swapC M d (ρ p.1) := rfl
    rw [h] at this
    simpa [Macro.ribbonNames] using this
  have in₁ : ρ p.1 ∈ m₁.2.1.map Prod.fst := by
    simp only [Macro.rename,List.map_map,List.mem_map,Function.comp_def] at inNew
    obtain ⟨r,hr,e⟩ := inNew
    rw [← (swapC M d).injective e]
    exact List.mem_map_of_mem hr
  have w₁ : macroWord m₁ (ρ p.1) = macroWord m (ρ p.1) := by
    rw [hm₁] at in₁ ⊢
    unfold ReplayTable.degreeTwoWriteLeaf at in₁ ⊢
    obtain ⟨he₁,hx₁,hx₂⟩ := (Macro.mem_names_mergeRegion _ _ _ _ _).mp in₁
    obtain ⟨-,hz₁,hz₂⟩ := (Macro.mem_names_mergeRegion _ _ _ _ _).mp he₁
    rw [Macro.macroWord_mergeRegion _ _ _ _ _ hx₁ hx₂,Macro.macroWord_mergeRegion _ _ _ _ _ hz₁ hz₂,
      macroWord_extendEmpty _ W.wf]
  show macroWord (m₁.rename (swapC M d)) (swapC M d (ρ p.1)) = _
  rw [macroWord_rename (swapC M d).injective,w₁,ρWord]

/-- **The state after the move of case C writes the live map after the cut** (for Lemma 14.13).
The face assignment after the cut is a hypothesis on the new drawing. -/
theorem tag0StateC_shape (entrance : MacroState) (M M' : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (shape : Shape T entrance M s hostIn legs [] physical old)
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (one : (legs (M.vertex (M.face (M.degreeTwoBlack d)))).length = 1)
    (col' : M'.Coloured) (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    (faces : ∃ ribbonFace : ℕ → ℕ,
      (M'.count ≠ 0 → ∀ e ∈ (T.tag0StateC M hostIn root stem d s).1.ribbonNames,
        (∃ a ∈ macroWord (T.tag0StateC M hostIn root stem d s).1 e, a.1 ∈ T.oldLetters) →
        ribbonFace e ∈ M'.darts ∧ M'.black (ribbonFace e) = false) ∧
      (∀ v ∈ old.map (renameNode (renameC M hostIn stem d)), ∀ p ∈ v.2, ∀ p' ∈ v.2,
        M'.SameFace (ribbonFace p.1) (ribbonFace p'.1)) ∧
      (∀ i ∈ M'.blackDarts, ∀ f ∈ fringeC M hostIn stem fringe d i,
        M'.SameFace (M'.pair i) (ribbonFace f.input) ∧
        ∀ link ∈ f.links, M'.SameFace (M'.pair i) (ribbonFace link.1) ∧ M'.SameFace (M'.pair i) (ribbonFace link.2.1)) ∧
      (∀ i ∈ M'.blackDarts, ∀ link ∈ stemC M hostIn stem d i,
        ∃ w ∈ M'.darts, M'.rot w = i ∧
        M'.SameFace (M'.pair i) (ribbonFace (if link.2.2.2 then link.2.1 else link.1)) ∧
          M'.SameFace w (ribbonFace (if link.2.2.2 then link.1 else link.2.1)))) :
    Shape T entrance M' (T.tag0StateC M hostIn root stem d s) (hostInC M hostIn stem d) (legsC M hostIn legs stem d) []
      (physicalC T M M' hostIn root stem fringe d) (old.map (renameNode (renameC M hostIn stem d))) := by
  have W' := T.tag0WriteC_written M M' s.1 hostIn legs physical old root stem fringe W d z one col' sh' step
  have wf' := (T.tag0WriteC_value M s.1 hostIn legs physical old root stem fringe W d z one).2
  have D := tagB_darts W.coloured z
  dsimp only at D
  obtain ⟨-,dxB,dx'B,-⟩ := D
  obtain ⟨-,shX',-⟩ := z.shores W.coloured W.shored
  have sub := tag0WriteC_sub T M hostIn root stem d s.1 W.wf (by rw [W.legWord T dxB,W.legWord T dx'B,shX'])
    (by rw [W.hostWord _ dxB,W.hostWord _ dx'B]) (by rw [← W.ends _ dx'B]; exact linkEnd_mem _ _)
    (W.names_of_black T dx'B).1 (W.names_of_black T dx'B).2
  obtain ⟨Wh,agree,hstarts,hist⟩ := shape.history
  obtain ⟨-,wiring,history⟩ := tag0StateC_record T M hostIn legs physical old root stem
    fringe d z s W T.oldLetters _ shape.wiring hist
  set s' := T.tag0StateC M hostIn root stem d s with hs'
  have d1 : s'.1 = T.tag0WriteC M hostIn root stem d s.1 := rfl
  have ws1 : s'.1.1 = s.1.1 ++ [WordNode.empty] := rfl
  set ρ := renameC M hostIn stem d with hρ
  have oldIn : ∀ v ∈ old, v ∈ s.1.2.2 := fun v hv => shape.nodes.symm.subset (List.mem_append_right _ hv)
  have oldIn' : ∀ v ∈ old, renameNode ρ v ∈ s'.1.2.2 := fun v hv =>
    W'.nodes.symm.subset (List.mem_append_right _ (List.mem_map_of_mem hv))
  have ports : ∀ v ∈ old, (renameNode ρ v).2.flatMap (portWord (macroWord s'.1)) =
      v.2.flatMap (portWord (macroWord s.1)) := fun v hv =>
    tag0WriteC_portWords T M s.1 hostIn legs physical old root stem fringe W d z one v (oldIn' v hv)
  have within : ∀ v ∈ old, ∀ recipe, v.1 = .inr recipe → recipe.Within s.1.1.length := fun v hv recipe hr =>
    shape.wellFormed.recipes v (oldIn v hv) recipe hr
  refine { wellFormed := wf'
           plane := Macro.isPlaneDrawing_nestingOf _
             (tag0WriteC_isPlanar T M s.1 hostIn legs physical old root stem fringe W d z one shape.plane.planar)
           nodes := W'.nodes
           legWord := fun i hi => ?_
           hostWord := W'.hostWord
           oldNodes := ?_
           oldNatural := ?_
           normalForm := ?_
           letters := fun e he a ha => ?_
           oldBased := fun e he hold => by
             have he' : e ∈ s'.1.2.1.map Prod.fst := by simpa [Macro.ribbonNames] using he
             obtain ⟨eo,ew⟩ := sub e he'
             rw [d1] at hold ⊢; rw [ew] at hold ⊢
             exact shape.oldBased e (by simpa [Macro.ribbonNames] using eo) hold
           oldPorts := fun v' hv' => by
             obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hv'
             exact oldPorts_of_portWords T.oldLetters v _ _ _ (ports v hv) (shape.oldPorts v hv)
           entranceNames := shape.entranceNames
           probes := fun p hp => ?_
           probesWithin := fun p hp => by
             rw [ws1,List.length_append]
             exact Expr.Within.mono (Nat.le_add_right _ _) (shape.probesWithin p hp)
           wiring := wiring
           strands := startsNamed_of_record shape.strands
             (by rw [hs', ReplayTable.tag0StateC, MacroState.withSubdrawing_strands])
             (fun e he => by rw [hs', ReplayTable.tag0StateC, MacroState.withSubdrawing_wiring]; exact he)
           opposite := fun e he ho =>
             tag0WriteC_opposite T M s.1 hostIn legs physical old root stem fringe W d z one
               (fun e' he' ho' => shape.opposite e' (by simpa [Macro.ribbonNames] using he') ho') e
               (by rw [← d1]; simpa [Macro.ribbonNames] using he) ho
           history := ⟨Wh,agree,
             hstarts.of_strands (by rw [hs', ReplayTable.tag0StateC, MacroState.withSubdrawing_strands]),history⟩
           physicalClause := ?_ }
  · rw [d1,W'.legWord T hi]
    simp [LiveMap.letter,PhysicalLabels.strand]
  · intro v' hv'
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hv'
    rcases shape.oldNodes v hv with ⟨l,hl,e⟩ | ⟨recipe,e,labels,words⟩
    · exact Or.inl ⟨l,hl,by simpa [renameNode] using e⟩
    · refine Or.inr ⟨recipe,by simpa [renameNode] using e,labels,fun w hw a ha => ?_⟩
      rw [ws1,word_extendEmpty] at ha
      exact words w hw a ha
  · intro v' hv' hl
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hv'
    have hl' : ∃ l, v.1 = .inl l := by simpa [renameNode] using hl
    obtain ⟨l,el⟩ := hl'
    rcases shape.oldNatural v hv ⟨l,el⟩ with nat | ⟨sh,l',hl',e'⟩
    swap
    · exact Or.inr ⟨sh,l',hl',e'⟩
    refine Or.inl ?_
    intro n h hp
    have := nat n h hp
    unfold nodeState at this ⊢
    have el' : (renameNode ρ v).1 = .inl l := by simpa [renameNode] using el
    rw [el'] at ⊢; rw [el] at this
    simp only at this ⊢
    rw [ports v hv]
    exact this
  · intro v' hv' recipe hr
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hv'
    have hr' : v.1 = .inr recipe := by simpa [renameNode] using hr
    rw [ws1]
    exact ownerForm_append T _ _ recipe (within v hv recipe hr') (shape.normalForm v hv recipe hr')
  · have he' : e ∈ s'.1.2.1.map Prod.fst := by simpa [Macro.ribbonNames] using he
    obtain ⟨eo,ew⟩ := sub e he'
    rw [d1] at ha; rw [ew] at ha
    exact shape.letters e (by simpa [Macro.ribbonNames] using eo) a ha
  · obtain ⟨labels,words⟩ := shape.probes p hp
    refine ⟨labels,fun w hw a ha => ?_⟩
    rw [ws1,word_extendEmpty] at ha
    exact words w hw a ha
  · exact WrittenData.physicalClause W' faces

end SymPlGH.Record.Direct
