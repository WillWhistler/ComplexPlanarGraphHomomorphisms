module

public import SymPlGH.Even.Direct.Degree.DegreeTwoStateMove
public import SymPlGH.Even.Direct.Degree.DegreeTwoTyped
public import SymPlGH.Even.Direct.Seed.SeedShape
public import SymPlGH.Even.Direct.Degree.DegreeTwoPlanar
public import SymPlGH.Even.Direct.Degree.DegreeTwoOpposite
public import SymPlGH.Even.Direct.WrittenPhysical

/-!
# The state after the degree-two move of case B writes the live map after the cut

Lemmas 14.8 and 14.23. After the move of case B
the replay state `tag0StateB` is a `Shape` of the live map after the cut (`tag0StateB_shape`): the written data
after the cut (`tag0WriteB_written`) give the nodes and the physical clause; the old nodes are the old nodes
renamed along ribbons with equal words over the word program extended by the empty word, so they stay record
nodes, natural and in normal form; the record clauses carry over (`MacroState.withSubdrawing_record`); the new
drawing is plane (`tag0WriteB_isPlanar`) with the nesting record of its components (`Macro.nestingOf`). Every old ribbon
keeps a port with each flag (`tag0WriteB_opposite`). The face assignment of the old ribbons after the cut is the clause
of Lemma 14.23 that this theorem takes as a hypothesis on the new drawing.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- Appending the empty word keeps the expansion of every address. -/
theorem word_extendEmpty (ws : WordProgram) (i : ℕ) : (ws ++ [WordNode.empty]).word i = ws.word i := by
  by_cases hi : i < ws.length
  · exact WordProgram.word_append ws _ hi
  · unfold WordProgram.word WordProgram.reads
    rw [WordProgram.readsFrom_append]
    simp only [WordProgram.readsFrom]
    have len := WordProgram.length_readsFrom [] ws
    simp only [List.length_nil,Nat.zero_add] at len
    rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (show (WordProgram.readsFrom [] ws).length ≤ i by omega)]
    by_cases he : i = ws.length
    · subst he
      rw [List.getElem?_append_right (by omega),len,Nat.sub_self]
      rfl
    · rw [List.getElem?_eq_none (by simp only [List.length_append,List.length_singleton]; omega)]

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The port words after the move of case B** (Section 14): a node of the old drawing renamed by the two
identifications has the same words at its ports in the new drawing. -/
theorem tag0WriteB_portWords (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (one : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length = 1)
    (v : MacroVertex) (hv' : renameNode (renameB M hostIn stem d) v ∈ (T.tag0WriteB M hostIn root stem d m).2.2) :
    (renameNode (renameB M hostIn stem d) v).2.flatMap (portWord (macroWord (T.tag0WriteB M hostIn root stem d m))) =
      v.2.flatMap (portWord (macroWord m)) := by
  have col := W.coloured
  have D := tagB_darts col z
  dsimp only at D
  obtain ⟨dzB,dxB,-⟩ := D
  have hostIn' := hostInWord_of T M m hostIn fringe col W.paths W.hostWord W.hostOutWord
  have wf' := (T.tag0WriteB_value M m hostIn legs physical old root stem fringe W d z one).2
  have pairsSame : ∀ j ∈ M.blackDarts, ∀ p ∈ stemPairs (hostIn j) (hostName (M.name j)) (stem j),
      macroWord m p.1 = macroWord m p.2 := by
    intro j hj p hp
    simp only [stemPairs,List.mem_cons,List.mem_map] at hp
    rcases hp with rfl | ⟨l,hl,rfl⟩
    · exact (hostIn' j hj).trans (W.hostWord j hj).symm
    · exact ((W.chains j hj).2 l hl).1.symm
  have ρWord : ∀ e, macroWord m (renameB M hostIn stem d e) = macroWord m e := fun e => by
    show macroWord m (mergeRename _ (mergeRename _ e)) = _
    rw [macroWord_mergeRename _ _ (pairsSame _ dxB),macroWord_mergeRename _ _ (pairsSame _ dzB)]
  refine portWords_rename _ m _ v fun p hp => ?_
  have port : renameB M hostIn stem d p.1 ∈ (T.tag0WriteB M hostIn root stem d m).2.1.map Prod.fst := by
    have := wf'.ports _ hv' (renameB M hostIn stem d p.1,p.2) (List.mem_map.mpr ⟨p,hp,rfl⟩)
    simpa [Macro.ribbonNames] using this
  rw [(tag0WriteB_sub T M hostIn root stem d m W.wf _ port).2,ρWord]

/-- **The state after the move of case B writes the live map after the cut** (for Lemma 14.13).
The face assignment after the cut is a hypothesis on the new drawing. -/
theorem tag0StateB_shape (entrance : MacroState) (M M' : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (shape : Shape T entrance M s hostIn legs [] physical old)
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (one : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length = 1)
    (col' : M'.Coloured) (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    (faces : ∃ ribbonFace : ℕ → ℕ,
      (M'.count ≠ 0 → ∀ e ∈ (T.tag0StateB M hostIn root stem d s).1.ribbonNames,
        (∃ a ∈ macroWord (T.tag0StateB M hostIn root stem d s).1 e, a.1 ∈ T.oldLetters) →
        ribbonFace e ∈ M'.darts ∧ M'.black (ribbonFace e) = false) ∧
      (∀ v ∈ old.map (renameNode (renameB M hostIn stem d)), ∀ p ∈ v.2, ∀ p' ∈ v.2,
        M'.SameFace (ribbonFace p.1) (ribbonFace p'.1)) ∧
      (∀ i ∈ M'.blackDarts, ∀ f ∈ fringeB M hostIn stem fringe d i,
        M'.SameFace (M'.pair i) (ribbonFace f.input) ∧
        ∀ link ∈ f.links, M'.SameFace (M'.pair i) (ribbonFace link.1) ∧ M'.SameFace (M'.pair i) (ribbonFace link.2.1)) ∧
      (∀ i ∈ M'.blackDarts, ∀ link ∈ stem ((dartCrosswalk M.count (M.vertexErased d)).getD i 0),
        ∃ w ∈ M'.darts, M'.rot w = i ∧
        M'.SameFace (M'.pair i) (ribbonFace (if link.2.2.2 then link.2.1 else link.1)) ∧
          M'.SameFace w (ribbonFace (if link.2.2.2 then link.1 else link.2.1)))) :
    Shape T entrance M' (T.tag0StateB M hostIn root stem d s) (hostInB M hostIn stem d) (legsB M legs d) []
      (physicalB T M M' hostIn root stem fringe d) (old.map (renameNode (renameB M hostIn stem d))) := by
  have W' := T.tag0WriteB_written M M' s.1 hostIn legs physical old root stem fringe W d z one col' sh' step
  have wf' := (T.tag0WriteB_value M s.1 hostIn legs physical old root stem fringe W d z one).2
  have sub := tag0WriteB_sub T M hostIn root stem d s.1 W.wf
  obtain ⟨Wh,agree,hstarts,hist⟩ := shape.history
  obtain ⟨-,wiring,history⟩ := s.withSubdrawing_record (T.tag0WriteB M hostIn root stem d s.1)
    T.oldLetters _ sub shape.wiring hist
  set s' := T.tag0StateB M hostIn root stem d s with hs'
  have d1 : s'.1 = T.tag0WriteB M hostIn root stem d s.1 := rfl
  have ws1 : s'.1.1 = s.1.1 ++ [WordNode.empty] := rfl
  set ρ := renameB M hostIn stem d with hρ
  -- the old nodes before and after the move
  have oldIn : ∀ v ∈ old, v ∈ s.1.2.2 := fun v hv => shape.nodes.symm.subset (List.mem_append_right _ hv)
  have oldIn' : ∀ v ∈ old, renameNode ρ v ∈ s'.1.2.2 := fun v hv =>
    W'.nodes.symm.subset (List.mem_append_right _ (List.mem_map_of_mem hv))
  have ports : ∀ v ∈ old, (renameNode ρ v).2.flatMap (portWord (macroWord s'.1)) =
      v.2.flatMap (portWord (macroWord s.1)) := fun v hv =>
    tag0WriteB_portWords T M s.1 hostIn legs physical old root stem fringe W d z one v (oldIn' v hv)
  have within : ∀ v ∈ old, ∀ recipe, v.1 = .inr recipe → recipe.Within s.1.1.length := fun v hv recipe hr =>
    shape.wellFormed.recipes v (oldIn v hv) recipe hr
  refine { wellFormed := wf'
           plane := Macro.isPlaneDrawing_nestingOf _
             (tag0WriteB_isPlanar T M s.1 hostIn legs physical old root stem fringe W d z one shape.plane.planar)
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
             (by rw [hs', ReplayTable.tag0StateB, MacroState.withSubdrawing_strands])
             (fun e he => by rw [hs', ReplayTable.tag0StateB, MacroState.withSubdrawing_wiring]; exact he)
           opposite := fun e he ho =>
             tag0WriteB_opposite T M s.1 hostIn legs physical old root stem fringe W d z one
               (fun e' he' ho' => shape.opposite e' (by simpa [Macro.ribbonNames] using he') ho') e
               (by rw [← d1]; simpa [Macro.ribbonNames] using he) ho
           history := ⟨Wh,agree,
             hstarts.of_strands (by rw [hs', ReplayTable.tag0StateB, MacroState.withSubdrawing_strands]),history⟩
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
