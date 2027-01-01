module

public import SymPlGH.Even.Direct.Leaf.LeafDigonOld
public import SymPlGH.Even.Direct.Leaf.LeafShapeGrafts
public import SymPlGH.Even.Direct.ShapeHistory

/-!
# The state after the digon writes the empty live map

See Section 14. When the hub of a black
leaf petal has degree two and the vertex cut at the leaf leaves no dart, the state after the move writes the empty live
map with the detached COPY nodes of the endpoints that received grafts (`tag2StateDigon_shape`): the written data of
`tag2WriteDigon_written`, the old nodes renamed by the merges of the two stems (`tag2WriteDigon_oldClauses`), the facts
of the writer (`tag2WriteDigon_facts`: plane, based, opposite old ends, new words of old and physical letters), the
record clauses and the history of the state (`tag2StateDigon_recordAll`, `tag2StateDigon_history`); every face clause
holds at the one face of the empty map.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The old clauses after the writer of the digon** (for Lemma 14.13): the non-physical nodes of the written
drawing are the old nodes renamed by `digonRename`, each a node of the record of the written drawing, natural when it is
an old coupon, its owner recipe in normal form and its ports reading ribbons of old letters, and grouping junctions on
old words. -/
theorem tag2WriteDigon_oldClauses (entrance : MacroState) (M : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (shape : Shape T entrance M s hostIn legs [] physical old)
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (rr : M.rot (M.rot (M.face d)) = M.face d) (b : ℕ) (hb : ∀ x ∈ s.1.2.1.map Prod.fst, x < b)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    ∃ O J : List MacroVertex, (T.nonPhys (T.tag2WriteDigon M hostIn root stem fringe d b s.1).2.2).Perm (O ++ J) ∧
      (∀ v ∈ J, T.OldJunction s.1.1.length (T.tag2WriteDigon M hostIn root stem fringe d b s.1) v) ∧
      ∀ v ∈ O, T.RecordNode (T.tag2WriteDigon M hostIn root stem fringe d b s.1) v ∧
        ((∃ l, v.1 = .inl l) → T.NaturalNode (T.tag2WriteDigon M hostIn root stem fringe d b s.1) v ∨
          T.VacuumNode v) ∧
        (∀ recipe, v.1 = .inr recipe → T.OwnerForm (T.tag2WriteDigon M hostIn root stem fringe d b s.1).1 recipe) ∧
        ∀ p ∈ v.2, ∀ a ∈ macroWord (T.tag2WriteDigon M hostIn root stem fringe d b s.1) p.1, a.1 ∈ T.oldLetters := by
  have oldNP : ∀ v ∈ old, T.physNode v = false := fun v hv => T.physNode_of_recordNode (shape.oldNodes v hv)
  obtain ⟨⟨J,pJ,hJ⟩,words⟩ := T.tag2WriteDigon_oldNodes M s.1 hostIn legs physical old root stem fringe W d bl rr b
    hb mates oldNP shape.oldPorts
  obtain ⟨-,-,more,eP,-⟩ := (T.tag2WriteDigon_facts M s.1 hostIn legs physical old root stem fringe W d bl rr b hb
    mates).old
  have ext : ∃ more : WordProgram, (T.tag2WriteDigon M hostIn root stem fringe d b s.1).1 = s.1.1 ++ more :=
    ⟨more,eP⟩
  refine ⟨old.map (renameNode (digonRename M stem fringe d b)),J,pJ,hJ,fun v hv => ?_⟩
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
  have um : u ∈ s.1.2.2 := shape.nodes.symm.subset (List.mem_append_right _ hu)
  have within : ∀ recipe, u.1 = .inr recipe → recipe.Within s.1.1.length := fun recipe hr =>
    shape.wellFormed.recipes u um recipe hr
  have pw := portWords_rename (digonRename M stem fringe d b) s.1
    (T.tag2WriteDigon M hostIn root stem fringe d b s.1) u fun p hp => (words u hu p hp).2
  refine ⟨?_,?_,?_,oldPorts_of_portWords T.oldLetters u _ _ _ pw (shape.oldPorts u hu)⟩
  · rcases T.recordNode_of_extends ext within (shape.oldNodes u hu) with ⟨l,hl,e⟩ | ⟨recipe,e,labels,words'⟩
    · exact Or.inl ⟨l,hl,by simpa [renameNode] using e⟩
    · exact Or.inr ⟨recipe,by simpa [renameNode] using e,labels,words'⟩
  · intro hl
    have hl' : ∃ l, u.1 = .inl l := by simpa [renameNode] using hl
    obtain ⟨l,el⟩ := hl'
    rcases shape.oldNatural u hu ⟨l,el⟩ with nat | ⟨sh,l',hl',e'⟩
    swap
    · exact Or.inr ⟨sh,l',hl',e'⟩
    refine Or.inl ?_
    intro n h hp
    have := nat n h hp
    unfold nodeState at this ⊢
    have el' : (renameNode (digonRename M stem fringe d b) u).1 = .inl l := by simpa [renameNode] using el
    rw [el'] at ⊢; rw [el] at this
    simp only at this ⊢
    rw [pw]
    exact this
  · intro recipe hr
    have hr' : u.1 = .inr recipe := by simpa [renameNode] using hr
    rw [eP]
    exact ownerForm_append T _ _ recipe (within recipe hr') (shape.normalForm u hu recipe hr')

/-- **The empty word of the digon stays empty** (Lemma 14.9): the word at the address `e₀` of the
drawing before the move
is empty after the writer. -/
theorem tag2WriteDigon_emptyWord (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (rr : M.rot (M.rot (M.face d)) = M.face d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    (T.tag2WriteDigon M hostIn root stem fringe d b m).1.word m.1.length = [] := by
  obtain ⟨-,⟨X,St⟩,-⟩ := T.digonPrepare_state M m hostIn legs physical old root stem fringe W d bl rr b hb mates
  obtain ⟨-,X',St'⟩ := T.sweepT_spec (M.shore (M.face d)) b m.1.length mates (tag1Interval M hostIn fringe d b).length
    8 (tag1Interval M hostIn fringe d b) _ _ _ _ _ _ X le_rfl St
  obtain ⟨more,e⟩ := ((T.closeDigon_value _ _ _ _ _ _ b m.1.length (8 + 2 * (tag1Interval M hostIn fringe d b).length)
    X' St' mates T.q_nonzero).2.2 allOneRoute T.allOneRoute_physicalOne).1
  have e' : (T.tag2WriteDigon M hostIn root stem fringe d b m).1 = _ := e
  rw [e',WordProgram.word_append _ _ St'.core.empty.2]
  exact St'.core.empty.1

/-- **The history of the state after the digon** (for Lemma 14.13): the events of the writer replay its old
ribbons from the record of the state, which is empty on the names above the fresh base. -/
theorem tag2StateDigon_history (entrance : MacroState) (M : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (shape : Shape T entrance M s hostIn legs [] physical old)
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (rr : M.rot (M.rot (M.face d)) = M.face d) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    ∃ Wh : ℕ → Word, (∀ e ∈ entrance.1.2.1.map Prod.fst, Wh e = entranceWords entrance e) ∧
      (T.tag2StateDigon M hostIn root stem fringe d s).StartsOf Wh ∧
      (T.tag2StateDigon M hostIn root stem fringe d s).ReplaysOld T.oldLetters
        (replayRecord (entranceLabel Wh) (T.tag2StateDigon M hostIn root stem fringe d s).wiring) := by
  obtain ⟨Wh,agree,hstarts,hist,empty⟩ := shape.history_starts
  refine ⟨Wh,agree,hstarts.of_strands (by unfold tag2StateDigon; rw [MacroState.afterMove_strands]),?_⟩
  have F := T.tag2WriteDigon_facts M s.1 hostIn legs physical old root stem fringe W d bl rr s.freshBase
    (fun _ hx => s.drawingName_lt_freshBase hx) mates
  have r := (F.replays _ hist fun x ⟨k,j,e⟩ => by rw [e]; exact empty _ (sweepName_ge _ k j)).1
  have d1 : (T.tag2StateDigon M hostIn root stem fringe d s).1 =
      T.tag2WriteDigon M hostIn root stem fringe d s.freshBase s.1 := by
    simp only [tag2StateDigon,MacroState.afterMove]
  have dw : (T.tag2StateDigon M hostIn root stem fringe d s).wiring =
      s.wiring ++ T.tag2EventsDigon M hostIn root stem fringe d s.freshBase s.1 := by
    simp only [tag2StateDigon,MacroState.afterMove,MacroState.wiring]
  unfold MacroState.ReplaysOld
  rw [dw,d1,replayRecord_append]
  exact r

/-- **The record clauses after the digon** (for Lemma 14.13): the record well formed, the strand starts
named by the record, the entrance names kept. -/
theorem tag2StateDigon_recordAll (entrance : MacroState) (M : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (shape : Shape T entrance M s hostIn legs [] physical old)
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (rr : M.rot (M.rot (M.face d)) = M.face d) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    WiringWellFormed (T.tag2StateDigon M hostIn root stem fringe d s).wiring ∧
      (∀ st ∈ (T.tag2StateDigon M hostIn root stem fringe d s).strands,
        st.1 ∈ recordNames (T.tag2StateDigon M hostIn root stem fringe d s).wiring) ∧
      ∀ e ∈ entrance.1.2.1.map Prod.fst, e ∈ recordNames (T.tag2StateDigon M hostIn root stem fringe d s).wiring := by
  have hb : ∀ x ∈ s.1.2.1.map Prod.fst, x < s.freshBase := fun _ hx => s.drawingName_lt_freshBase hx
  obtain ⟨-,⟨X,St⟩,-⟩ := T.digonPrepare_state M s.1 hostIn legs physical old root stem fringe W d bl rr s.freshBase hb
    mates
  obtain ⟨-,inB,-⟩ := blackDigon_darts T s.1 hostIn legs physical old root stem fringe W d bl rr
  have dB := inB d List.mem_cons_self
  have newWF := T.wiringWellFormed_tag2EventsDigon M hostIn root stem fringe d s.freshBase s.1 mates
    (fun x hx => by
      obtain ⟨f,hf,hx⟩ := List.mem_flatMap.mp hx
      exact hb x (W.fringe_names dB x (List.mem_flatMap.mpr ⟨f,hf,leafOld_mem_ribbons f x hx⟩)))
    ((List.nodup_flatMap.mp W.leafOlds).1 d dB) X St
  obtain ⟨wiring,names⟩ := T.tag2StateDigon_record M hostIn root stem fringe d s shape.wiring newWF
  have hstr : (T.tag2StateDigon M hostIn root stem fringe d s).strands = s.strands := by
    unfold tag2StateDigon
    rw [MacroState.afterMove_strands]
  exact ⟨wiring,startsNamed_of_record shape.strands hstr names,fun e he => names e (shape.entranceNames e he)⟩

/-- **The state after the digon writes the empty live map with its detached COPY nodes** (for
Lemma 14.13): on a written state at a black leaf petal whose hub has degree two, when the vertex
cut at the leaf leaves no dart, the state after the move has the shape of the empty live map, with the detached COPY
nodes `detachedDigon`, the nodes of the grafted decoders `graftsDigon` as physical nodes, and its non-physical nodes as
old nodes. -/
theorem tag2StateDigon_shape (entrance : MacroState) (M M' : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (shape : Shape T entrance M s hostIn legs [] physical old)
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (rr : M.rot (M.rot (M.face d)) = M.face d)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    (empty : M'.count = 0) :
    Shape T entrance M' (T.tag2StateDigon M hostIn root stem fringe d s) (fun _ => 0) (fun _ => [])
      (detachedDigon M hostIn root stem fringe d s.freshBase)
      ((graftsDigon M hostIn root stem fringe d s.freshBase).flatMap (GraftedDecoder.nodes T))
      (T.nonPhys (T.tag2WriteDigon M hostIn root stem fringe d s.freshBase s.1).2.2) := by
  have hb : ∀ x ∈ s.1.2.1.map Prod.fst, x < s.freshBase := fun _ hx => s.drawingName_lt_freshBase hx
  have oldNP : ∀ v ∈ old, T.physNode v = false := fun v hv => T.physNode_of_recordNode (shape.oldNodes v hv)
  have F := T.tag2WriteDigon_facts M s.1 hostIn legs physical old root stem fringe W d bl rr s.freshBase hb
    T.matesOn_old
  have W' := T.tag2WriteDigon_written M M' s.1 hostIn legs physical old root stem fringe W d bl rr s.freshBase hb
    T.matesOn_old oldNP step empty
  obtain ⟨wiring,strands,entranceNames⟩ :=
    T.tag2StateDigon_recordAll entrance M s hostIn legs physical old root stem fringe shape W d bl rr T.matesOn_old
  have typed : TypedStep T allOneRoute s.1 (T.tag2WriteDigon M hostIn root stem fringe d s.freshBase s.1) :=
    (T.tag2WriteDigon_value M s.1 hostIn legs physical old root stem fringe W d bl rr s.freshBase hb
      T.matesOn_old).2.2 allOneRoute T.allOneRoute_physicalOne
  have bd : M'.blackDarts = [] := by simp [LiveMap.blackDarts,LiveMap.darts,empty]
  obtain ⟨-,-,more,eP,ok⟩ := F.old
  have dn : (T.tag2StateDigon M hostIn root stem fringe d s).nesting =
      (T.tag2WriteDigon M hostIn root stem fringe d s.freshBase s.1).nestingOf := by
    simp only [tag2StateDigon,MacroState.afterMove,MacroState.nesting]
  have dp : (T.tag2StateDigon M hostIn root stem fringe d s).probes = s.probes := by
    simp only [tag2StateDigon,MacroState.afterMove,MacroState.probes]
  exact Shape.of_writtenGrafts T entrance M M' s (T.tag2StateDigon M hostIn root stem fringe d s) shape W' dn dp typed
    (T.tag2WriteDigon_emptyWord M s.1 hostIn legs physical old root stem fringe W d bl rr s.freshBase hb
      T.matesOn_old)
    (F.planar shape.plane.planar) (F.based shape.oldBased)
    (T.tag2WriteDigon_oldClauses entrance M s hostIn legs physical old root stem fringe shape W d bl rr s.freshBase hb
      T.matesOn_old)
    (fun w hw a ha => by
      have ha' : a ∈ (s.1.1 ++ more).word w := by rw [← eP]; exact ha
      exact word_append_letters s.1.1 more T.LetterOK ok w hw a ha')
    (F.opposite shape.opposite) wiring strands entranceNames
    (T.tag2StateDigon_history entrance M s hostIn legs physical old root stem fringe shape W d bl rr T.matesOn_old)
    ⟨fun _ => 0,fun h => absurd empty h,fun _ _ _ _ _ _ => ⟨0,rfl⟩,
      fun i hi => by rw [bd] at hi; exact absurd hi List.not_mem_nil,
      fun i hi => by rw [bd] at hi; exact absurd hi List.not_mem_nil,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => ⟨0,rfl⟩⟩

end ReplayTable

end SymPlGH.Record.Direct
