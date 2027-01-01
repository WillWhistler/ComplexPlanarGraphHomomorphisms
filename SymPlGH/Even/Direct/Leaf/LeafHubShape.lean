module

public import SymPlGH.Even.Direct.Leaf.LeafHubCloseFacts
public import SymPlGH.Even.Direct.Leaf.LeafDigonShape

/-!
# The state after the black leaf petal writes the live map after the cut

See Section 14. When the hub of a black leaf petal has degree
at least three, the state after the move has the shape of the live map after the cut (`tag2StateHub_shape`), given the
written data of its drawing with the detached COPY node of the leaf and its face assignment: the old nodes renamed by
the merge of the chain on the stem of `d`, the grouping junctions reading old words (`tag2WriteHub_oldJunctions`,
`tag2WriteHub_oldClauses`), the empty word of the move (`tag2WriteHub_emptyWord`), the facts of the writer
(`tag2WriteHub_facts`), the record clauses and the history of the state (`tag2StateHub_recordAll`,
`tag2StateHub_history`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The writer of the black leaf petal extends the word program by the empty word first.** -/
theorem progExtends_tag2WriteHub_empty (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) :
    ProgExtends (m.extendWords [.empty]) (T.tag2WriteHub M hostIn legs root stem fringe d b m) := by
  have hP : ProgExtends (m.extendWords [.empty]) (T.tag2Prepare M hostIn legs root stem fringe d b m) := by
    unfold tag2Prepare
    dsimp only
    refine ProgExtends.trans ?_ (T.progExtends_sideBY _ _ _ _ _ _ _ _ _)
    refine ProgExtends.trans ?_ (T.progExtends_sideA _ _ _ _ _ _ _ _)
    refine ProgExtends.trans ?_ (T.progExtends_leafPrepare _ _ _ _ _ _ _)
    refine ProgExtends.trans ?_ (T.progExtends_passOpt _ _ _ _ _ _ _ _ _ _ _ _)
    refine ProgExtends.trans ?_ (progExtends_replaceRegion _ _ _ _ _)
    refine ProgExtends.trans ?_ (progExtends_replaceRegion _ _ _ _ _)
    exact ProgExtends.refl _
  unfold tag2WriteHub
  split_ifs
  · unfold tag2WriteBare
    dsimp only
    exact progExtends_mergeRegion ((hP.trans (T.progExtends_sweep2 _ _ _ _ _ _ _ _ _ _ _)).trans
      (T.progExtends_closeBare _ _ _ _ _ _ _ _ _)) _ _ _
  · unfold tag2Write
    dsimp only
    exact progExtends_mergeRegion ((hP.trans (T.progExtends_sweep2 _ _ _ _ _ _ _ _ _ _ _)).trans
      (T.progExtends_close2 _ _ _ _ _ _ _ _ _)) _ _ _

/-- **The empty word of the black leaf petal stays empty** (Lemma 14.9). -/
theorem tag2WriteHub_emptyWord (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) :
    (T.tag2WriteHub M hostIn legs root stem fringe d b m).1.word m.1.length = [] := by
  obtain ⟨more,e⟩ := T.progExtends_tag2WriteHub_empty M hostIn legs root stem fringe d b m
  have e' : (T.tag2WriteHub M hostIn legs root stem fringe d b m).1 = (m.1 ++ [WordNode.empty]) ++ more := e
  have lt : m.1.length < (m.1 ++ [WordNode.empty]).length := by simp
  rw [e',WordProgram.word_append _ _ lt]
  exact WordProgram.word_snoc_empty m.1

/-- **The old nodes after the black leaf petal are renamed by the merge of the chain on the stem of `d`, followed by
grouping junctions on old words** (Section 14): the renaming of the writer acts on the ports of the old
nodes, which read ribbons of old letters below the base, as that merge; the junctions it adds are those of the old steps
of the writer. -/
theorem tag2WriteHub_oldJunctions (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (oldNP : ∀ v ∈ old, T.physNode v = false)
    (oldPorts : ∀ v ∈ old, ∀ p ∈ v.2, ∀ a ∈ macroWord m p.1, a.1 ∈ T.oldLetters) :
    ∃ J : List MacroVertex, (T.nonPhys (T.tag2WriteHub M hostIn legs root stem fringe d b m).2.2).Perm
      (old.map (renameNode (mergeRename (chainPairs (passLinks (fringe d) (stem d) (sweepName b 0 0)
        (sweepName b 0 1) (sweepName b 0 2))))) ++ J) ∧
      ∀ v ∈ J, T.OldJunction m.1.length (T.tag2WriteHub M hostIn legs root stem fringe d b m) v := by
  obtain ⟨-,inB,-⟩ := blackLeaf_darts T m hostIn legs physical old root stem fringe W d bl hub
  have dB := inB d (by simp)
  have eB := inB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have col := W.coloured
  have hostIn' := hostInWord_of T M m hostIn fringe col W.paths W.hostWord W.hostOutWord
  have decD : ∀ f ∈ fringe d, f.decoder ∈ T.decoders f.shore := fun f hf => (W.leaves d dB f hf).1
  have decE : ∀ f ∈ fringe (M.face d), f.decoder ∈ T.decoders f.shore := fun f hf => (W.leaves _ eB f hf).1
  set La := passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) with hLa
  obtain ⟨below,hostApart⟩ := T.tag2_chainPairs_facts M m hostIn legs physical old root stem fringe W d bl hub b hb
  have pm := T.nonPhys_written W oldNP
  have congrNode : ∀ (σ σ' : ℕ → ℕ) (v : MacroVertex), (∀ p ∈ v.2, σ p.1 = σ' p.1) →
      renameNode σ v = renameNode σ' v := fun σ σ' v h => by
    simp only [renameNode]
    congr 1
    exact List.map_congr_left fun p hp => by rw [h p hp]
  have portB : ∀ u ∈ T.nonPhys m.2.2, ∀ p ∈ u.2, p.1 < b ∧ p.1 ≠ hostIn (M.face d) := by
    intro u hu p hp
    have hu' : u ∈ old := pm.subset hu
    have um : u ∈ m.2.2 := (List.mem_filter.mp hu).1
    refine ⟨hb _ (W.wf.ports u um p hp),fun e => T.physicalLetters.2.2 (oldPorts u hu' p hp (T.L.host,false) ?_)⟩
    rw [e,hostIn' _ eB]; exact List.mem_singleton_self _
  obtain ⟨σ',⟨J',eJ',hJ'⟩,-⟩ :=
    (T.tag2WriteHub_facts M m hostIn legs physical old root stem fringe W d bl hub b hb mates).old
  have finish : ∀ ρ : ℕ → ℕ, (∀ x, x < b → x ≠ hostIn (M.face d) → ρ x = mergeRename (chainPairs La) x) →
      T.AddsJunctions m.1.length ρ m (T.tag2WriteHub M hostIn legs root stem fringe d b m) →
      ∃ J : List MacroVertex, (T.nonPhys (T.tag2WriteHub M hostIn legs root stem fringe d b m).2.2).Perm
        (old.map (renameNode (mergeRename (chainPairs La))) ++ J) ∧
        ∀ v ∈ J, T.OldJunction m.1.length (T.tag2WriteHub M hostIn legs root stem fringe d b m) v := by
    intro ρ fix hA
    obtain ⟨J,e,-⟩ := hA
    have eqJ : J = J' := List.append_inj_right (e.symm.trans eJ') (by simp)
    refine ⟨J,?_,fun v hv => hJ' v (eqJ ▸ hv)⟩
    have em : (T.nonPhys m.2.2).map (renameNode ρ) =
        (T.nonPhys m.2.2).map (renameNode (mergeRename (chainPairs La))) :=
      List.map_congr_left fun u hu => congrNode _ _ u fun p hp => fix p.1 (portB u hu p hp).1 (portB u hu p hp).2
    rw [e,em]
    exact (pm.map _).append_right J
  by_cases h : ∀ f ∈ tag1Interval M hostIn fringe d b, f.shore = M.shore (M.face d)
  · obtain ⟨ρ,fix,A⟩ := T.addsJunctions_tag2WriteBare M m hostIn legs root stem fringe d b decD decE below hostApart
    have eW : T.tag2WriteHub M hostIn legs root stem fringe d b m =
        T.tag2WriteBare M hostIn legs root stem fringe d b m :=
      by unfold tag2WriteHub; exact ite_eq_left_of_eq_true _ _ (eq_true h)
    exact finish ρ fix (by rw [eW]; exact A)
  · obtain ⟨ρ,fix,A⟩ := T.addsJunctions_tag2Write M m hostIn legs root stem fringe d b decD decE below
    have eW : T.tag2WriteHub M hostIn legs root stem fringe d b m = T.tag2Write M hostIn legs root stem fringe d b m :=
      by unfold tag2WriteHub; exact ite_eq_right_of_eq_false _ _ (eq_false h)
    exact finish ρ (fun x hx _ => fix x hx) (by rw [eW]; exact A)

/-- **The old clauses after the black leaf petal** (for Lemma 14.13): the non-physical nodes of the written
drawing are the old nodes renamed by the merge of the chain on the stem of `d`, each a node of the record of the written
drawing, natural when it is an old coupon, its owner recipe in normal form and its ports reading ribbons of old letters,
and grouping junctions on old words. -/
theorem tag2WriteHub_oldClauses (entrance : MacroState) (M : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (shape : Shape T entrance M s hostIn legs [] physical old)
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ s.1.2.1.map Prod.fst, x < b)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    ∃ O J : List MacroVertex, (T.nonPhys (T.tag2WriteHub M hostIn legs root stem fringe d b s.1).2.2).Perm (O ++ J) ∧
      (∀ v ∈ J, T.OldJunction s.1.1.length (T.tag2WriteHub M hostIn legs root stem fringe d b s.1) v) ∧
      ∀ v ∈ O, T.RecordNode (T.tag2WriteHub M hostIn legs root stem fringe d b s.1) v ∧
        ((∃ l, v.1 = .inl l) → T.NaturalNode (T.tag2WriteHub M hostIn legs root stem fringe d b s.1) v ∨
          T.VacuumNode v) ∧
        (∀ recipe, v.1 = .inr recipe → T.OwnerForm (T.tag2WriteHub M hostIn legs root stem fringe d b s.1).1 recipe) ∧
        ∀ p ∈ v.2, ∀ a ∈ macroWord (T.tag2WriteHub M hostIn legs root stem fringe d b s.1) p.1,
          a.1 ∈ T.oldLetters := by
  have oldNP : ∀ v ∈ old, T.physNode v = false := fun v hv => T.physNode_of_recordNode (shape.oldNodes v hv)
  obtain ⟨J,pJ,hJ⟩ := T.tag2WriteHub_oldJunctions M s.1 hostIn legs physical old root stem fringe W d bl hub b hb mates
    oldNP shape.oldPorts
  have words := T.tag2WriteHub_oldWord M s.1 hostIn legs physical old root stem fringe W d bl hub b hb mates
    (W.tag2_hry bl hub) T.q_nonzero oldNP shape.oldPorts
  obtain ⟨more,eP⟩ := T.progExtends_tag2WriteHub M hostIn legs root stem fringe d b s.1
  have ext : ∃ more : WordProgram, (T.tag2WriteHub M hostIn legs root stem fringe d b s.1).1 = s.1.1 ++ more :=
    ⟨more,eP⟩
  refine ⟨old.map (renameNode (mergeRename (chainPairs (passLinks (fringe d) (stem d) (sweepName b 0 0)
    (sweepName b 0 1) (sweepName b 0 2))))),J,pJ,hJ,fun v hv => ?_⟩
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
  have um : u ∈ s.1.2.2 := shape.nodes.symm.subset (List.mem_append_right _ hu)
  have within : ∀ recipe, u.1 = .inr recipe → recipe.Within s.1.1.length := fun recipe hr =>
    shape.wellFormed.recipes u um recipe hr
  have pw := portWords_rename (mergeRename (chainPairs (passLinks (fringe d) (stem d) (sweepName b 0 0)
    (sweepName b 0 1) (sweepName b 0 2)))) s.1 (T.tag2WriteHub M hostIn legs root stem fringe d b s.1) u
    fun p hp => (words u hu p hp).2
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
    have el' : (renameNode (mergeRename (chainPairs (passLinks (fringe d) (stem d) (sweepName b 0 0)
        (sweepName b 0 1) (sweepName b 0 2)))) u).1 = .inl l := by simpa [renameNode] using el
    rw [el'] at ⊢; rw [el] at this
    simp only at this ⊢
    rw [pw]
    exact this
  · intro recipe hr
    have hr' : u.1 = .inr recipe := by simpa [renameNode] using hr
    rw [eP]
    exact ownerForm_append T _ _ recipe (within recipe hr') (shape.normalForm u hu recipe hr')

/-- **The history of the state after the black leaf petal** (for Lemma 14.13): the events of the writer replay
its old ribbons from the record of the state, which is empty on the names above the fresh base. -/
theorem tag2StateHub_history (entrance : MacroState) (M : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (shape : Shape T entrance M s hostIn legs [] physical old)
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    ∃ Wh : ℕ → Word, (∀ e ∈ entrance.1.2.1.map Prod.fst, Wh e = entranceWords entrance e) ∧
      (T.tag2StateHub M hostIn legs root stem fringe d s).StartsOf Wh ∧
      (T.tag2StateHub M hostIn legs root stem fringe d s).ReplaysOld T.oldLetters
        (replayRecord (entranceLabel Wh) (T.tag2StateHub M hostIn legs root stem fringe d s).wiring) := by
  obtain ⟨Wh,agree,hstarts,hist,empty⟩ := shape.history_starts
  refine ⟨Wh,agree,hstarts.of_strands (by unfold tag2StateHub; rw [MacroState.afterMove_strands]),?_⟩
  have F := T.tag2WriteHub_facts M s.1 hostIn legs physical old root stem fringe W d bl hub s.freshBase
    (fun _ hx => s.drawingName_lt_freshBase hx) mates
  have r := (F.replays _ hist fun x ⟨k,j,e⟩ => by rw [e]; exact empty _ (sweepName_ge _ k j)).1
  have d1 : (T.tag2StateHub M hostIn legs root stem fringe d s).1 =
      T.tag2WriteHub M hostIn legs root stem fringe d s.freshBase s.1 := by
    simp only [tag2StateHub,MacroState.afterMove]
  have dw : (T.tag2StateHub M hostIn legs root stem fringe d s).wiring =
      s.wiring ++ T.tag2EventsHub M hostIn legs root stem fringe d s.freshBase s.1 := by
    simp only [tag2StateHub,MacroState.afterMove,MacroState.wiring]
  unfold MacroState.ReplaysOld
  rw [dw,d1,replayRecord_append]
  exact r

/-- **The record clauses after the black leaf petal** (for Lemma 14.13): the record well formed, the
strand starts named by the record, the entrance names kept. -/
theorem tag2StateHub_recordAll (entrance : MacroState) (M : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (shape : Shape T entrance M s hostIn legs [] physical old)
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    WiringWellFormed (T.tag2StateHub M hostIn legs root stem fringe d s).wiring ∧
      (∀ st ∈ (T.tag2StateHub M hostIn legs root stem fringe d s).strands,
        st.1 ∈ recordNames (T.tag2StateHub M hostIn legs root stem fringe d s).wiring) ∧
      ∀ e ∈ entrance.1.2.1.map Prod.fst,
        e ∈ recordNames (T.tag2StateHub M hostIn legs root stem fringe d s).wiring := by
  have hb : ∀ x ∈ s.1.2.1.map Prod.fst, x < s.freshBase := fun _ hx => s.drawingName_lt_freshBase hx
  obtain ⟨-,X,St⟩ := T.tag2Prepare_state M s.1 hostIn legs physical old root stem fringe W d bl hub s.freshBase hb
    mates (W.tag2_hry bl hub)
  obtain ⟨-,inB,-⟩ := blackLeaf_darts T s.1 hostIn legs physical old root stem fringe W d bl hub
  have dB := inB d (by simp)
  have newWF := T.wiringWellFormed_tag2EventsHub M hostIn legs root stem fringe d s.freshBase s.1 mates
    (fun j hj y hy => hb y (W.stemNames (inB j (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hj ⊢
      tauto)) y (List.mem_append_right _ hy)))
    (fun x hx => by
      obtain ⟨f,hf,hx⟩ := List.mem_flatMap.mp hx
      exact hb x (W.fringe_names dB x (List.mem_flatMap.mpr ⟨f,hf,leafOld_mem_ribbons f x hx⟩)))
    ((List.nodup_flatMap.mp W.leafOlds).1 d dB) X St
  obtain ⟨wiring,names⟩ := T.tag2StateHub_record M hostIn legs root stem fringe d s shape.wiring newWF
  have hstr : (T.tag2StateHub M hostIn legs root stem fringe d s).strands = s.strands := by
    unfold tag2StateHub
    rw [MacroState.afterMove_strands]
  exact ⟨wiring,startsNamed_of_record shape.strands hstr names,fun e he => names e (shape.entranceNames e he)⟩

/-- **The state after the black leaf petal writes the live map after the cut** (for Lemma 14.13), the
hub of degree at least three, given the written data of its drawing with detached COPY nodes and grafted decoders at
the live map after the cut, and its face assignment there. -/
theorem tag2StateHub_shape (entrance : MacroState) (M M' : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (shape : Shape T entrance M s hostIn legs [] physical old)
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d)
    {hostIn' : ℕ → ℕ} {legs' : ℕ → List ℕ} {detached' : List (List ℕ)} {grafts' : List GraftedDecoder}
    {physical' : List MacroVertex} {root' : ℕ → ℕ} {stem' : ℕ → List StripLink} {fringe' : ℕ → List FringeLeaf}
    (W' : WrittenGrafts T M' (T.tag2WriteHub M hostIn legs root stem fringe d s.freshBase s.1) hostIn' legs' detached'
      grafts' physical' (T.nonPhys (T.tag2WriteHub M hostIn legs root stem fringe d s.freshBase s.1).2.2) root' stem'
      fringe')
    (faces : ∃ ribbonFace : ℕ → ℕ, StemFaces T M' (T.tag2WriteHub M hostIn legs root stem fringe d s.freshBase s.1)
      (T.nonPhys (T.tag2WriteHub M hostIn legs root stem fringe d s.freshBase s.1).2.2) stem' fringe' ribbonFace ∧
      ∀ ls ∈ detached', ∀ g ∈ grafts', ∀ g' ∈ grafts', g.root ∈ ls → g'.root ∈ ls →
        ∀ e ∈ g.oldRibbons, ∀ e' ∈ g'.oldRibbons, M'.SameFace (ribbonFace e) (ribbonFace e')) :
    Shape T entrance M' (T.tag2StateHub M hostIn legs root stem fringe d s) hostIn' legs' detached' physical'
      (T.nonPhys (T.tag2WriteHub M hostIn legs root stem fringe d s.freshBase s.1).2.2) := by
  have hb : ∀ x ∈ s.1.2.1.map Prod.fst, x < s.freshBase := fun _ hx => s.drawingName_lt_freshBase hx
  have F := T.tag2WriteHub_facts M s.1 hostIn legs physical old root stem fringe W d bl hub s.freshBase hb
    T.matesOn_old
  obtain ⟨wiring,strands,entranceNames⟩ :=
    T.tag2StateHub_recordAll entrance M s hostIn legs physical old root stem fringe shape W d bl hub T.matesOn_old
  have typed : TypedStep T allOneRoute s.1 (T.tag2WriteHub M hostIn legs root stem fringe d s.freshBase s.1) :=
    (T.tag2WriteHub_value M s.1 hostIn legs physical old root stem fringe W d bl hub s.freshBase hb T.matesOn_old
      (W.tag2_hry bl hub) T.q_nonzero).2.2 allOneRoute T.allOneRoute_physicalOne
  obtain ⟨-,-,more,eP,ok⟩ := F.old
  have dn : (T.tag2StateHub M hostIn legs root stem fringe d s).nesting =
      (T.tag2WriteHub M hostIn legs root stem fringe d s.freshBase s.1).nestingOf := by
    simp only [tag2StateHub,MacroState.afterMove,MacroState.nesting]
  have dp : (T.tag2StateHub M hostIn legs root stem fringe d s).probes = s.probes := by
    simp only [tag2StateHub,MacroState.afterMove,MacroState.probes]
  obtain ⟨rf,F',fg⟩ := faces
  exact Shape.of_writtenGrafts T entrance M M' s (T.tag2StateHub M hostIn legs root stem fringe d s) shape W' dn dp
    typed (T.tag2WriteHub_emptyWord M hostIn legs root stem fringe d s.freshBase s.1)
    (F.planar shape.plane.planar) (F.based shape.oldBased)
    (T.tag2WriteHub_oldClauses entrance M s hostIn legs physical old root stem fringe shape W d bl hub s.freshBase hb
      T.matesOn_old)
    (fun w hw a ha => by
      have ha' : a ∈ (s.1.1 ++ more).word w := by rw [← eP]; exact ha
      exact word_append_letters s.1.1 more T.LetterOK ok w hw a ha')
    (F.opposite shape.opposite) wiring strands entranceNames
    (T.tag2StateHub_history entrance M s hostIn legs physical old root stem fringe shape W d bl hub T.matesOn_old)
    ⟨rf,F'.darts,F'.olds,F'.leaves,F'.stems,fg⟩

end ReplayTable

end SymPlGH.Record.Direct
