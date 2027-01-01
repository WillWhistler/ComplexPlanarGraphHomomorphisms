module

public import SymPlGH.Even.Direct.Leaf.LeafWrittenGrafts
public import SymPlGH.Even.Direct.WrittenLetters
public import SymPlGH.Even.Direct.RenamedPath
public import SymPlGH.Even.Direct.Bigon.BigonTag1Shape

/-!
# The shape of a written state with detached COPY nodes

See Section 14. A drawing with the data of `WrittenGrafts` reads the strand
letter of its shore at the corner leg of every black dart (`WrittenGrafts.legWord`), and every letter of its ribbons is
old or physical when its old nodes touch ribbons of old letters only (`WrittenGrafts.letters`): besides the ports of
`WrittenData.letters`, a detached COPY node reads the roots of its grafted decoders, and a grafted decoder its input,
the legs of its chain and the `Y` ribbons of its strips. The replay state of a move that writes the live map after
the cut with detached COPY nodes is a shape of that live map (`Shape.of_writtenGrafts`), given the planarity of its
drawing, the based words and the two ends of its old ribbons, its old nodes (old nodes of the record or grouping
junctions reading old words), the letters of the new words of its program, its record and history, and its face
assignment.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The corner leg of a black dart of a state with detached COPY nodes carries the strand letter of its shore. -/
theorem WrittenGrafts.legWord {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ}
    {detached : List (List ℕ)} {grafts : List GraftedDecoder} {physical old : List MacroVertex} {root : ℕ → ℕ}
    {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenGrafts T M m hostIn legs detached grafts physical old root stem fringe) {i : ℕ}
    (hi : i ∈ M.blackDarts) : macroWord m (legName (M.name i)) = [(T.L.strand (M.shore i),false)] := by
  rw [← W.ends i hi]
  exact (W.chains i hi).1 _ (linkEnd_mem _ _)

/-- **Every letter of a drawing that writes the live map with detached COPY nodes is old or physical** (Section 14) when
its old nodes touch ribbons of old letters only. -/
theorem WrittenGrafts.letters {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ}
    {detached : List (List ℕ)} {grafts : List GraftedDecoder} {physical old : List MacroVertex} {root : ℕ → ℕ}
    {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenGrafts T M m hostIn legs detached grafts physical old root stem fringe)
    (oldPorts : ∀ v ∈ old, ∀ p ∈ v.2, ∀ a ∈ macroWord m p.1, a.1 ∈ T.oldLetters) :
    ∀ e ∈ m.ribbonNames, ∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters ∨ T.L.IsPhysicalLetter a := by
  intro e he
  have hostIn' := hostInWord_of T M m hostIn fringe W.coloured W.paths W.hostWord W.hostOutWord
  obtain ⟨v,hv,hev⟩ : ∃ v ∈ m.2.2, e ∈ v.2.map Prod.fst := by
    have two := W.wf.twice e he
    have : e ∈ m.2.2.flatMap fun v => v.2.map Prod.fst := List.count_pos_iff.mp (by omega)
    obtain ⟨v,hv,h⟩ := List.mem_flatMap.mp this
    exact ⟨v,hv,h⟩
  have strandOK : ∀ (s : Bool) (x : ℕ), macroWord m x = [(T.L.strand s,false)] →
      ∀ a ∈ macroWord m x, a.1 ∈ T.oldLetters ∨ T.L.IsPhysicalLetter a := fun s _ hx =>
    T.letters_single (T.strand_isPhysical s) hx
  have hostOK : ∀ x, macroWord m x = [(T.L.host,false)] →
      ∀ a ∈ macroWord m x, a.1 ∈ T.oldLetters ∨ T.L.IsPhysicalLetter a := fun _ hx =>
    T.letters_single T.host_isPhysical hx
  have oldOK : ∀ x, (∀ a ∈ macroWord m x, a.1 ∈ T.oldLetters) →
      ∀ a ∈ macroWord m x, a.1 ∈ T.oldLetters ∨ T.L.IsPhysicalLetter a := fun _ hx a ha => Or.inl (hx a ha)
  have ysOK : ∀ (s : Bool) (prev : ℕ) (links : List StripLink),
      ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand s) prev links →
      ∀ x ∈ links.flatMap (fun l => [l.1,l.2.1]), ∀ a ∈ macroWord m x,
        a.1 ∈ T.oldLetters ∨ T.L.IsPhysicalLetter a := by
    intro s prev links cw x hx
    obtain ⟨l,hl,hxl⟩ := List.mem_flatMap.mp hx
    obtain ⟨w₁,w₂,-⟩ := cw.2 l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hxl
    rcases hxl with rfl | rfl
    · exact oldOK _ w₂
    · rw [w₁]; exact oldOK _ w₂
  have chainOK : ∀ (s : Bool) (prev : ℕ) (links : List StripLink),
      ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand s) prev links →
      ∀ x ∈ portList (linkNodes (T.strip s) prev links), ∀ a ∈ macroWord m x,
        a.1 ∈ T.oldLetters ∨ T.L.IsPhysicalLetter a := by
    intro s prev links cw x hx
    have hx' := (linkNodes_portList (T.strip s) prev links).subset hx
    rcases List.mem_append.mp hx' with h | h
    · exact strandOK s x (cw.1 x ((List.dropLast_sublist _).subset h))
    rcases List.mem_append.mp h with h | h
    · exact strandOK s x (cw.1 x ((List.tail_sublist _).subset h))
    · exact ysOK s prev links cw x h
  have leafOK : ∀ i ∈ M.blackDarts, ∀ f ∈ fringe i, ∀ x ∈ portList (FringeLeaf.nodes T f), ∀ a ∈ macroWord m x,
      a.1 ∈ T.oldLetters ∨ T.L.IsPhysicalLetter a := by
    intro i hi f hf x hx
    obtain ⟨-,-,cw,oldIn,-⟩ := W.leaves i hi f hf
    have hx' := (leafNodes_portList T f).subset hx
    simp only [List.mem_cons,List.mem_append] at hx'
    rcases hx' with rfl | rfl | h | h | h
    · exact hostOK _ (hostPath_hostIn_word (macroWord m) _ _ _ _ (W.paths i hi) (W.hostWord i hi)
        (W.hostOutWord i hi) f hf)
    · exact hostOK _ (W.hostOutWord i hi f hf)
    · exact strandOK _ x (cw.1 x h)
    · exact strandOK _ x (cw.1 x h)
    · simp only [leafOld,List.mem_cons] at h
      rcases h with rfl | h
      · exact oldOK _ oldIn
      · exact ysOK _ _ _ cw x h
  have graftOK : ∀ g ∈ grafts, ∀ x ∈ portList (g.nodes T), ∀ a ∈ macroWord m x,
      a.1 ∈ T.oldLetters ∨ T.L.IsPhysicalLetter a := by
    intro g hg x hx
    obtain ⟨-,cw,oldIn,-⟩ := W.graftWords g hg
    have e : portList (g.nodes T) = portList (linkNodes (T.strip g.shore) g.root g.links) ++
        [g.input,linkEnd g.root g.links] := by
      simp [GraftedDecoder.nodes,portList_append,portList,decoderNode]
    rw [e] at hx
    rcases List.mem_append.mp hx with h | h
    · exact chainOK _ _ _ cw x h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl
      · exact oldOK _ oldIn
      · exact strandOK _ _ (cw.1 _ (linkEnd_mem _ _))
  have hv' := W.nodes.subset hv
  rcases List.mem_append.mp hv' with h | hOld
  · rcases List.mem_append.mp h with h | hPhys
    · rcases List.mem_append.mp h with h | hDet
      · rcases List.mem_append.mp h with hC | hCp
        · -- a corner
          simp only [LiveMap.corners] at hC
          obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hC
          simp only [cornerNode,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hev
          rcases hev with rfl | rfl | rfl
          · exact strandOK _ _ (W.legWord T hi)
          · exact hostOK _ (hostIn' i hi)
          · exact hostOK _ (W.hostWord i hi)
        · -- a COPY node
          simp only [LiveMap.copies] at hCp
          obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hCp
          have hev' : e ∈ legs u := by rwa [ports_copyNode] at hev
          obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ((W.copyLegs u hu).subset hev')
          obtain ⟨jB,-⟩ := List.mem_filter.mp hj
          exact strandOK _ _ ((W.chains j jB).1 _ (head_mem_linkLegs _ _))
      · -- a detached COPY node: its legs are the roots of grafts
        obtain ⟨ls,hls,rfl⟩ := List.mem_map.mp hDet
        have hev' : e ∈ ls := by rwa [ports_copyNode] at hev
        obtain ⟨g,hg,rfl⟩ := List.mem_map.mp (W.roots.subset (List.mem_flatten.mpr ⟨ls,hls,hev'⟩))
        exact strandOK _ _ ((W.graftWords g hg).2.1.1 _ (head_mem_linkLegs _ _))
    · -- a physical node
      rcases List.mem_append.mp (W.phys.subset hPhys) with h | h
      · obtain ⟨i,hi,hvi⟩ := List.mem_flatMap.mp h
        rcases List.mem_append.mp hvi with hl | hf
        · exact chainOK _ _ _ (W.chains i hi) e (List.mem_flatMap.mpr ⟨v,hl,hev⟩)
        · obtain ⟨f,hf,hvf⟩ := List.mem_flatMap.mp hf
          exact leafOK i hi f hf e (List.mem_flatMap.mpr ⟨v,hvf,hev⟩)
      · obtain ⟨g,hg,hvg⟩ := List.mem_flatMap.mp h
        exact graftOK g hg e (List.mem_flatMap.mpr ⟨v,hvg,hev⟩)
  · -- an old node
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hev
    exact fun a ha => Or.inl (oldPorts v hOld p hp a ha)

namespace ReplayTable

/-- **A replay state that writes the live map with detached COPY nodes is a shape of it** (for
Lemma 14.13), given the planarity of its drawing, the based words of its old ribbons, its
non-physical nodes (old nodes of
the record, natural or vacua, in owner form and reading old letters, and grouping junctions on the new empty word
reading old words), the letters of the new words of its program, the two ends of its old ribbons, its record, its
history and its face assignment. -/
theorem Shape.of_writtenGrafts (entrance : MacroState) (M M' : LiveMap) (s st : MacroState) {hostIn : ℕ → ℕ}
    {legs : ℕ → List ℕ} {physical old : List MacroVertex} (shape : Shape T entrance M s hostIn legs [] physical old)
    {hostIn' : ℕ → ℕ} {legs' : ℕ → List ℕ} {detached' : List (List ℕ)} {grafts' : List GraftedDecoder}
    {physical' : List MacroVertex} {root' : ℕ → ℕ} {stem' : ℕ → List StripLink} {fringe' : ℕ → List FringeLeaf}
    (W' : WrittenGrafts T M' st.1 hostIn' legs' detached' grafts' physical' (T.nonPhys st.1.2.2) root' stem' fringe')
    (dn : st.nesting = st.1.nestingOf) (dp : st.probes = s.probes)
    (typed : TypedStep T allOneRoute s.1 st.1) (e₀word : st.1.1.word s.1.1.length = [])
    (planar : st.1.toMap.IsPlanar)
    (based : ∀ e ∈ st.1.ribbonNames, (∀ a ∈ macroWord st.1 e, a.1 ∈ T.oldLetters) →
      PathChain T.letterPath 1 (macroWord st.1 e))
    (oldC : ∃ O J : List MacroVertex, (T.nonPhys st.1.2.2).Perm (O ++ J) ∧
      (∀ v ∈ J, T.OldJunction s.1.1.length st.1 v) ∧
      ∀ v ∈ O, T.RecordNode st.1 v ∧ ((∃ l, v.1 = .inl l) → T.NaturalNode st.1 v ∨ T.VacuumNode v) ∧
        (∀ recipe, v.1 = .inr recipe → T.OwnerForm st.1.1 recipe) ∧
        ∀ p ∈ v.2, ∀ a ∈ macroWord st.1 p.1, a.1 ∈ T.oldLetters)
    (newLetters : ∀ w, s.1.1.length ≤ w → ∀ a ∈ st.1.1.word w,
      a.1 ∈ T.oldLetters ∨ a.1 = T.L.strandL ∨ a.1 = T.L.strandR ∨ a.1 = T.L.host)
    (opposite : OldOpposite T.oldLetters st.1)
    (wiring : WiringWellFormed st.wiring) (strands : ∀ x ∈ st.strands, x.1 ∈ recordNames st.wiring)
    (entranceNames : ∀ e ∈ entrance.1.2.1.map Prod.fst, e ∈ recordNames st.wiring)
    (history : ∃ Wh : ℕ → Word, (∀ e ∈ entrance.1.2.1.map Prod.fst, Wh e = entranceWords entrance e) ∧
      st.StartsOf Wh ∧ st.ReplaysOld T.oldLetters (replayRecord (entranceLabel Wh) st.wiring))
    (faces : ∃ ribbonFace : ℕ → ℕ,
      (M'.count ≠ 0 → ∀ e ∈ st.1.ribbonNames, (∃ a ∈ macroWord st.1 e, a.1 ∈ T.oldLetters) →
        ribbonFace e ∈ M'.darts ∧ M'.black (ribbonFace e) = false) ∧
      (∀ v ∈ T.nonPhys st.1.2.2, ∀ p ∈ v.2, ∀ p' ∈ v.2, M'.SameFace (ribbonFace p.1) (ribbonFace p'.1)) ∧
      (∀ i ∈ M'.blackDarts, ∀ f ∈ fringe' i, M'.SameFace (M'.pair i) (ribbonFace f.input) ∧
        ∀ link ∈ f.links, M'.SameFace (M'.pair i) (ribbonFace link.1) ∧ M'.SameFace (M'.pair i) (ribbonFace link.2.1)) ∧
      (∀ i ∈ M'.blackDarts, ∀ link ∈ stem' i, ∃ w ∈ M'.darts, M'.rot w = i ∧
        M'.SameFace (M'.pair i) (ribbonFace (if link.2.2.2 then link.2.1 else link.1)) ∧
          M'.SameFace w (ribbonFace (if link.2.2.2 then link.1 else link.2.1))) ∧
      (∀ ls ∈ detached', ∀ g ∈ grafts', ∀ g' ∈ grafts', g.root ∈ ls → g'.root ∈ ls →
        ∀ e ∈ g.oldRibbons, ∀ e' ∈ g'.oldRibbons, M'.SameFace (ribbonFace e) (ribbonFace e'))) :
    Shape T entrance M' st hostIn' legs' detached' physical' (T.nonPhys st.1.2.2) := by
  obtain ⟨O,J,pJ,hJ,oldC⟩ := oldC
  have cls : ∀ v ∈ T.nonPhys st.1.2.2, v ∈ O ∨ T.OldJunction s.1.1.length st.1 v := fun v hv =>
    (List.mem_append.mp (pJ.subset hv)).imp id (hJ v)
  have vIn : ∀ v ∈ T.nonPhys st.1.2.2, v ∈ st.1.2.2 := fun v hv => (List.mem_filter.mp hv).1
  have ext : ProgExtends s.1 st.1 := typed.1
  have oldPorts' : ∀ v ∈ T.nonPhys st.1.2.2, ∀ p ∈ v.2, ∀ a ∈ macroWord st.1 p.1, a.1 ∈ T.oldLetters := by
    intro v hv
    rcases cls v hv with ho | ⟨w,hrec,-,wold⟩
    · exact (oldC v ho).2.2.2
    · exact T.junction_oldPorts allOneRoute shape.wellFormed typed (vIn v hv) hrec le_rfl wold
  refine { wellFormed := W'.wf
           plane := by rw [dn]; exact Macro.isPlaneDrawing_nestingOf st.1 planar
           nodes := W'.nodes
           legWord := fun i hi => ?_
           hostWord := W'.hostWord
           oldNodes := ?_
           oldNatural := ?_
           normalForm := ?_
           letters := W'.letters T oldPorts'
           oldPorts := oldPorts'
           oldBased := based
           entranceNames := entranceNames
           probes := ?_
           probesWithin := fun p hp => by
             obtain ⟨more,e⟩ := ext
             rw [e,List.length_append]
             rw [dp] at hp
             exact Expr.Within.mono (Nat.le_add_right _ _) (shape.probesWithin p hp)
           wiring := wiring
           strands := strands
           opposite := opposite
           history := history
           physicalClause := ?_ }
  · rw [W'.legWord T hi]
    simp [LiveMap.letter,PhysicalLabels.strand]
  · intro v hv
    rcases cls v hv with ho | ⟨w,hrec,-,wold⟩
    · exact (oldC v ho).1
    · refine Or.inr ⟨junctionRecipe s.1.1.length w,hrec,by simp [junctionRecipe,Expr.labels],
        fun w' hw' a ha => Or.inl ?_⟩
      simp [junctionRecipe,Expr.addresses] at hw'
      rcases hw' with rfl | rfl
      · rw [e₀word] at ha; exact absurd ha List.not_mem_nil
      · exact wold a ha
  · intro v hv hl
    rcases cls v hv with ho | ⟨w,hrec,-,-⟩
    · exact (oldC v ho).2.1 hl
    · obtain ⟨l,el⟩ := hl
      rw [hrec] at el
      cases el
  · intro v hv recipe hr
    rcases cls v hv with ho | ⟨w,hrec,-,wold⟩
    · exact (oldC v ho).2.2.1 recipe hr
    · rw [hrec] at hr
      cases hr
      exact (T.junctionRecipe_normalForm st.1.1 _ _ e₀word wold).ownerForm
  · intro p hp
    rw [dp] at hp
    obtain ⟨labels,words⟩ := shape.probes p hp
    refine ⟨labels,fun w hw a ha => ?_⟩
    by_cases hlt : w < s.1.1.length
    · obtain ⟨more,e⟩ := ext
      have same : st.1.1.word w = s.1.1.word w := by rw [e]; exact WordProgram.word_append _ _ hlt
      have ha' : a ∈ s.1.1.word w := by rw [← same]; exact ha
      exact words w hw a ha'
    · exact newLetters w (by omega) a ha
  · obtain ⟨rf,f₁,f₂,f₃,f₄,f₅⟩ := faces
    refine ⟨root',stem',fringe',fun k => (fringe' k).map HostItem.leaf,grafts',rf,
      { ends := W'.ends
        copyLegs := W'.copyLegs
        copy_rot := W'.copy_rot
        leafItems := fun i _ => filterMap_leaf_map_leaf _
        paths := fun i hi => (hostPathI_map_leaf _ _ _).mpr (W'.paths i hi)
        passClosed := by
          simp only [filterMap_opens_map_leaf,filterMap_closes_map_leaf,flatMap_fun_nil]; exact List.Perm.refl _
        passFaces := fun i _ j _ g hg => by simp only [filterMap_opens_map_leaf] at hg; exact absurd hg List.not_mem_nil
        passWords := fun i _ g hg => by simp only [filterMap_opens_map_leaf] at hg; exact absurd hg List.not_mem_nil
        roots := W'.roots
        phys := ?_
        graftWords := W'.graftWords
        graftShores := W'.graftShores
        graftLegs := W'.graftLegs
        chains := W'.chains
        leaves := W'.leaves
        stemOld := W'.stemOld
        stemYs := W'.stemYs
        stemsApart := W'.stemsApart
        leafOlds := W'.leafOlds
        hostOutWord := W'.hostOutWord
        faceDarts := f₁
        faceOld := f₂
        faceLeaves := f₃
        faceStems := f₄
        faceGrafts := f₅ }⟩
    simp only [filterMap_opens_map_leaf,flatMap_fun_nil,List.map_nil,List.append_nil]
    exact W'.phys

end ReplayTable

end SymPlGH.Record.Direct
