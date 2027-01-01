module

public import SymPlGH.Even.Direct.RetireProbes
public import SymPlGH.Even.Direct.Bigon.BigonOldShape
public import SymPlGH.Even.Direct.IslandLabels

/-!
# The state after the retirement of a root tree writes the live map

See Lemma 14.23 (the state of the reduction) and Lemmas 14.22 and 14.37. The physical clause of the
state (`PhysicalData`) has the grafts at one
detached COPY node of one shore, the leg ribbons of all grafts distinct, the input word of every grafted decoder based
at the source one, and the old ribbons of the grafts at one detached COPY node in one face. A root tree in the drawing
at a detached COPY node consists of the grafts of the state at its legs (`PhysicalData.tree_grafts`): a chain is
determined by its first leg (`ReplayTable.graft_unique`). The retirement of such a tree keeps the stems, the host
paths with their fringe leaves and host passages, and the other grafts (`ReplayTable.retireState_shape`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-! ## The tree at a detached COPY node -/

/-- The nodes of a member of a list of node lists lie in their concatenation. -/
theorem subperm_flatMap_of_mem {α β : Type} [DecidableEq β] (f : α → List β) {a : α} :
    ∀ {l : List α}, a ∈ l → (f a).Subperm (l.flatMap f)
  | b :: l, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact (List.sublist_append_left _ _).subperm
      · exact (subperm_flatMap_of_mem f h).trans (List.sublist_append_right _ _).subperm

/-- **A root tree in the drawing at a detached COPY node consists of the grafts of the state at its legs**
(Lemmas 14.22 and 14.23): every graft of the tree and the graft of the clause at its leg have one chain, one decoder,
one input and the same nodes; and the grafts of the clause at the legs of the tree have the legs of the tree as roots
and the nodes of the grafts of the tree. -/
theorem PhysicalData.tree_grafts {M : LiveMap} {m : MacroState} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ}
    {detached : List (List ℕ)} {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink}
    {fringe : ℕ → List FringeLeaf} {items : ℕ → List HostItem} {grafts : List GraftedDecoder} {ribbonFace : ℕ → ℕ}
    {T : ReplayTable K}
    (D : PhysicalData T M m hostIn legs detached physical old root stem fringe items grafts ribbonFace)
    (wf : m.1.WellFormed)
    (nodes : m.1.2.2.Perm (M.corners T.L hostIn ++ M.copies T.L legs ++ detached.map (copyNode T.L) ++ physical ++ old))
    {t : RootTree} (tLegs : t.legs ∈ detached) (good : t.Good T (macroWord m.1)) (sub : (t.nodes T).Subperm m.1.2.2) :
    (∀ g ∈ t.grafts, ∃ g' ∈ grafts, g'.root = g.root ∧ g'.links = g.links ∧ g'.input = g.input) ∧
      ((grafts.filter fun g => decide (g.root ∈ t.legs)).map GraftedDecoder.root).Perm t.legs ∧
      ((grafts.filter fun g => decide (g.root ∈ t.legs)).flatMap (GraftedDecoder.nodes T)).Perm
        (t.grafts.flatMap (GraftedDecoder.nodes T)) := by
  have twice : ∀ x ∈ portList m.1.2.2, (portList m.1.2.2).count x = 2 := by
    intro x hx
    obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp hx
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
    exact wf.twice _ (wf.ports v hv p hp')
  set u := copyNode T.L t.legs with hu
  have uIn : u ∈ detached.map (copyNode T.L) := List.mem_map_of_mem tLegs
  -- the nodes of the detached COPY nodes and of the physical nodes, together
  have DP : (detached.map (copyNode T.L) ++ physical).Subperm m.1.2.2 := by
    refine List.Subperm.trans ?_ nodes.symm.subperm
    have : (detached.map (copyNode T.L) ++ physical).Sublist
        (M.corners T.L hostIn ++ M.copies T.L legs ++ detached.map (copyNode T.L) ++ physical ++ old) := by
      simp only [List.append_assoc]
      exact ((List.Sublist.append_left (List.sublist_append_left _ _) _).trans (List.sublist_append_right _ _)).trans
        (List.sublist_append_right _ _)
    exact this.subperm
  have physSub : ∀ L : List MacroVertex, L.Subperm physical → (u :: L).Subperm m.1.2.2 := by
    intro L hL
    refine List.Subperm.trans ?_ DP
    rw [show u :: L = [u] ++ L from rfl]
    exact List.Subperm.append (List.singleton_subperm_iff.mpr uIn) hL
  have graftSub : ∀ g ∈ grafts, (u :: GraftedDecoder.nodes T g).Subperm m.1.2.2 := by
    intro g hg
    refine physSub _ ((subperm_flatMap_of_mem _ hg).trans ?_)
    refine List.Subperm.trans ?_ D.phys.symm.subperm
    exact ((List.sublist_append_right _ _).trans (List.sublist_append_left _ _)).subperm
  have treeSub : ∀ g ∈ t.grafts, (u :: GraftedDecoder.nodes T g).Subperm m.1.2.2 := by
    intro g hg
    refine List.Subperm.trans ?_ sub
    exact (List.subperm_cons u).mpr (subperm_flatMap_of_mem _ hg)
  have legsIn : ∀ g ∈ t.grafts, g.root ∈ u.2.map Prod.fst := by
    intro g hg
    rw [hu,ports_copyNode,← good.roots]
    exact List.mem_map_of_mem hg
  have legNd : ∀ g ∈ t.grafts, (linkLegs g.root g.links).Nodup := fun g hg =>
    (List.nodup_flatMap.mp good.legsDistinct).1 g hg
  have decT : ∀ g ∈ t.grafts, g.decoder ∈ T.decoders g.shore := fun g hg =>
    (good.shores g hg).symm ▸ good.decoders g hg
  -- the graft of the clause at a leg of the tree
  have atLeg : ∀ g ∈ t.grafts, ∃ g' ∈ grafts, g'.root = g.root := by
    intro g hg
    have hr : g.root ∈ detached.flatten := List.mem_flatten.mpr ⟨t.legs,tLegs,by
      rw [← good.roots]; exact List.mem_map_of_mem hg⟩
    exact List.mem_map.mp (D.roots.subset hr)
  have same : ∀ g ∈ t.grafts, ∀ g' ∈ grafts, g'.root = g.root →
      g'.links = g.links ∧ g'.decoder = g.decoder ∧ g'.input = g.input ∧
        GraftedDecoder.nodes T g' = GraftedDecoder.nodes T g := fun g hg g' hg' hr =>
    T.graft_unique twice g g' (treeSub g hg) (graftSub g' hg') hr (legsIn g hg) (legNd g hg) (decT g hg)
      (D.graftWords g' hg').1
  refine ⟨fun g hg => ?_,?_⟩
  · obtain ⟨g',hg',hr⟩ := atLeg g hg
    obtain ⟨hl,-,hin,-⟩ := same g hg g' hg' hr
    exact ⟨g',hg',hr,hl,hin⟩
  · set Gin := grafts.filter fun g => decide (g.root ∈ t.legs) with hGin
    have ndRoots : (Gin.map GraftedDecoder.root).Nodup := by
      refine List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) ?_
      exact D.graftLegs.sublist (roots_sublist grafts)
    have ndT : (t.grafts.map GraftedDecoder.root).Nodup := by
      rw [good.roots]
      exact good.inner_nodup.sublist (List.sublist_append_left _ _)
    let pr : GraftedDecoder → ℕ × List MacroVertex := fun g => (g.root,GraftedDecoder.nodes T g)
    have nd₁ : (Gin.map pr).Nodup := by
      refine List.Nodup.of_map Prod.fst ?_
      rw [List.map_map]
      exact ndRoots
    have nd₂ : (t.grafts.map pr).Nodup := by
      refine List.Nodup.of_map Prod.fst ?_
      rw [List.map_map]
      exact ndT
    have perm : (Gin.map pr).Perm (t.grafts.map pr) := by
      refine (List.perm_ext_iff_of_nodup nd₁ nd₂).mpr fun x => ⟨fun hx => ?_,fun hx => ?_⟩
      · obtain ⟨g',hg',rfl⟩ := List.mem_map.mp hx
        obtain ⟨hg'G,hl⟩ := List.mem_filter.mp hg'
        rw [decide_eq_true_eq,← good.roots] at hl
        obtain ⟨g,hg,hr⟩ := List.mem_map.mp hl
        obtain ⟨-,-,-,hn⟩ := same g hg g' hg'G hr.symm
        refine List.mem_map.mpr ⟨g,hg,?_⟩
        simp only [pr,hr,hn]
      · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hx
        obtain ⟨g',hg',hr⟩ := atLeg g hg
        obtain ⟨-,-,-,hn⟩ := same g hg g' hg' hr
        refine List.mem_map.mpr ⟨g',List.mem_filter.mpr ⟨hg',?_⟩,?_⟩
        · rw [decide_eq_true_eq,hr,← good.roots]
          exact List.mem_map_of_mem hg
        · simp only [pr,hr,hn]
    refine ⟨?_,?_⟩
    · have := perm.map Prod.fst
      simp only [List.map_map] at this
      rw [← good.roots]
      exact this
    · have := perm.flatMap_right Prod.snd
      simp only [List.flatMap_map] at this
      exact this


/-- The leg ribbons and the `Y` ribbons of a chain are ports of its strips, or its last leg ribbon. -/
theorem chain_ports_cover (label : ℕ) :
    ∀ (links : List StripLink) (r : ℕ), ∀ e ∈ linkLegs r links ++ chainYs links,
      e ∈ portList (linkNodes label r links) ∨ e = linkEnd r links
  | [], r => by
      intro e he
      simp only [linkLegs,chainYs,List.flatMap_nil,List.append_nil,List.mem_singleton] at he
      exact Or.inr he
  | (y₁,y₂,nx,fr) :: rest, r => by
      intro e he
      have ih := chain_ports_cover label rest nx
      simp only [linkLegs,chainYs,List.flatMap_cons,List.cons_append,List.mem_cons,List.mem_append] at he
      have head : ∀ x, x = r ∨ x = y₁ ∨ x = nx ∨ x = y₂ → x ∈ portList (linkNodes label r ((y₁,y₂,nx,fr) :: rest)) := by
        intro x hx
        cases fr <;> rcases hx with rfl | rfl | rfl | rfl <;> simp [linkNodes,portList,stripNode]
      have tail : ∀ x ∈ portList (linkNodes label nx rest),
          x ∈ portList (linkNodes label r ((y₁,y₂,nx,fr) :: rest)) := by
        intro x hx
        simp only [linkNodes,portList_cons,List.mem_append]
        exact Or.inr hx
      simp only [linkEnd]
      rcases he with rfl | he | he
      · exact Or.inl (head _ (Or.inl rfl))
      · rcases ih e (List.mem_append_left _ he) with h | h
        · exact Or.inl (tail e h)
        · exact Or.inr h
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with he | he | he
        · exact Or.inl (head _ (Or.inr (Or.inl he)))
        · exact Or.inl (head _ (Or.inr (Or.inr (Or.inr he))))
        · rcases ih e (List.mem_append_right _ (by simpa [chainYs] using he)) with h | h
          · exact Or.inl (tail e h)
          · exact Or.inr h



/-- The words of a chain read only its leg ribbons and its `Y` ribbons. -/
theorem ChainWords.of_words {word word' : ℕ → Word} {oldLetters : List ℕ} {letterPath : ℕ → ℕ × ℕ} {x r : ℕ}
    {links : List StripLink} (h : ∀ e ∈ linkLegs r links ++ chainYs links, word' e = word e)
    (cw : ChainWords word oldLetters letterPath x r links) : ChainWords word' oldLetters letterPath x r links := by
  obtain ⟨hl,hy⟩ := cw
  have hy₁ : ∀ link ∈ links, word' link.1 = word link.1 := fun link hk =>
    h _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨link,hk,List.mem_cons_self⟩))
  have hy₂ : ∀ link ∈ links, word' link.2.1 = word link.2.1 := fun link hk =>
    h _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨link,hk,List.mem_cons_of_mem _ List.mem_cons_self⟩))
  refine ⟨fun e he => (h e (List.mem_append_left _ he)).trans (hl e he),fun link hk => ?_⟩
  obtain ⟨same,old,based⟩ := hy link hk
  rw [hy₁ link hk,hy₂ link hk]
  exact ⟨same,old,based⟩

/-! ## The state after the retirement -/

section Retirement

variable {T}

/-- **The state after the retirement of a root tree writes the live map** (Lemmas 14.22, 14.23, 14.36 and 14.37):
for a root tree in the drawing at a detached COPY node of a state, and a vacuum of the bank of its shore whose current
contains the individual range of its island state, the state after the retirement writes the same live map with the
COPY node and the grafts of the tree removed and the owner of the tree among the old nodes, and it has the value of
the state. Its physical clause keeps the stems, the host paths with their fringe leaves and host passages, and the
other grafts. -/
theorem ReplayTable.retireState_shape {X : T.FoldedExtraction} (entrance : MacroState) (M : LiveMap)
    (s : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (detached : List (List ℕ))
    (physical old : List MacroVertex) (shape : Shape T entrance M s hostIn legs detached physical old)
    (t : RootTree) (I : T.IslandCompletion X t.shore)
    (cubes : T.OldWordCubes) (tLegs : t.legs ∈ detached) (good : t.Good T (macroWord s.1))
    (sub : (t.nodes T).Subperm s.1.2.2) {ℓ : ℕ} (hℓ : ℓ ∈ t.legs) {ω : ℕ} (hω : ω ∈ T.vacua t.shore)
    (range : IslandRangeConj T X t.shore I.chart ω (t.portWord (macroWord s.1)) (t.state T (macroWord s.1))) :
    Shape T entrance M (T.retireState T.islandLabel s t (X.vacLetter ω) (I.chartRaw ω) ω ℓ) hostIn legs
        (detached.erase t.legs) (eraseAll physical (t.grafts.flatMap (GraftedDecoder.nodes T)))
        (old ++ [t.owner T T.islandLabel s.1 (X.vacLetter ω) (I.chartRaw ω) ω ℓ]) ∧
      stateDenote T.alphabet (T.retireState T.islandLabel s t (X.vacLetter ω) (I.chartRaw ω) ω ℓ) =
        stateDenote T.alphabet s := by
  obtain ⟨root,stem,fringe,items,grafts,rf,D⟩ := shape.physicalClause
  have wf := shape.wellFormed
  obtain ⟨corr,rootsPerm,nodesPerm⟩ := D.tree_grafts wf shape.nodes tLegs good sub
  set more := islandProgramE s.1.address s.1.1.length (X.vacLetter ω) ℓ t with hmore
  set s' := T.retireState T.islandLabel s t (X.vacLetter ω) (I.chartRaw ω) ω ℓ with hs'
  set owner := t.owner T T.islandLabel s.1 (X.vacLetter ω) (I.chartRaw ω) ω ℓ with howner
  set TG := t.grafts.flatMap (GraftedDecoder.nodes T) with hTG
  set G' := grafts.filter fun g => !decide (g.root ∈ t.legs) with hG'
  set BD := M.blackDarts.flatMap fun i =>
    linkNodes (T.strip (M.shore i)) (root i) (stem i) ++ (fringe i).flatMap (FringeLeaf.nodes T) with hBD
  set HP := (M.blackDarts.flatMap fun i => (items i).filterMap HostItem.opens?).map (hostPassNode T.hostPass) with hHP
  set physical' := eraseAll physical TG with hphys'
  set detached' := detached.erase t.legs with hdet'
  have ws1 : s'.1.1 = s.1.1 ++ more := rfl
  have tNodes : t.nodes T = copyNode T.L t.legs :: TG := rfl
  -- the physical nodes off the tree
  have graftsSplit : (grafts.flatMap (GraftedDecoder.nodes T)).Perm (TG ++ G'.flatMap (GraftedDecoder.nodes T)) := by
    have h := ((List.filter_append_perm (fun g => decide (g.root ∈ t.legs)) grafts).symm).flatMap_right
      (GraftedDecoder.nodes T)
    rw [List.flatMap_append] at h
    exact h.trans (nodesPerm.append_right _)
  have physPerm : physical.Perm (TG ++ (BD ++ G'.flatMap (GraftedDecoder.nodes T) ++ HP)) := by
    refine D.phys.trans ?_
    rw [List.perm_iff_count]
    intro v
    have c := graftsSplit.count_eq v
    rw [hBD,hHP]
    simp only [List.count_append] at c ⊢
    omega
  have phys' : physical'.Perm (BD ++ G'.flatMap (GraftedDecoder.nodes T) ++ HP) := by
    have h := eraseAll_perm TG physPerm
    rwa [eraseAll_append_left] at h
  -- the nodes off the tree
  have detPerm : (detached.map (copyNode T.L)).Perm (copyNode T.L t.legs :: detached'.map (copyNode T.L)) := by
    have h := (List.perm_cons_erase tLegs).map (copyNode T.L)
    simpa using h
  have VPerm : s.1.2.2.Perm (t.nodes T ++ (M.corners T.L hostIn ++ M.copies T.L legs ++
      detached'.map (copyNode T.L) ++ physical' ++ old)) := by
    refine shape.nodes.trans ?_
    rw [List.perm_iff_count]
    intro v
    have c₁ := detPerm.count_eq v
    have c₂ := physPerm.count_eq v
    have c₃ := phys'.count_eq v
    rw [tNodes]
    simp only [List.count_append,List.count_cons] at c₁ c₂ c₃ ⊢
    omega
  have erasePerm : (eraseAll s.1.2.2 (t.nodes T)).Perm
      (M.corners T.L hostIn ++ M.copies T.L legs ++ detached'.map (copyNode T.L) ++ physical' ++ old) := by
    have h := eraseAll_perm (t.nodes T) VPerm
    rwa [eraseAll_append_left] at h
  have eraseSub : ∀ v ∈ eraseAll s.1.2.2 (t.nodes T), v ∈ s.1.2.2 := fun v hv =>
    (eraseAll_append_perm s.1.2.2 (t.nodes T) sub).subset (List.mem_append_left _ hv)
  have physIn : ∀ v ∈ BD ++ G'.flatMap (GraftedDecoder.nodes T) ++ HP, v ∈ eraseAll s.1.2.2 (t.nodes T) :=
    fun v hv => erasePerm.symm.subset (List.mem_append_left _ (List.mem_append_right _ (phys'.symm.subset hv)))
  have cornerIn : ∀ i ∈ M.blackDarts, M.cornerOf T.L hostIn i ∈ eraseAll s.1.2.2 (t.nodes T) := fun i hi =>
    erasePerm.symm.subset (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_map_of_mem hi)))))
  have oldIn : ∀ v ∈ old, v ∈ eraseAll s.1.2.2 (t.nodes T) := fun v hv =>
    erasePerm.symm.subset (List.mem_append_right _ hv)
  -- the words of the ribbons off the tree
  have notInner : ∀ v ∈ eraseAll s.1.2.2 (t.nodes T), ∀ p ∈ v.2, p.1 ∉ t.inner := by
    intro v hv p hp hI
    exact eraseAll_away s.1 wf (t.nodes T) sub p.1 (good.count_inner T hI) v hv (List.mem_map_of_mem hp)
  have keep_word : ∀ e ∈ s.1.2.1.map Prod.fst, e ∉ t.inner →
      e ∈ s'.1.2.1.map Prod.fst ∧ macroWord s'.1 e = macroWord s.1 e := by
    intro e he hI
    refine ⟨?_,?_⟩
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
      refine List.mem_map.mpr ⟨r,?_,rfl⟩
      show r ∈ (t.retire T T.islandLabel s.1 (X.vacLetter ω) (I.chartRaw ω) ω ℓ).2.1
      simp only [RootTree.retire,Macro.replaceRegion,Macro.extendWords,List.append_nil,List.mem_filter,
        decide_eq_true_eq]
      exact ⟨hr,hI⟩
    · show macroWord (t.retire T T.islandLabel s.1 (X.vacLetter ω) (I.chartRaw ω) ω ℓ) e = _
      rw [RootTree.retire,macroWord_replaceRegion _ _ _ _ _ _ hI (by simp)]
      exact macroWord_extendWords s.1 wf _ e he
  have nodeWord : ∀ v ∈ eraseAll s.1.2.2 (t.nodes T), ∀ p ∈ v.2, macroWord s'.1 p.1 = macroWord s.1 p.1 :=
    fun v hv p hp => (keep_word p.1 (wf.ports v (eraseSub v hv) p hp) (notInner v hv p hp)).2
  have chainKeep : ∀ (label r : ℕ) (links : List StripLink) (E : MacroVertex),
      (∀ v ∈ linkNodes label r links, v ∈ eraseAll s.1.2.2 (t.nodes T)) → E ∈ eraseAll s.1.2.2 (t.nodes T) →
      linkEnd r links ∈ E.2.map Prod.fst → ∀ e ∈ linkLegs r links ++ chainYs links,
        macroWord s'.1 e = macroWord s.1 e := by
    intro label r links E hv hE hEnd e he
    rcases chain_ports_cover label links r e he with h | h
    · obtain ⟨v,hvl,hpv⟩ := List.mem_flatMap.mp h
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hpv
      exact nodeWord v (hv v hvl) p hp
    · obtain ⟨p,hp,hpe⟩ := List.mem_map.mp hEnd
      rw [h,← hpe]
      exact nodeWord E hE p hp
  have fringeKeep : ∀ f : FringeLeaf, (∀ v ∈ FringeLeaf.nodes T f, v ∈ eraseAll s.1.2.2 (t.nodes T)) →
      (∀ e ∈ linkLegs f.leg f.links ++ chainYs f.links, macroWord s'.1 e = macroWord s.1 e) ∧
        macroWord s'.1 f.input = macroWord s.1 f.input ∧ macroWord s'.1 f.hostOut = macroWord s.1 f.hostOut := by
    intro f hf
    have DecIn := hf _ List.mem_cons_self
    have cornIn := hf _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
    refine ⟨chainKeep _ _ _ _ (fun v hv => hf v (List.mem_cons_of_mem _ (List.mem_append_left _ hv))) cornIn
      (by simp [cornerNode]),nodeWord _ DecIn (f.input,false) (by simp [decoderNode]),
      nodeWord _ cornIn (f.hostOut,false) (by simp [cornerNode])⟩
  have bdIn : ∀ i ∈ M.blackDarts, ∀ v ∈ linkNodes (T.strip (M.shore i)) (root i) (stem i) ++
      (fringe i).flatMap (FringeLeaf.nodes T), v ∈ eraseAll s.1.2.2 (t.nodes T) := fun i hi v hv =>
    physIn v (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨i,hi,hv⟩)))
  have passIn : ∀ i ∈ M.blackDarts, ∀ g ∈ (items i).filterMap HostItem.opens?,
      hostPassNode T.hostPass g ∈ eraseAll s.1.2.2 (t.nodes T) := fun i hi g hg =>
    physIn _ (List.mem_append_right _ (List.mem_map.mpr ⟨g,List.mem_flatMap.mpr ⟨i,hi,hg⟩,rfl⟩))
  -- the inputs of the tree are based at the source one
  have inputsBased : ∀ g ∈ t.grafts, PathChain T.letterPath 1 (macroWord s.1 g.input) := by
    intro g hg
    obtain ⟨g',hg',-,-,hin⟩ := corr g hg
    rw [← hin]
    exact (D.graftWords g' hg').2.2.2
  -- the physical clause after the retirement
  have D' : PhysicalData T M s' hostIn legs detached' physical'
      (old ++ [owner]) root stem fringe items G' rf := by
    refine
      { ends := D.ends
        copyLegs := D.copyLegs
        copy_rot := D.copy_rot
        leafItems := D.leafItems
        paths := D.paths
        passClosed := D.passClosed
        passFaces := D.passFaces
        passWords := ?_
        roots := ?_
        phys := phys'
        graftWords := ?_
        graftShores := ?_
        graftLegs := ?_
        chains := ?_
        leaves := ?_
        stemOld := D.stemOld
        stemYs := D.stemYs
        stemsApart := D.stemsApart
        leafOlds := D.leafOlds
        hostOutWord := ?_
        faceDarts := ?_
        faceOld := ?_
        faceLeaves := D.faceLeaves
        faceStems := D.faceStems
        faceGrafts := ?_ }
    · intro i hi g hg
      have w : ∀ x ∈ (hostPassNode T.hostPass g).2, macroWord s'.1 x.1 = macroWord s.1 x.1 :=
        fun x hx => nodeWord _ (passIn i hi g hg) x hx
      rw [w (g.yOut,true) (by simp [hostPassNode]),w (g.yIn,false) (by simp [hostPassNode]),
        w (g.segIn,false) (by simp [hostPassNode]),w (g.hostOut,false) (by simp [hostPassNode])]
      exact D.passWords i hi g hg
    · have h₁ : detached.flatten.Perm (t.legs ++ detached'.flatten) := by
        have h := (List.perm_cons_erase tLegs).flatten
        simpa using h
      have h₂ : (grafts.map GraftedDecoder.root).Perm (t.legs ++ G'.map GraftedDecoder.root) := by
        have h := ((List.filter_append_perm (fun g => decide (g.root ∈ t.legs)) grafts).symm).map
          GraftedDecoder.root
        rw [List.map_append] at h
        exact h.trans (rootsPerm.append_right _)
      have h₃ : (t.legs ++ detached'.flatten).Perm (t.legs ++ G'.map GraftedDecoder.root) :=
        h₁.symm.trans (D.roots.trans h₂)
      exact (List.perm_append_left_iff _).mp h₃
    · intro g hg
      have hgG := List.mem_of_mem_filter hg
      obtain ⟨dec,cw,inOld,inPath⟩ := D.graftWords g hgG
      have nodesIn : ∀ v ∈ GraftedDecoder.nodes T g, v ∈ eraseAll s.1.2.2 (t.nodes T) := fun v hv =>
        physIn v (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨g,hg,hv⟩)))
      have DecIn : decoderNode g.decoder g.input (linkEnd g.root g.links) ∈ eraseAll s.1.2.2 (t.nodes T) :=
        nodesIn _ (List.mem_append_right _ (List.mem_singleton_self _))
      have hin : macroWord s'.1 g.input = macroWord s.1 g.input :=
        nodeWord _ DecIn (g.input,false) (by simp [decoderNode])
      refine ⟨dec,ChainWords.of_words (fun e he => chainKeep _ _ _ _
        (fun v hv => nodesIn v (List.mem_append_left _ hv)) DecIn (by simp [decoderNode]) e he) cw,?_,?_⟩
      · rw [hin]
        exact inOld
      · rw [hin]
        exact inPath
    · intro ls hls g hg g' hg' h₁ h₂
      exact D.graftShores ls (List.mem_of_mem_erase hls) g (List.mem_of_mem_filter hg) g' (List.mem_of_mem_filter hg')
        h₁ h₂
    · obtain ⟨nd₁,nd₂⟩ := List.nodup_flatMap.mp D.graftLegs
      exact List.nodup_flatMap.mpr ⟨fun g hg => nd₁ g (List.mem_of_mem_filter hg),
        nd₂.sublist List.filter_sublist⟩
    · intro i hi
      exact ChainWords.of_words (chainKeep _ _ _ _ (fun v hv => bdIn i hi v (List.mem_append_left _ hv))
        (cornerIn i hi) (by rw [D.ends i hi]; simp [LiveMap.cornerOf,cornerNode])) (D.chains i hi)
    · intro i hi f hf
      obtain ⟨dec,dir,fcw,fin,fpath⟩ := D.leaves i hi f hf
      obtain ⟨hl,hin,-⟩ := fringeKeep f fun v hv => bdIn i hi v (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨f,hf,hv⟩))
      exact ⟨dec,dir,ChainWords.of_words hl fcw,by rw [hin]; exact fin,by rw [hin]; exact fpath⟩
    · intro i hi f hf
      obtain ⟨-,-,hout⟩ := fringeKeep f fun v hv => bdIn i hi v (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨f,hf,hv⟩))
      rw [hout]
      exact D.hostOutWord i hi f hf
    · intro hc e he hold
      obtain ⟨eS,eI,-⟩ := RootTree.retire_names (T := T) (lab := T.islandLabel) wf (X.vacLetter ω) (I.chartRaw ω) ω ℓ
        e he
      rw [(keep_word e eS eI).2] at hold
      exact D.faceDarts hc e eS hold
    · intro v hv p hp p' hp'
      rcases List.mem_append.mp hv with hv | hv
      · exact D.faceOld v hv p hp p' hp'
      · rw [List.mem_singleton] at hv
        subst hv
        have portOld : ∀ q ∈ t.ports, ∃ g' ∈ grafts, g'.root ∈ t.legs ∧
            q.1 ∈ g'.input :: g'.links.flatMap fun l => [l.1,l.2.1] := by
          intro q hq
          obtain ⟨g,hg,hqg⟩ := List.mem_flatMap.mp hq
          obtain ⟨g',hg',hr,hl,hin⟩ := corr g hg
          refine ⟨g',hg',by rw [hr,← good.roots]; exact List.mem_map_of_mem hg,?_⟩
          rw [hl,hin]
          rcases graftPorts_fst g.input g.links q hqg with h | h
          · rw [h]
            exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ h
        obtain ⟨g₁,hg₁,hr₁,hq₁⟩ := portOld p hp
        obtain ⟨g₂,hg₂,hr₂,hq₂⟩ := portOld p' hp'
        exact D.faceGrafts t.legs tLegs g₁ hg₁ g₂ hg₂ hr₁ hr₂ p.1 hq₁ p'.1 hq₂
    · intro ls hls g hg g' hg' h₁ h₂
      exact D.faceGrafts ls (List.mem_of_mem_erase hls) g (List.mem_of_mem_filter hg) g'
        (List.mem_of_mem_filter hg') h₁ h₂
  -- the old nodes and the owner
  have within : ∀ v ∈ old, ∀ recipe, v.1 = .inr recipe → recipe.Within s.1.1.length := fun v hv recipe hr =>
    wf.recipes v (eraseSub v (oldIn v hv)) recipe hr
  have oldPortWords : ∀ v ∈ old,
      v.2.flatMap (portWord (macroWord s'.1)) = v.2.flatMap (portWord (macroWord s.1)) := by
    intro v hv
    refine List.flatMap_congr fun p hp => ?_
    simp only [portWord,nodeWord v (oldIn v hv) p hp]
  have ownerFst := RootTree.owner_fst T T.islandLabel s.1 (X.vacLetter ω) (I.chartRaw ω) ω ℓ t
  have ownerIsland := RootTree.owner_islandOwner T T.islandLabel t I
    (fun _ hsh => T.islandLabel_mem_islandLabels t.shore hsh) s.1 wf good sub hℓ hω _ ownerFst
  have nodesEq : s'.1.2.2 = eraseAll s.1.2.2 (t.nodes T) ++ [owner] := rfl
  -- the letters of the words read by the owner
  have innerWord : ∀ e ∈ t.inner, macroWord s.1 e = [(T.L.strand t.shore,false)] := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · rw [← good.roots] at h
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp h
      exact good.legWord T hg (ReplayTable.head_mem_linkLegs g.root g.links)
    · obtain ⟨g,hg,hgt⟩ := List.mem_flatMap.mp h
      exact good.legWord T hg (List.mem_of_mem_tail hgt)
  have strandP : ∀ a ∈ [(T.L.strand t.shore,false)],
      a.1 ∈ T.oldLetters ∨ a.1 = T.L.strandL ∨ a.1 = T.L.strandR ∨ a.1 = T.L.host := by
    intro a ha
    rw [List.mem_singleton] at ha
    subst ha
    rcases Bool.eq_false_or_eq_true t.shore with h | h <;> simp [PhysicalLabels.strand,h]
  have treeRibbonLetters : ∀ e, e = ℓ ∨ e ∈ portList (t.nodes T) → ∀ a ∈ macroWord s.1 e,
      a.1 ∈ T.oldLetters ∨ a.1 = T.L.strandL ∨ a.1 = T.L.strandR ∨ a.1 = T.L.host := by
    intro e he a ha
    rcases he with rfl | he
    · rw [innerWord e (List.mem_append_left _ hℓ)] at ha
      exact strandP a ha
    · rcases List.mem_append.mp ((RootTree.portList_nodes_perm good).subset he) with h | h
      · rw [innerWord e h] at ha
        exact strandP a ha
      · rcases List.mem_append.mp h with h | h
        · rw [innerWord e h] at ha
          exact strandP a ha
        · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
          exact Or.inl ((good.port_old T hp).1 a ha)
  -- the record clauses
  obtain ⟨Wh,agree,hstarts,hist⟩ := shape.history
  obtain ⟨-,wiring,history⟩ := s.withSubdrawing_record s'.1 T.oldLetters _
    (fun e he => ⟨(RootTree.retire_names (T := T) (lab := T.islandLabel) wf _ _ _ _ e he).1,
      (keep_word e (RootTree.retire_names (T := T) (lab := T.islandLabel) wf _ _ _ _ e he).1
        (RootTree.retire_names (T := T) (lab := T.islandLabel) wf _ _ _ _ e he).2.1).2⟩)
    shape.wiring hist
  refine ⟨{ wellFormed := RootTree.retire_wellFormed (lab := T.islandLabel) wf good sub (X.vacLetter ω)
              (I.chartRaw ω) ω ℓ
            plane := Macro.isPlaneDrawing_nestingOf _
              (RootTree.retire_isPlanar T T.islandLabel t s.1 wf good sub shape.plane.planar _ _ _ _)
            nodes := ?_
            legWord := ?_
            hostWord := ?_
            oldNodes := ?_
            oldNatural := ?_
            normalForm := ?_
            letters := ?_
            oldPorts := ?_
            entranceNames := shape.entranceNames
            probes := ?_
            probesWithin := fun p hp => by
              rw [ws1]
              rcases List.mem_append.mp hp with hp | hp
              · rw [List.length_append]
                exact Expr.Within.mono (Nat.le_add_right _ _) (shape.probesWithin p hp)
              · rw [List.mem_singleton] at hp
                subst hp
                exact RootTree.ownerMap_within T T.islandLabel s.1 (X.vacLetter ω) (I.chartRaw ω) ℓ t
            wiring := wiring
            strands := startsNamed_of_record shape.strands (by rw [hs', ReplayTable.retireState_strands])
              (fun e he => by rw [hs', ReplayTable.retireState_wiring]; exact he)
            opposite := ?_
            history := ⟨Wh,agree,hstarts.of_strands (by rw [hs', ReplayTable.retireState_strands]),history⟩
            oldBased := fun e he hold => by
              obtain ⟨eS,eI,-⟩ := RootTree.retire_names (T := T) (lab := T.islandLabel) wf _ _ _ _ e he
              rw [(keep_word e eS eI).2] at hold ⊢
              exact shape.oldBased e eS hold
            physicalClause := ⟨root,stem,fringe,items,G',rf,D'⟩ },
    (RootTree.macroDenote_retire T T.islandLabel t I (T.enlargedClosureLaw t.shore) (T.enlargedUnitLaw t.shore)
      (T.enlargedSplitLaw t.shore) (T.enlargedStripLaw t.shore) (T.enlargedLeafLaw t.shore) s.1 wf good sub hℓ hω
      range).symm⟩
  · rw [nodesEq]
    have h := erasePerm.append_right [owner]
    rwa [List.append_assoc (M.corners T.L hostIn ++ M.copies T.L legs ++ detached'.map (copyNode T.L) ++ physical')
      old [owner]] at h
  · intro i hi
    rw [nodeWord _ (cornerIn i hi) (legName (M.name i),false) (by simp [LiveMap.cornerOf,cornerNode])]
    exact shape.legWord i hi
  · intro i hi
    rw [nodeWord _ (cornerIn i hi) (hostName (M.name i),false) (by simp [LiveMap.cornerOf,cornerNode])]
    exact shape.hostWord i hi
  · intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact T.recordNode_of_extends ⟨more,ws1⟩ (within v hv) (shape.oldNodes v hv)
    · rw [List.mem_singleton] at hv
      subst hv
      exact IslandOwner.recordNode ownerFst ownerIsland
  · intro v hv hl
    rcases List.mem_append.mp hv with hv | hv
    · obtain ⟨l,el⟩ := hl
      exact (shape.oldNatural v hv ⟨l,el⟩).imp (T.naturalNode_of_portWords el (oldPortWords v hv)) id
    · rw [List.mem_singleton] at hv
      subst hv
      obtain ⟨l,el⟩ := hl
      rw [ownerFst] at el
      exact absurd el (by simp)
  · intro v hv recipe hr
    rcases List.mem_append.mp hv with hv | hv
    · rw [ws1]
      exact ownerForm_append T _ _ recipe (within v hv recipe hr) (shape.normalForm v hv recipe hr)
    · rw [List.mem_singleton] at hv
      subst hv
      exact (RootTree.owner_normalForm T T.islandLabel t I cubes (T.enlargedClosureLaw t.shore)
        (T.enlargedUnitLaw t.shore) (T.enlargedSplitLaw t.shore) (T.enlargedStripLaw t.shore)
        (T.enlargedLeafLaw t.shore) s.1 wf good sub inputsBased hℓ hω range recipe hr).ownerForm
  · intro e he a ha
    obtain ⟨eS,eI,-⟩ := RootTree.retire_names (T := T) (lab := T.islandLabel) wf _ _ _ _ e he
    rw [(keep_word e eS eI).2] at ha
    exact shape.letters e eS a ha
  · intro v hv p hp a ha
    rcases List.mem_append.mp hv with hv | hv
    · rw [nodeWord v (oldIn v hv) p hp] at ha
      exact shape.oldPorts v hv p hp a ha
    · rw [List.mem_singleton] at hv
      subst hv
      have hp' : p ∈ t.ports := hp
      obtain ⟨old',inProgram⟩ := good.port_old T hp'
      have pS : p.1 ∈ s.1.2.1.map Prod.fst := Macro.portList_mem s.1 wf sub inProgram
      have pI : p.1 ∉ t.inner := fun hI => RootTree.inner_not_port good p.1 hI (List.mem_map_of_mem hp')
      rw [(keep_word p.1 pS pI).2] at ha
      exact old' a ha
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨labels,words⟩ := shape.probes p hp
      refine ⟨labels,fun w hw a ha => ?_⟩
      rw [ws1] at ha
      by_cases hlt : w < s.1.1.length
      · rw [WordProgram.word_append _ _ hlt] at ha
        exact words w hw a ha
      · exact islandProgramE_new_letters s.1.1 s.1.address (X.vacLetter ω) ℓ t
          (fun x => x ∈ T.oldLetters ∨ x = T.L.strandL ∨ x = T.L.strandR ∨ x = T.L.host)
          (Or.inl (X.letterOld t.shore ω hω))
          (fun ξ hξ e he => Or.inr (treeRibbonLetters e ((List.mem_append.mp hξ).elim
            (fun h => islandLists_ribbons T t good ℓ ξ h e he) (fun h => enlargedLists_ribbons T t ℓ ξ h e he))))
          w (by omega) a ha
    · rw [List.mem_singleton] at hp
      subst hp
      obtain ⟨e,ω',src,tgt,J,hrec,-,hω',-,-,g⟩ := ownerIsland
      have hJ : J = t.ownerMap T T.islandLabel s.1 (X.vacLetter ω) (I.chartRaw ω) ℓ := by
        simp only [Expr.comp.injEq] at hrec
        exact hrec.2.symm
      rw [← hJ]
      exact g.islandRecipe hω'
  · intro e he hold
    obtain ⟨eS,eI,-⟩ := RootTree.retire_names (T := T) (lab := T.islandLabel) wf _ _ _ _ e he
    rw [(keep_word e eS eI).2] at hold
    obtain ⟨h₀,h₁⟩ := shape.opposite e eS hold
    have keep : ∀ fl : Bool, (e,fl) ∈ s.1.2.2.flatMap Prod.snd → (e,fl) ∈ s'.1.2.2.flatMap Prod.snd := by
      intro fl hfl
      obtain ⟨v,hv,hpv⟩ := List.mem_flatMap.mp hfl
      rw [nodesEq]
      rcases List.mem_append.mp ((eraseAll_append_perm s.1.2.2 (t.nodes T) sub).symm.subset hv) with h | h
      · exact List.mem_flatMap.mpr ⟨v,List.mem_append_left _ h,hpv⟩
      · have := RootTree.ports_of_nodes good (e,fl) (List.mem_flatMap.mpr ⟨v,h,hpv⟩) eI
        exact List.mem_flatMap.mpr ⟨owner,List.mem_append_right _ (List.mem_singleton_self _),this⟩
    exact ⟨keep false h₀,keep true h₁⟩

end Retirement

end SymPlGH.Record.Direct
