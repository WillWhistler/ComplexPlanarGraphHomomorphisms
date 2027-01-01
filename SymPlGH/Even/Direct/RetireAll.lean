module

public import SymPlGH.Even.Direct.RetireShape
public import SymPlGH.Even.Direct.IslandRangeTest
public import SymPlGH.Even.Direct.RetireRead

/-!
# The retirement of all detached trees

Lemma 14.22, Lemma 14.23. The retirement is a function of the state
(`ReplayTable.retireAll`): it takes the first detached COPY node of the drawing (a COPY node whose legs all lead through
strips to decoders, `ReplayTable.isDetachedCopy`), deletes it when it has no leg (its entry is one,
`ReplayTable.deleteBare_shape`), and otherwise retires the tree read at it (`ReplayTable.readTree`) with the first vacuum
passing the range test on the Gram matrix of the tree (`ReplayTable.retireStep`), until no detached COPY node is left.

On a state that writes a coloured live map, the detached COPY nodes read off the drawing are those of the detached
vertices (`PhysicalData.isDetachedCopy_iff`), the tree read at one of them is the tree of the grafts of the physical
clause at its legs (`PhysicalData.readTree_eq`, `PhysicalData.ofGrafts_good`), and the retirement gives a written state
(`StateDenotes`) with the value of the state (`ReplayTable.retireRun_shape`, `ReplayTable.retireAll_denotes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Source.MapCode

/-- Plane rows stay plane when an empty row is dropped. -/
theorem RowsPlanar.drop_nil {α : Type} [DecidableEq α] {p : α → α} {rows : List (List α)}
    (h : RowsPlanar p ([] :: rows)) : RowsPlanar p rows := by
  obtain ⟨M,ℓ,crows,planar,inj,pair,vr,hrows⟩ := h
  obtain ⟨c₀,crows',rfl,hc₀,hrest⟩ := List.map_eq_cons_iff.mp hrows
  obtain rfl : c₀ = [] := List.map_eq_nil_iff.mp hc₀
  refine ⟨M,ℓ,crows',planar,inj,pair,⟨?_,fun dart => ?_,fun row hrow dart hd => ?_⟩,hrest⟩
  · simpa using vr.nodup
  · simpa using vr.covers dart
  · exact vr.follows row (List.mem_cons_of_mem _ hrow) dart hd

end SymPlGH.Source.MapCode

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.MapCode

/-! ## A detached COPY node without legs -/

/-- A plane drawing stays plane when a node without ports is deleted. -/
theorem Macro.isPlanar_erase_bare (m : Macro) (wf : m.WellFormed) {v : MacroVertex} (hv : v ∈ m.2.2) (hp : v.2 = [])
    (planar : m.toMap.IsPlanar) : (Macro.toMap (m.1,(m.2.1,m.2.2.erase v))).IsPlanar := by
  set m₀ : Macro := (m.1,(m.2.1,v :: m.2.2.erase v)) with hm₀
  obtain ⟨lab₀,-,pl₀,planar₀⟩ := Macro.isPlanar_of_perm (m.portLabels_canon wf)
    (show m₀.2.2.Perm m.2.2 from (List.perm_cons_erase hv).symm) planar
  have rows₀ := (m₀.isPlanar_iff_rowsPlanar pl₀).mp planar₀
  have names := pl₀.names
  simp only [hm₀,List.map_cons] at names
  obtain ⟨c,labX,rfl,hc,hX⟩ := List.map_eq_cons_iff.mp names
  rw [hp,List.map_nil] at hc
  obtain rfl : c = [] := List.map_eq_nil_iff.mp hc
  have pl' : Macro.PortLabels (m.1,(m.2.1,m.2.2.erase v)) labX :=
    ⟨hX,by simpa using pl₀.nodup,fun r b h => by simpa using pl₀.mate r b (by simpa using h)⟩
  exact ((Macro.isPlanar_iff_rowsPlanar _ pl').mpr rows₀.drop_nil)

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The state with a detached COPY node without legs deleted**: the drawing without the node, with the wiring record,
the strands, the probes and the nesting record of the new drawing. -/
def ReplayTable.deleteBareState (s : MacroState) : MacroState :=
  s.withSubdrawing (s.1.1,(s.1.2.1,s.1.2.2.erase (copyNode T.L [])))

variable {T}

/-- **Deleting a detached COPY node without legs** (Lemma 14.22: a bare zero-leg root): the state writes the same live
map with the node removed from the detached nodes, with the same physical clause, and keeps its value, the entry of the
node being one. -/
theorem ReplayTable.deleteBare_shape (entrance : MacroState) (M : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (detached : List (List ℕ)) (physical old : List MacroVertex)
    (shape : Shape T entrance M s hostIn legs detached physical old) (hnil : [] ∈ detached) :
    Shape T entrance M (T.deleteBareState s) hostIn legs (detached.erase []) physical old ∧
      stateDenote T.alphabet (T.deleteBareState s) = stateDenote T.alphabet s := by
  obtain ⟨root,stem,fringe,items,grafts,rf,D⟩ := shape.physicalClause
  have wf := shape.wellFormed
  set d : Macro := (s.1.1,(s.1.2.1,s.1.2.2.erase (copyNode T.L []))) with hd
  set cn := copyNode T.L [] with hcn
  have cnPorts : cn.2 = [] := rfl
  have cnIn : cn ∈ s.1.2.2 := shape.nodes.symm.subset
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hnil))))
  have permV : s.1.2.2.Perm (cn :: d.2.2) := List.perm_cons_erase cnIn
  have dSub : ∀ v ∈ d.2.2, v ∈ s.1.2.2 := fun v hv => List.mem_of_mem_erase hv
  have wf' : d.WellFormed := by
    refine ⟨wf.names,fun v hv p hp => wf.ports v (dSub v hv) p hp,fun e he => ?_,wf.addresses,
      fun v hv recipe hr => wf.recipes v (dSub v hv) recipe hr⟩
    have h := wf.twice e he
    have c := ((permV.flatMap_right fun v : MacroVertex => v.2.map Prod.fst).count_eq e)
    simp only [List.flatMap_cons,cnPorts,List.map_nil,List.nil_append] at c
    rw [← c]
    exact h
  obtain ⟨Wh,agree,hstarts,hist⟩ := shape.history
  obtain ⟨-,wiring,history⟩ := s.withSubdrawing_record d T.oldLetters _
    (fun e he => ⟨he,rfl⟩) shape.wiring hist
  have detPerm : (detached.map (copyNode T.L)).Perm (cn :: (detached.erase []).map (copyNode T.L)) := by
    have h := (List.perm_cons_erase hnil).map (copyNode T.L)
    simpa using h
  have nodes' : d.2.2.Perm (M.corners T.L hostIn ++ M.copies T.L legs ++ (detached.erase []).map (copyNode T.L) ++
      physical ++ old) := by
    have h := (permV.symm.trans shape.nodes)
    rw [List.perm_iff_count] at h ⊢
    intro v
    have c₁ := h v
    have c₂ := detPerm.count_eq v
    simp only [List.count_append,List.count_cons] at c₁ c₂ ⊢
    omega
  have roots' : ((detached.erase []).flatten).Perm (grafts.map GraftedDecoder.root) := by
    have h := (List.perm_cons_erase hnil).flatten
    simp only [List.flatten_cons,List.nil_append] at h
    exact h.symm.trans D.roots
  have D' : PhysicalData T M (T.deleteBareState s) hostIn legs (detached.erase []) physical old root stem fringe items
      grafts rf :=
    { ends := D.ends
      copyLegs := D.copyLegs
      copy_rot := D.copy_rot
      leafItems := D.leafItems
      paths := D.paths
      passClosed := D.passClosed
      passFaces := D.passFaces
      passWords := D.passWords
      roots := roots'
      phys := D.phys
      graftWords := D.graftWords
      graftShores := fun ls hls => D.graftShores ls (List.mem_of_mem_erase hls)
      graftLegs := D.graftLegs
      chains := D.chains
      leaves := D.leaves
      stemOld := D.stemOld
      stemYs := D.stemYs
      stemsApart := D.stemsApart
      leafOlds := D.leafOlds
      hostOutWord := D.hostOutWord
      faceDarts := D.faceDarts
      faceOld := D.faceOld
      faceLeaves := D.faceLeaves
      faceStems := D.faceStems
      faceGrafts := fun ls hls => D.faceGrafts ls (List.mem_of_mem_erase hls) }
  have value : macroDenote T.alphabet d = macroDenote T.alphabet s.1 := by
    rw [macroDenote_perm_nodes T.alphabet s.1 _ permV]
    unfold macroDenote netValue
    congr 1
    funext c
    simp only [List.map_cons,List.prod_cons]
    rw [vertexTensor_copyNode T.physical,List.flatMap_nil]
    simp [AllEqual]
    rfl
  refine ⟨{ wellFormed := wf'
            plane := Macro.isPlaneDrawing_nestingOf _ (Macro.isPlanar_erase_bare s.1 wf cnIn cnPorts shape.plane.planar)
            nodes := nodes'
            legWord := shape.legWord
            hostWord := shape.hostWord
            oldNodes := shape.oldNodes
            oldNatural := shape.oldNatural
            normalForm := shape.normalForm
            letters := shape.letters
            oldPorts := shape.oldPorts
            entranceNames := shape.entranceNames
            probes := shape.probes
            probesWithin := shape.probesWithin
            wiring := wiring
            strands := startsNamed_of_record shape.strands
              (by rw [ReplayTable.deleteBareState, MacroState.withSubdrawing_strands])
              (fun e he => by rw [ReplayTable.deleteBareState, MacroState.withSubdrawing_wiring]; exact he)
            opposite := fun e he hold => ?_
            history := ⟨Wh,agree,
              hstarts.of_strands (by rw [ReplayTable.deleteBareState, MacroState.withSubdrawing_strands]),history⟩
            oldBased := shape.oldBased
            physicalClause := ⟨root,stem,fringe,items,grafts,rf,D'⟩ },value⟩
  obtain ⟨h₀,h₁⟩ := shape.opposite e he hold
  have keep : ∀ fl : Bool, (e,fl) ∈ s.1.2.2.flatMap Prod.snd → (e,fl) ∈ d.2.2.flatMap Prod.snd := by
    intro fl hfl
    obtain ⟨v,hv,hpv⟩ := List.mem_flatMap.mp hfl
    have hne : v ≠ cn := by
      rintro rfl
      rw [cnPorts] at hpv
      exact absurd hpv List.not_mem_nil
    exact List.mem_flatMap.mpr ⟨v,(List.mem_erase_of_ne hne).mpr hv,hpv⟩
  exact ⟨keep false h₀,keep true h₁⟩


/-! ## The tree at a detached COPY node -/

/-- **The root tree at a detached COPY node** (Lemma 14.22): its legs, the grafts at its legs in the order of the legs,
and the shore of the grafts. -/
def RootTree.ofGrafts (grafts : List GraftedDecoder) (ls : List ℕ) : RootTree :=
  ⟨((grafts.find? fun g => decide (g.root ∈ ls)).map GraftedDecoder.shore).getD false,ls,
    ls.filterMap fun e => grafts.find? fun g => decide (g.root = e)⟩

/-- Finding the grafts of listed roots gives the roots back. -/
theorem filterMap_find_roots (grafts : List GraftedDecoder) :
    ∀ ls : List ℕ, (∀ e ∈ ls, ∃ g ∈ grafts, g.root = e) →
      (ls.filterMap fun e => grafts.find? fun g => decide (g.root = e)).map GraftedDecoder.root = ls
  | [], _ => rfl
  | e :: ls, h => by
      obtain ⟨g₀,hg₀,hr₀⟩ := h e List.mem_cons_self
      have hsome : (grafts.find? fun g => decide (g.root = e)).isSome := List.find?_isSome.mpr ⟨g₀,hg₀,by simpa using hr₀⟩
      obtain ⟨g,hg⟩ := Option.isSome_iff_exists.mp hsome
      have hr : g.root = e := by simpa using List.find?_some hg
      rw [List.filterMap_cons,hg]
      simp only [List.map_cons,hr]
      rw [filterMap_find_roots grafts ls fun e' he' => h e' (List.mem_cons_of_mem _ he')]

/-- The legs of the tree at a detached COPY node are the legs of the node. -/
@[simp] theorem RootTree.ofGrafts_legs (grafts : List GraftedDecoder) (ls : List ℕ) :
    (RootTree.ofGrafts grafts ls).legs = ls := rfl

section Read

variable {entrance : MacroState} {M : LiveMap} {s : MacroState} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ}
  {detached : List (List ℕ)} {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink}
  {fringe : ℕ → List FringeLeaf} {items : ℕ → List HostItem} {grafts : List GraftedDecoder} {rf : ℕ → ℕ}

/-- **The tree at a detached COPY node is a root tree of the drawing** (Section 42): its grafts are grafts of the
physical clause, it is well placed, and its nodes lie in the drawing. -/
theorem PhysicalData.ofGrafts_good (shape : Shape T entrance M s hostIn legs detached physical old)
    (D : PhysicalData T M s hostIn legs detached physical old root stem fringe items grafts rf)
    {ls : List ℕ} (hls : ls ∈ detached) (ne : ls ≠ []) :
    (RootTree.ofGrafts grafts ls).Good T (macroWord s.1) ∧ ((RootTree.ofGrafts grafts ls).nodes T).Subperm s.1.2.2 := by
  set t := RootTree.ofGrafts grafts ls with ht
  have roots0 : detached.flatten.Perm (grafts.map GraftedDecoder.root) := D.roots
  have exists_at : ∀ e ∈ ls, ∃ g ∈ grafts, g.root = e := by
    intro e he
    have := roots0.subset (List.mem_flatten.mpr ⟨ls,hls,he⟩)
    exact List.mem_map.mp this
  have rootsEq : t.grafts.map GraftedDecoder.root = ls := filterMap_find_roots grafts ls exists_at
  have memG : ∀ g ∈ t.grafts, g ∈ grafts ∧ g.root ∈ ls := by
    intro g hg
    obtain ⟨e,he,hge⟩ := List.mem_filterMap.mp hg
    have hr : g.root = e := by simpa using List.find?_some hge
    exact ⟨List.mem_of_find?_eq_some hge,hr ▸ he⟩
  -- the shore of the tree
  obtain ⟨e₀,he₀⟩ := List.exists_mem_of_ne_nil ls ne
  obtain ⟨g₀,hg₀G,hr₀⟩ := exists_at e₀ he₀
  have some₀ : (grafts.find? fun g => decide (g.root ∈ ls)).isSome :=
    List.find?_isSome.mpr ⟨g₀,hg₀G,by simpa [hr₀] using he₀⟩
  obtain ⟨g₁,hg₁⟩ := Option.isSome_iff_exists.mp some₀
  have hshore : t.shore = g₁.shore := by
    show ((grafts.find? fun g => decide (g.root ∈ ls)).map GraftedDecoder.shore).getD false = g₁.shore
    rw [hg₁]
    rfl
  have g₁In : g₁ ∈ grafts ∧ g₁.root ∈ ls := ⟨List.mem_of_find?_eq_some hg₁,by simpa using List.find?_some hg₁⟩
  have shores : ∀ g ∈ t.grafts, g.shore = t.shore := by
    intro g hg
    rw [hshore]
    exact D.graftShores ls hls g (memG g hg).1 g₁ g₁In.1 (memG g hg).2 g₁In.2
  -- the legs of the grafts are distinct
  have ndRoots : (grafts.map GraftedDecoder.root).Nodup := D.graftLegs.sublist (roots_sublist grafts)
  have ndLs : ls.Nodup := (List.nodup_flatten.mp (roots0.nodup_iff.mpr ndRoots)).1 ls hls
  have ndT : t.grafts.Nodup := List.Nodup.of_map GraftedDecoder.root (rootsEq ▸ ndLs)
  have subG : t.grafts.Subperm grafts := List.subperm_of_subset ndT fun g hg => (memG g hg).1
  have flatSub : ∀ {β : Type} (f : GraftedDecoder → List β), (t.grafts.flatMap f).Subperm (grafts.flatMap f) := by
    intro β f
    obtain ⟨l,perm,sub⟩ := subG
    exact ⟨l.flatMap f,perm.flatMap_right f,sub.flatMap f⟩
  have good : t.Good T (macroWord s.1) := by
    refine ⟨rootsEq,shores,fun g hg => ?_,fun g hg => ?_,fun g hg => (D.graftWords g (memG g hg).1).2.2.1,
      (by obtain ⟨l,perm,sub⟩ := flatSub fun g => linkLegs g.root g.links; exact perm.nodup_iff.mp (D.graftLegs.sublist sub)),
      fun h => ne (by rw [← rootsEq,h]; rfl)⟩
    · rw [← shores g hg]
      exact (D.graftWords g (memG g hg).1).1
    · rw [← shores g hg]
      exact (D.graftWords g (memG g hg).1).2.1
  refine ⟨good,?_⟩
  -- the nodes of the tree lie in the drawing
  have DP : (detached.map (copyNode T.L) ++ physical).Subperm s.1.2.2 := by
    refine List.Subperm.trans ?_ shape.nodes.symm.subperm
    have : (detached.map (copyNode T.L) ++ physical).Sublist
        (M.corners T.L hostIn ++ M.copies T.L legs ++ detached.map (copyNode T.L) ++ physical ++ old) := by
      simp only [List.append_assoc]
      exact ((List.Sublist.append_left (List.sublist_append_left _ _) _).trans (List.sublist_append_right _ _)).trans
        (List.sublist_append_right _ _)
    exact this.subperm
  refine List.Subperm.trans ?_ DP
  show ([copyNode T.L ls] ++ t.grafts.flatMap (GraftedDecoder.nodes T)).Subperm _
  refine List.Subperm.append (List.singleton_subperm_iff.mpr (List.mem_map_of_mem hls)) ?_
  refine (flatSub _).trans (List.Subperm.trans ?_ D.phys.symm.subperm)
  exact ((List.sublist_append_right _ _).trans (List.sublist_append_left _ _)).subperm

/-- **No physical node is a COPY node** (Section 14): the physical nodes are strips, fringe leaves, grafted decoders and
host passages. -/
theorem PhysicalData.physical_ne_copy
    (D : PhysicalData T M s hostIn legs detached physical old root stem fringe items grafts rf) :
    ∀ w ∈ physical, w.1 ≠ .inl T.L.copy := by
  have stripNe : ∀ b : Bool, T.strip b ≠ T.L.copy := fun b => (T.stripDistinct.2 b).1
  have decNe : ∀ b, ∀ l ∈ T.decoders b, l ≠ T.L.copy := fun b l hl => (T.decodersApart b l hl).2.1
  have cornerNe : ∀ b : Bool, T.L.corner b ≠ T.L.copy := by
    intro b
    cases b
    · exact fun h => T.distinct.copyP h.symm
    · exact fun h => T.distinct.copyQ h.symm
  have chainNe : ∀ (b : Bool) (prev : ℕ) (links : List StripLink), ∀ w ∈ linkNodes (T.strip b) prev links,
      w.1 ≠ .inl T.L.copy := by
    intro b prev links w hw
    rw [linkNodes_label _ prev links w hw]
    exact fun h => stripNe b (Sum.inl.inj h)
  have leafNe : ∀ f : FringeLeaf, f.decoder ∈ T.decoders f.shore → ∀ w ∈ FringeLeaf.nodes T f,
      w.1 ≠ .inl T.L.copy := by
    intro f hf w hw
    simp only [FringeLeaf.nodes,List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | hw | rfl
    · exact fun h => decNe _ _ hf (Sum.inl.inj h)
    · exact chainNe _ _ _ w hw
    · exact fun h => cornerNe _ (Sum.inl.inj h)
  intro w hw
  rcases List.mem_append.mp (D.phys.subset hw) with hw' | hw'
  · rcases List.mem_append.mp hw' with hw' | hw'
    · obtain ⟨i,hi,hw'⟩ := List.mem_flatMap.mp hw'
      rcases List.mem_append.mp hw' with hw' | hw'
      · exact chainNe _ _ _ w hw'
      · obtain ⟨f,hf,hw'⟩ := List.mem_flatMap.mp hw'
        exact leafNe f (D.leaves i hi f hf).1 w hw'
    · obtain ⟨g,hg,hw'⟩ := List.mem_flatMap.mp hw'
      simp only [GraftedDecoder.nodes,List.mem_append,List.mem_singleton] at hw'
      rcases hw' with hw' | rfl
      · exact chainNe _ _ _ w hw'
      · exact fun h => decNe _ _ (D.graftWords g hg).1 (Sum.inl.inj h)
  · obtain ⟨g,-,rfl⟩ := List.mem_map.mp hw'
    exact fun h => T.hostPassApart.2.1 (Sum.inl.inj h)

/-- The ribbons of a well-formed drawing have two ports each. -/
theorem Shape.twice (shape : Shape T entrance M s hostIn legs detached physical old) :
    ∀ x ∈ portList s.1.2.2, (portList s.1.2.2).count x = 2 := by
  intro x hx
  obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp hx
  obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
  exact shape.wellFormed.twice _ (shape.wellFormed.ports v hv p hp')

/-- **A graft at a leg of a detached COPY node lies in the drawing with the node.** -/
theorem PhysicalData.graft_sub (shape : Shape T entrance M s hostIn legs detached physical old)
    (D : PhysicalData T M s hostIn legs detached physical old root stem fringe items grafts rf) {ls : List ℕ}
    (hls : ls ∈ detached) {g : GraftedDecoder} (hg : g ∈ grafts) :
    (copyNode T.L ls :: GraftedDecoder.nodes T g).Subperm s.1.2.2 := by
  refine List.Subperm.trans ?_ shape.nodes.symm.subperm
  have gp : (GraftedDecoder.nodes T g).Subperm physical := by
    refine (subperm_flatMap_of_mem _ hg).trans (List.Subperm.trans ?_ D.phys.symm.subperm)
    exact ((List.sublist_append_right _ _).trans (List.sublist_append_left _ _)).subperm
  have : ([copyNode T.L ls] ++ GraftedDecoder.nodes T g).Subperm (detached.map (copyNode T.L) ++ physical) :=
    List.Subperm.append (List.singleton_subperm_iff.mpr (List.mem_map_of_mem hls)) gp
  refine this.trans ?_
  have : (detached.map (copyNode T.L) ++ physical).Sublist
      (M.corners T.L hostIn ++ M.copies T.L legs ++ detached.map (copyNode T.L) ++ physical ++ old) := by
    simp only [List.append_assoc]
    exact ((List.Sublist.append_left (List.sublist_append_left _ _) _).trans (List.sublist_append_right _ _)).trans
      (List.sublist_append_right _ _)
  exact this.subperm

/-- **The stem of a black dart lies in the drawing with the COPY node of a vertex and its corner.** -/
theorem PhysicalData.stem_sub (shape : Shape T entrance M s hostIn legs detached physical old)
    (D : PhysicalData T M s hostIn legs detached physical old root stem fringe items grafts rf) {i : ℕ}
    (hi : i ∈ M.blackDarts) {v : ℕ} (hv : v ∈ M.vertexReps) :
    (copyNode T.L (legs v) :: (linkNodes (T.strip (M.shore i)) (root i) (stem i) ++
      [cornerNode (M.cornerLabel T.L i) (linkEnd (root i) (stem i)) (hostIn i) (hostName (M.name i))])).Subperm
        s.1.2.2 := by
  set cn := cornerNode (M.cornerLabel T.L i) (linkEnd (root i) (stem i)) (hostIn i) (hostName (M.name i)) with hcn
  set cp := copyNode T.L (legs v) with hcp
  set st := linkNodes (T.strip (M.shore i)) (root i) (stem i) with hst
  have cnMem : cn ∈ M.corners T.L hostIn := by
    rw [hcn,D.ends i hi]
    exact List.mem_map_of_mem hi
  have cpMem : cp ∈ M.copies T.L legs := List.mem_map_of_mem hv
  have stSub : st.Subperm physical := by
    have h₁ : st.Subperm (M.blackDarts.flatMap fun j =>
        linkNodes (T.strip (M.shore j)) (root j) (stem j) ++ (fringe j).flatMap (FringeLeaf.nodes T)) :=
      (List.sublist_append_left _ _).subperm.trans (subperm_flatMap_of_mem (fun j =>
        linkNodes (T.strip (M.shore j)) (root j) (stem j) ++ (fringe j).flatMap (FringeLeaf.nodes T)) hi)
    refine h₁.trans (List.Subperm.trans ?_ D.phys.symm.subperm)
    exact ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)).subperm
  have X : ([cn] ++ ([cp] ++ st)).Subperm
      (M.corners T.L hostIn ++ (M.copies T.L legs ++ (detached.map (copyNode T.L) ++ (physical ++ old)))) :=
    List.Subperm.append (List.singleton_subperm_iff.mpr cnMem)
      (List.Subperm.append (List.singleton_subperm_iff.mpr cpMem)
        (stSub.trans ((List.sublist_append_left _ _).trans (List.sublist_append_right _ _)).subperm))
  have perm : (cp :: (st ++ [cn])).Perm ([cn] ++ ([cp] ++ st)) :=
    (List.Perm.cons _ (List.perm_append_singleton _ _)).trans (List.Perm.swap _ _ _)
  refine perm.subperm.trans (X.trans ?_)
  have := shape.nodes.symm.subperm
  simpa only [List.append_assoc] using this

/-- **A vertex of a coloured live map has a black dart.** -/
theorem LiveMap.Coloured.exists_black {M : LiveMap} (col : M.Coloured) {v : ℕ} (hv : v ∈ M.vertexReps) :
    ∃ i ∈ M.blackDarts, M.vertex i = v := by
  obtain ⟨hvd,hvv⟩ := List.mem_filter.mp hv
  have hvc : v < M.count := List.mem_range.mp hvd
  have hvv' : M.vertex v = v := of_decide_eq_true hvv
  by_cases hb : M.black v = true
  · exact ⟨v,(M.mem_blackDarts v).mpr ⟨hvc,hb⟩,hvv'⟩
  · refine ⟨M.rot v,(M.mem_blackDarts _).mpr ⟨col.rotLt v hvc,?_⟩,?_⟩
    · rw [col.black_rot v hvc]
      simpa using hb
    · rw [col.vertex_rot v hvc,hvv']

/-- **The detached COPY nodes are read off the drawing** (Section 42): a node of the drawing of a state on a coloured
live map is a detached COPY node exactly when it is the COPY node of a detached vertex. -/
theorem PhysicalData.isDetachedCopy_iff (shape : Shape T entrance M s hostIn legs detached physical old)
    (D : PhysicalData T M s hostIn legs detached physical old root stem fringe items grafts rf) (col : M.Coloured)
    (apart : ∀ l ∈ T.decoders true, l ∉ T.decoders false) {u : MacroVertex} (hu : u ∈ s.1.2.2) :
    T.isDetachedCopy s.1.2.2 u = true ↔ u ∈ detached.map (copyNode T.L) := by
  have twice := shape.twice
  constructor
  · intro h
    simp only [ReplayTable.isDetachedCopy,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
    obtain ⟨hcopy,hall⟩ := h
    have hu' := shape.nodes.subset hu
    simp only [List.mem_append] at hu'
    rcases hu' with (((hc | hc) | hc) | hc) | hc
    · obtain ⟨i,-,rfl⟩ := List.mem_map.mp hc
      simp only [cornerNode,LiveMap.cornerLabel,Sum.inl.injEq] at hcopy
      split at hcopy
      · exact absurd hcopy.symm T.distinct.copyQ
      · exact absurd hcopy.symm T.distinct.copyP
    · exfalso
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hc
      obtain ⟨i,hi,hvi⟩ := col.exists_black hv
      have hroot : root i ∈ legs v := (D.copyLegs v hv).symm.subset
        (List.mem_map_of_mem (List.mem_filter.mpr ⟨hi,by simp [hvi]⟩))
      have hnone := T.readGraft_corner twice (s := M.shore i) (label := M.cornerLabel T.L i)
        (by unfold LiveMap.cornerLabel; split <;> simp) (D.stem_sub shape hi hv)
        (by rw [ports_copyNode]; exact hroot)
      have := hall (root i) (by rw [ports_copyNode]; exact hroot)
      rw [hnone] at this
      exact absurd this (by simp)
    · exact hc
    · exact absurd hcopy (D.physical_ne_copy u hc)
    · rcases shape.oldNodes u hc with ⟨l,hl,hul⟩ | ⟨recipe,hur,-⟩
      · rw [hul,Sum.inl.injEq] at hcopy
        exact absurd (hcopy ▸ hl) T.physicalLabels.1
      · rw [hur] at hcopy
        exact (Sum.inr_ne_inl hcopy).elim
  · intro h
    obtain ⟨ls,hls,rfl⟩ := List.mem_map.mp h
    simp only [ReplayTable.isDetachedCopy,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
    refine ⟨rfl,fun e he => ?_⟩
    rw [ports_copyNode] at he
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp (D.roots.subset (List.mem_flatten.mpr ⟨ls,hls,he⟩))
    rw [T.readGraft_graft twice apart (D.graft_sub shape hls hg) (by rw [ports_copyNode]; exact he)
      (D.graftWords g hg).1]
    rfl

/-- **The tree read at a detached COPY node is the tree of the grafts of the clause at its legs** (Lemma 14.22). -/
theorem PhysicalData.readTree_eq (shape : Shape T entrance M s hostIn legs detached physical old)
    (D : PhysicalData T M s hostIn legs detached physical old root stem fringe items grafts rf)
    (apart : ∀ l ∈ T.decoders true, l ∉ T.decoders false) {ls : List ℕ} (hls : ls ∈ detached) :
    T.readTree s.1.2.2 (copyNode T.L ls) = RootTree.ofGrafts grafts ls := by
  have twice := shape.twice
  have roots0 : detached.flatten.Perm (grafts.map GraftedDecoder.root) := D.roots
  have ndRoots : (grafts.map GraftedDecoder.root).Nodup := D.graftLegs.sublist (roots_sublist grafts)
  have readAt : ∀ e ∈ ls, T.readGraft s.1.2.2 (copyNode T.L ls) e = grafts.find? fun g => decide (g.root = e) := by
    intro e he
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp (roots0.subset (List.mem_flatten.mpr ⟨ls,hls,he⟩))
    rw [T.readGraft_graft twice apart (D.graft_sub shape hls hg) (by rw [ports_copyNode]; exact he)
      (D.graftWords g hg).1]
    have hsome : (grafts.find? fun g' => decide (g'.root = g.root)).isSome := List.find?_isSome.mpr ⟨g,hg,by simp⟩
    obtain ⟨g',hg'⟩ := Option.isSome_iff_exists.mp hsome
    have hr : g'.root = g.root := by simpa using List.find?_some hg'
    rw [hg',List.inj_on_of_nodup_map ndRoots (List.mem_of_find?_eq_some hg') hg hr]
  have hgrafts : ls.filterMap (T.readGraft s.1.2.2 (copyNode T.L ls)) =
      ls.filterMap fun e => grafts.find? fun g => decide (g.root = e) := List.filterMap_congr rfl readAt
  simp only [ReplayTable.readTree,RootTree.ofGrafts,ports_copyNode,hgrafts,RootTree.mk.injEq,and_true]
  cases hh : (ls.filterMap fun e => grafts.find? fun g => decide (g.root = e)).head? with
  | none =>
      have nil : ls = [] := by
        rw [List.head?_eq_none_iff,List.filterMap_eq_nil_iff] at hh
        refine List.eq_nil_iff_forall_not_mem.mpr fun e he => ?_
        obtain ⟨g,hg,rfl⟩ := List.mem_map.mp (roots0.subset (List.mem_flatten.mpr ⟨ls,hls,he⟩))
        have := hh g.root he
        rw [List.find?_eq_none] at this
        exact this g hg (by simp)
      subst nil
      have hnone : (grafts.find? fun _ => false) = none := List.find?_eq_none.mpr fun _ _ => by simp
      simp [hnone]
  | some ga =>
      obtain ⟨tl,htl⟩ := List.head?_eq_some_iff.mp hh
      have gaMem : ga ∈ ls.filterMap fun e => grafts.find? fun g => decide (g.root = e) := by
        rw [htl]
        exact List.mem_cons_self
      obtain ⟨e,he,hge⟩ := List.mem_filterMap.mp gaMem
      have gaG : ga ∈ grafts := List.mem_of_find?_eq_some hge
      have gaR : ga.root ∈ ls := by
        have : ga.root = e := by simpa using List.find?_some hge
        rw [this]
        exact he
      have hsome : (grafts.find? fun g => decide (g.root ∈ ls)).isSome :=
        List.find?_isSome.mpr ⟨ga,gaG,by simpa using gaR⟩
      obtain ⟨gb,hgb⟩ := Option.isSome_iff_exists.mp hsome
      rw [hgb]
      simp only [Option.map_some,Option.getD_some]
      exact D.graftShores ls hls ga gaG gb (List.mem_of_find?_eq_some hgb) gaR (by simpa using List.find?_some hgb)

/-- **With no detached node and no live dart, a state has no physical node** (Section 42): the physical nodes are the
stems, fringe leaves and host passages of the black darts and the grafts at the detached COPY nodes. -/
theorem Shape.physical_nil (shape : Shape T entrance M s hostIn legs [] physical old) (empty : M.count = 0) :
    physical = [] := by
  obtain ⟨root,stem,fringe,items,grafts,rf,D⟩ := shape.physicalClause
  have hnone : M.darts = [] := by simp [LiveMap.darts,empty]
  have noBlack : M.blackDarts = [] := by simp [LiveMap.blackDarts,hnone]
  have noGrafts : grafts = [] := by
    have h := D.roots
    simp only [List.flatten_nil] at h
    exact List.map_eq_nil_iff.mp (List.nil_perm.mp h)
  have h := D.phys
  simp only [noBlack,noGrafts,List.flatMap_nil,List.nil_append,List.map_nil,List.append_nil] at h
  exact List.perm_nil.mp h

end Read

/-! ## The retirement of all detached trees -/

section RetireAll

variable [DecidableEq K]

variable (T) in
/-- **One retirement step** (for Lemma 14.13): the first detached COPY node of the drawing is deleted when it has
no leg, and otherwise the tree read at it is retired with the first vacuum of its shore passing the range test, the
strand word read on its first leg, and the island labels of the table on the coupons of the owner. -/
def ReplayTable.retireStep (X : T.FoldedExtraction) (I : ∀ b, T.IslandCompletion X b) (s : MacroState) :
    Option MacroState :=
  match s.1.2.2.find? (T.isDetachedCopy s.1.2.2) with
  | none => none
  | some u =>
    match u.2.map Prod.fst with
    | [] => some (T.deleteBareState s)
    | ℓ :: _ =>
      ((T.readTree s.1.2.2 u).chooseVacuum (I (T.readTree s.1.2.2 u).shore) (macroWord s.1)).map fun ω =>
        T.retireState T.islandLabel s (T.readTree s.1.2.2 u) (X.vacLetter ω)
          ((I (T.readTree s.1.2.2 u).shore).chartRaw ω) ω ℓ

variable (T) in
/-- **At most `n` retirement steps**, stopping when no detached COPY node is left. -/
def ReplayTable.retireRun (X : T.FoldedExtraction) (I : ∀ b, T.IslandCompletion X b) : ℕ → MacroState → MacroState
  | 0, s => s
  | n+1, s =>
    match T.retireStep X I s with
    | none => s
    | some s' => ReplayTable.retireRun X I n s'

variable (T) in
/-- **The retirement of a state** (for Lemma 14.13): one retirement step for each node of its drawing at most. -/
def ReplayTable.retireAll (X : T.FoldedExtraction) (I : ∀ b, T.IslandCompletion X b) (s : MacroState) : MacroState :=
  T.retireRun X I s.1.2.2.length s

/-- **One retirement step on a state that writes the live map** (Lemma 14.22): on a coloured live
map, with the candidates of
the islands and no decoder label of both shores, there is no step when no vertex is detached. Otherwise the first
detached COPY node of the drawing is the COPY node of a detached vertex: the step deletes it when it has no leg, and
otherwise retires the tree of the grafts at its legs, a root tree of the drawing, with a vacuum of its shore whose
current contains the individual range of its island state, the strand word read on its first leg. -/
theorem ReplayTable.retireStep_spec {X : T.FoldedExtraction} (ι : K →+* ℂ) (hι : ∀ a, ι (star a) = star (ι a))
    (I : ∀ b, T.IslandCompletion X b) (cand : ∀ b, T.IslandCandidates X b (I b))
    (apart : ∀ l ∈ T.decoders true, l ∉ T.decoders false) {entrance : MacroState} {M : LiveMap} (col : M.Coloured)
    {s : MacroState} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ} {detached : List (List ℕ)} {physical old : List MacroVertex}
    (shape : Shape T entrance M s hostIn legs detached physical old) :
    (detached = [] ∧ T.retireStep X I s = none) ∨
      ([] ∈ detached ∧ T.retireStep X I s = some (T.deleteBareState s)) ∨
      ∃ (t : RootTree) (ω ℓ : ℕ), t.legs ∈ detached ∧ ℓ ∈ t.legs ∧ t.Good T (macroWord s.1) ∧
        (t.nodes T).Subperm s.1.2.2 ∧ ω ∈ T.vacua t.shore ∧
        IslandRangeConj T X t.shore (I t.shore).chart ω (t.portWord (macroWord s.1)) (t.state T (macroWord s.1)) ∧
        T.retireStep X I s = some (T.retireState T.islandLabel s t (X.vacLetter ω) ((I t.shore).chartRaw ω) ω ℓ) := by
  obtain ⟨root,stem,fringe,items,grafts,rf,D⟩ := shape.physicalClause
  by_cases hnil : detached = []
  · subst hnil
    refine Or.inl ⟨rfl,?_⟩
    have hnone : s.1.2.2.find? (T.isDetachedCopy s.1.2.2) = none := by
      rw [List.find?_eq_none]
      intro u hu hd
      have := (D.isDetachedCopy_iff shape col apart hu).mp hd
      simp at this
    unfold ReplayTable.retireStep
    rw [hnone]
  · obtain ⟨ls₀,hls₀⟩ := List.exists_mem_of_ne_nil detached hnil
    have u₀In : copyNode T.L ls₀ ∈ s.1.2.2 := shape.nodes.symm.subset
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hls₀))))
    have hsome : (s.1.2.2.find? (T.isDetachedCopy s.1.2.2)).isSome :=
      List.find?_isSome.mpr ⟨_,u₀In,(D.isDetachedCopy_iff shape col apart u₀In).mpr (List.mem_map_of_mem hls₀)⟩
    obtain ⟨u,hfind⟩ := Option.isSome_iff_exists.mp hsome
    have uIn : u ∈ s.1.2.2 := List.mem_of_find?_eq_some hfind
    obtain ⟨ls,hls,rfl⟩ := List.mem_map.mp
      ((D.isDetachedCopy_iff shape col apart uIn).mp (List.find?_some hfind))
    cases ls with
    | nil =>
        refine Or.inr (Or.inl ⟨hls,?_⟩)
        unfold ReplayTable.retireStep
        rw [hfind]
        rfl
    | cons ℓ ls' =>
        obtain ⟨good,sub⟩ := D.ofGrafts_good shape hls (List.cons_ne_nil ℓ ls')
        obtain ⟨ω,hω,hvac,range⟩ := RootTree.chooseVacuum_spec ι hι
          (t := RootTree.ofGrafts grafts (ℓ :: ls')) (I _) (cand _) good
        have hread := D.readTree_eq shape apart hls
        refine Or.inr (Or.inr ⟨RootTree.ofGrafts grafts (ℓ :: ls'),ω,ℓ,hls,List.mem_cons_self,good,sub,hvac,range,?_⟩)
        unfold ReplayTable.retireStep
        rw [hfind]
        simp only [ports_copyNode]
        rw [hread,hω,Option.map_some]

/-- **The retirement of the detached trees writes the live map** (Lemmas 14.22 and 14.23): for a state on a coloured
live map, in a field with a star-compatible embedding into `ℂ`, with the candidates of the islands and with no decoder
label of both shores, as many retirement steps as detached nodes give a state that writes the same live map with no
detached node and has the value of the state. -/
theorem ReplayTable.retireRun_shape {X : T.FoldedExtraction} (ι : K →+* ℂ) (hι : ∀ a, ι (star a) = star (ι a))
    (I : ∀ b, T.IslandCompletion X b) (cand : ∀ b, T.IslandCandidates X b (I b)) (cubes : T.OldWordCubes)
    (apart : ∀ l ∈ T.decoders true, l ∉ T.decoders false) (entrance : MacroState) (M : LiveMap) (col : M.Coloured)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) :
    ∀ (n : ℕ) (detached : List (List ℕ)) (s : MacroState) (physical old : List MacroVertex), detached.length ≤ n →
      Shape T entrance M s hostIn legs detached physical old →
      ∃ physical' old', Shape T entrance M (T.retireRun X I n s) hostIn legs [] physical' old' ∧
        stateDenote T.alphabet (T.retireRun X I n s) = stateDenote T.alphabet s := by
  intro n
  induction n with
  | zero =>
      intro detached s physical old hlen shape
      obtain rfl : detached = [] := List.eq_nil_of_length_eq_zero (by omega)
      exact ⟨physical,old,shape,rfl⟩
  | succ n ih =>
      intro detached s physical old hlen shape
      rcases ReplayTable.retireStep_spec ι hι I cand apart col shape with
        ⟨rfl,step⟩ | ⟨hnil,step⟩ | ⟨t,ω,ℓ,tLegs,hℓ,good,sub,hω,range,step⟩
      · refine ⟨physical,old,?_,?_⟩
        · simp only [ReplayTable.retireRun,step]
          exact shape
        · simp only [ReplayTable.retireRun,step]
      · obtain ⟨shape',value⟩ := T.deleteBare_shape entrance M s hostIn legs detached physical old shape hnil
        have hlen' : (detached.erase []).length ≤ n := by
          rw [List.length_erase_of_mem hnil]
          omega
        obtain ⟨physical',old',h₁,h₂⟩ := ih _ _ _ _ hlen' shape'
        simp only [ReplayTable.retireRun,step]
        exact ⟨physical',old',h₁,h₂.trans value⟩
      · obtain ⟨shape',value⟩ := T.retireState_shape entrance M s hostIn legs detached physical old shape t (I _)
          cubes tLegs good sub hℓ hω range
        have hlen' : (detached.erase t.legs).length ≤ n := by
          rw [List.length_erase_of_mem tLegs]
          omega
        obtain ⟨physical',old',h₁,h₂⟩ := ih _ _ _ _ hlen' shape'
        simp only [ReplayTable.retireRun,step]
        exact ⟨physical',old',h₁,h₂.trans value⟩

/-- **The retirement of the detached trees gives a written state** (Lemmas 14.22 and 14.23): under the hypotheses of
`ReplayTable.retireRun_shape`, the retirement of a state that writes the live map with detached trees writes it with no
detached node, its physical nodes vanish once no dart is left, and it has the value of the state. -/
theorem ReplayTable.retireAll_denotes {X : T.FoldedExtraction} (ι : K →+* ℂ) (hι : ∀ a, ι (star a) = star (ι a))
    (I : ∀ b, T.IslandCompletion X b) (cand : ∀ b, T.IslandCandidates X b (I b)) (cubes : T.OldWordCubes)
    (apart : ∀ l ∈ T.decoders true, l ∉ T.decoders false) {entrance : MacroState} {M : LiveMap} (col : M.Coloured)
    {s : MacroState} (h : StateWithDetached T entrance M s) :
    StateDenotes T entrance M (T.retireAll X I s) ∧
      stateDenote T.alphabet (T.retireAll X I s) = stateDenote T.alphabet s := by
  obtain ⟨hostIn,legs,detached,physical,old,shape⟩ := h
  have hlen : detached.length ≤ s.1.2.2.length := by
    have sub : (detached.map (copyNode T.L)).Subperm s.1.2.2 := by
      refine List.Subperm.trans ?_ shape.nodes.symm.subperm
      have : (detached.map (copyNode T.L)).Sublist
          (M.corners T.L hostIn ++ M.copies T.L legs ++ detached.map (copyNode T.L) ++ physical ++ old) :=
        (List.sublist_append_right _ _).trans ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))
      exact this.subperm
    simpa using sub.length_le
  obtain ⟨physical',old',shape',value⟩ := T.retireRun_shape ι hι I cand cubes apart entrance M col hostIn legs
    s.1.2.2.length detached s physical old hlen shape
  exact ⟨⟨hostIn,legs,physical',old',shape',shape'.physical_nil⟩,value⟩

end RetireAll

end SymPlGH.Record.Direct
