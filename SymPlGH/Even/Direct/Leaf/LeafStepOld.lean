module

public import SymPlGH.Even.Direct.Leaf.LeafStepPlanar
public import SymPlGH.Even.Direct.StemOpposite
public import SymPlGH.Even.Direct.OppositeSweep
public import SymPlGH.Even.Direct.SweepReplay
public import SymPlGH.Even.Direct.Bigon.BigonOldSteps
public import SymPlGH.Even.Direct.OldBasedSteps
public import SymPlGH.Even.Direct.StepReplayClear
public import SymPlGH.Even.Direct.Leaf.LeafPetalOldNodes

/-!
# The steps of the black leaf petal on the old ribbons

Lemmas 14.7, 14.9 and 14.23. The steps of the writers
of the black leaf petal that the bigon move does not have keep the clauses on the old ribbons: their non-physical
nodes are those before, renamed (`oldSteps_dropChain`, `oldSteps_graftAfter`, `oldSteps_deleteLoop`, ...); every
ribbon of old letters keeps a word based at the source one (`OldBased.dropChain`, `OldBased.graftAfter`, ...) and a
port with each flag (`dropChain_opposite`, `graftAfter_opposite`, ...); and labelled words that reproduce the ribbons of
old letters before a step still do so after it, with the events of the step (`ReplaysOn.dropChain`,
`replaysOn_graftAfter`, ...). The contraction of a chain at a COPY node of one leg merges the second `Y` ribbon of
every strip into the first, which receives its port of the other flag; a graft cuts the wire of the strip of `A`, and
the cut piece `y_m` has its two ends at the strip of `A` and at the new strip of the leaf.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-! ## The contraction of a chain at a COPY node of one leg -/

/-- Dropping a chain writes junctions on old words with the chain merge renaming. -/
theorem oldSteps_dropChain (ws : WordProgram) (e₀ : ℕ) (m : Macro) (s : Bool) (r₀ : ℕ) (links : List StripLink) :
    T.OldSteps ws e₀ (mergeRename (chainPairs links)) m (T.dropChain m s r₀ links) :=
  OldSteps.of_adds T (AddsOldJunctions.of_rename T (T.nonPhys_dropChain m s r₀ links)) rfl

variable {T}

/-- **The contraction of a chain keeps the based words of the old ribbons.** -/
theorem OldBased.dropChain {m : Macro} (based : T.OldBased m) (s : Bool) (r₀ : ℕ) (links : List StripLink) :
    T.OldBased (T.dropChain m s r₀ links) := fun e he old =>
  based.mergeRegion (copyNode T.L [r₀] :: linkNodes (T.strip s) r₀ links) (linkLegs r₀ links).dropLast
    (chainPairs links) e he old

/-- **The contraction of a chain keeps the replay**: it keeps every remaining name with its word. -/
theorem ReplaysOn.dropChain {m : Macro} {L : ℕ → LabelledWord} (rep : ReplaysOn T.oldLetters m L) (s : Bool) (r₀ : ℕ)
    (links : List StripLink) : ReplaysOn T.oldLetters (T.dropChain m s r₀ links) L := fun e he old =>
  rep.mergeRegion (copyNode T.L [r₀] :: linkNodes (T.strip s) r₀ links) (linkLegs r₀ links).dropLast
    (chainPairs links) e he old

variable (T)

/-- **The contraction of a chain keeps the two ends of the old ribbons** (Section 14): a first `Y` ribbon
loses its `false` port in the strip and receives the `false` port of the second; every other surviving ribbon of old
letters keeps both ports; the legs carry the strand letter, which is not old. -/
theorem dropChain_opposite (m : Macro) (wf : m.WellFormed) (s : Bool) (r₀ : ℕ) (links : List StripLink)
    (X : List MacroVertex) (hn : m.2.2.Perm ((copyNode T.L [r₀] :: linkNodes (T.strip s) r₀ links) ++ X))
    (nd : (linkLegs r₀ links ++ chainYs links).Nodup)
    (cw : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand s) r₀ links)
    (opp : OldOpposite T.oldLetters m) :
    OldOpposite T.oldLetters (T.dropChain m s r₀ links) := by
  set R := copyNode T.L [r₀] :: linkNodes (T.strip s) r₀ links with hR
  set I := (linkLegs r₀ links).dropLast with hI
  set ρ := mergeRename (chainPairs links) with hρ
  set Y₁ := links.map fun l => l.1 with hY₁
  set Y₂ := links.map fun l => l.2.1 with hY₂
  have ys : (chainYs links).Perm (Y₁ ++ Y₂) := by
    rw [List.perm_iff_count]; intro y
    have := count_flatMap_pair links y
    simp only [chainYs,List.count_append] at this ⊢
    exact this
  have nd' : (linkLegs r₀ links ++ (Y₁ ++ Y₂)).Nodup := (List.Perm.append_left _ ys).nodup_iff.mp nd
  obtain ⟨-,ndY,disjLY⟩ := List.nodup_append.mp nd'
  obtain ⟨ndY₁,ndY₂,disjY⟩ := List.nodup_append.mp ndY
  have pairsNd : ((chainPairs links).map Prod.fst ++ (chainPairs links).map Prod.snd).Nodup := by
    simp only [chainPairs,List.map_map,Function.comp_def]
    exact ndY
  have hS : (chainPairs links).map Prod.snd = Y₂ := by simp [chainPairs,hY₂,Function.comp_def]
  -- the nodes kept and their ports
  have kept : ∀ v ∈ X, renameNode ρ v ∈ (T.dropChain m s r₀ links).2.2 := by
    intro v hv
    have p := eraseAll_perm R hn
    rw [eraseAll_append_left] at p
    exact List.mem_append_left _ (List.mem_map.mpr ⟨v,p.symm.subset hv,rfl⟩)
  have lift : ∀ q ∈ X.flatMap Prod.snd, (ρ q.1,q.2) ∈ (T.dropChain m s r₀ links).2.2.flatMap Prod.snd := by
    intro q hq
    obtain ⟨v,hv,hqv⟩ := List.mem_flatMap.mp hq
    exact List.mem_flatMap.mpr ⟨_,kept v hv,List.mem_map.mpr ⟨q,hqv,rfl⟩⟩
  have toX : ∀ q ∈ m.2.2.flatMap Prod.snd, q ∉ R.flatMap Prod.snd → q ∈ X.flatMap Prod.snd := by
    intro q hq hR'
    have := (hn.flatMap_right Prod.snd).subset hq
    rw [List.flatMap_append] at this
    exact (List.mem_append.mp this).resolve_left hR'
  have regionPorts : ∀ q ∈ R.flatMap Prod.snd,
      (q.2 = true → q.1 ∈ Y₂) ∧ (q.2 = false → q.1 ∈ linkLegs r₀ links ∨ q.1 ∈ Y₁) := by
    intro q hq
    rw [hR,List.flatMap_cons,List.mem_append] at hq
    rcases hq with hq | hq
    · simp only [copyNode,List.map_cons,List.map_nil,List.mem_singleton] at hq
      subst hq; simp [head_mem_linkLegs]
    · exact linkNodes_portFlags (T.strip s) r₀ links q hq
  intro e he hold
  have he' : e ∈ (m.mergeRegion R I (chainPairs links)).2.1.map Prod.fst := he
  obtain ⟨heM,heI,heS⟩ := (Macro.mem_names_mergeRegion _ _ _ _ e).mp he'
  have hw : macroWord (T.dropChain m s r₀ links) e = macroWord m e :=
    Macro.macroWord_mergeRegion m R I (chainPairs links) e heI heS
  rw [hw] at hold
  obtain ⟨of,ot⟩ := opp e heM hold
  have ρe : ρ e = e := mergeRename_off_snd _ e heS
  have heY₂ : e ∉ Y₂ := fun h => heS (by rw [hS]; exact h)
  by_cases heL : e ∈ linkLegs r₀ links
  · have := hold _ (by rw [cw.1 e heL]; exact List.mem_cons_self)
    exact absurd this (T.strand_notOld s)
  by_cases heY : e ∈ Y₁
  · -- a first `Y` ribbon
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp heY
    have tX : (l.1,true) ∈ X.flatMap Prod.snd := toX _ ot fun h => heY₂ ((regionPorts _ h).1 rfl)
    have y₂In : l.2.1 ∈ m.2.1.map Prod.fst := by
      obtain ⟨v,hv,hp⟩ := linkNodes_y₂ (T.strip s) r₀ links l hl
      have hv : v ∈ R := List.mem_cons_of_mem _ hv
      have := wf.ports v (hn.symm.subset (List.mem_append_left _ hv)) _ hp
      simpa [Macro.ribbonNames] using this
    have y₂old : ∀ x ∈ macroWord m l.2.1, x.1 ∈ T.oldLetters := by
      rw [(cw.2 l hl).1]; exact hold
    have fX : (l.2.1,false) ∈ X.flatMap Prod.snd := toX _ (opp _ y₂In y₂old).1 fun h => by
      rcases (regionPorts _ h).2 rfl with h | h
      · exact disjLY _ h _ (List.mem_append_right _ (List.mem_map_of_mem hl)) rfl
      · exact disjY _ h _ (List.mem_map_of_mem hl) rfl
    have ρy₂ : ρ l.2.1 = l.1 := mergeRename_snd _ pairsNd (l.1,l.2.1)
      (List.mem_map_of_mem (f := fun l : StripLink => (l.1,l.2.1)) hl)
    refine ⟨?_,?_⟩
    · have := lift _ fX; rwa [ρy₂] at this
    · have := lift _ tX; rwa [ρe] at this
  · -- every other ribbon keeps both ports
    have notR : ∀ f, (e,f) ∉ R.flatMap Prod.snd := by
      intro f h
      cases f
      · rcases (regionPorts _ h).2 rfl with h | h
        · exact heL h
        · exact heY h
      · exact heY₂ ((regionPorts _ h).1 rfl)
    refine ⟨?_,?_⟩
    · have := lift _ (toX _ of (notR false)); rwa [ρe] at this
    · have := lift _ (toX _ ot (notR true)); rwa [ρe] at this

/-! ## The deletion of a corner on its own host loop -/

/-- Deleting a loop writes junctions on old words without renaming. -/
theorem oldSteps_deleteLoop (ws : WordProgram) (e₀ : ℕ) (m : Macro) (s : Bool) (ℓA h : ℕ) (ox : List ℕ) :
    T.OldSteps ws e₀ (fun x => x) m (T.deleteLoop m s ℓA h ox) :=
  OldSteps.of_adds T (AddsOldJunctions.of_eq T [] (by rw [T.nonPhys_deleteLoop,List.append_nil])
    fun _ hv => absurd hv List.not_mem_nil) rfl

/-- Deleting a lone corner does not change the non-physical nodes. -/
theorem nonPhys_deleteLoneCorner (m : Macro) (s : Bool) (ℓA h : ℕ) :
    T.nonPhys (T.deleteLoneCorner m s ℓA h).2.2 = T.nonPhys m.2.2 := by
  unfold deleteLoneCorner
  rw [T.nonPhys_replaceRegion _ _ _ _ _ (by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact T.physNode_copy _
    · exact T.physNode_corner _ _ _ _),T.nonPhys_nil,List.append_nil]

/-- Deleting a lone corner writes junctions on old words without renaming. -/
theorem oldSteps_deleteLoneCorner (ws : WordProgram) (e₀ : ℕ) (m : Macro) (s : Bool) (ℓA h : ℕ) :
    T.OldSteps ws e₀ (fun x => x) m (T.deleteLoneCorner m s ℓA h) :=
  OldSteps.of_adds T (AddsOldJunctions.of_eq T [] (by rw [T.nonPhys_deleteLoneCorner,List.append_nil])
    fun _ hv => absurd hv List.not_mem_nil) rfl

variable {T}

/-- Deleting a loop keeps the state based on old words. -/
theorem OldBased.deleteLoop {m : Macro} (based : T.OldBased m) (s : Bool) (ℓA h : ℕ) (ox : List ℕ) :
    T.OldBased (T.deleteLoop m s ℓA h ox) :=
  based.replaceRegion _ _ _ [] fun _ hp => absurd hp List.not_mem_nil

/-- Deleting a lone corner keeps the state based on old words. -/
theorem OldBased.deleteLoneCorner {m : Macro} (based : T.OldBased m) (s : Bool) (ℓA h : ℕ) :
    T.OldBased (T.deleteLoneCorner m s ℓA h) :=
  based.replaceRegion _ _ _ [] fun _ hp => absurd hp List.not_mem_nil

/-- Deleting a loop keeps the replay on old letters. -/
theorem ReplaysOn.deleteLoop {m : Macro} {L : ℕ → LabelledWord} (rep : ReplaysOn T.oldLetters m L) (s : Bool)
    (ℓA h : ℕ) (ox : List ℕ) : ReplaysOn T.oldLetters (T.deleteLoop m s ℓA h ox) L :=
  rep.replaceRegion_nil _ _ _

/-- Deleting a lone corner keeps the replay on old letters. -/
theorem ReplaysOn.deleteLoneCorner {m : Macro} {L : ℕ → LabelledWord} (rep : ReplaysOn T.oldLetters m L) (s : Bool)
    (ℓA h : ℕ) : ReplaysOn T.oldLetters (T.deleteLoneCorner m s ℓA h) L :=
  rep.replaceRegion_nil _ _ _

variable (T)

/-- **The deletion of a corner on its own host loop keeps the two ends of the old ribbons**: its region carries only
the corner leg, the host ribbon and the other legs of the COPY node. -/
theorem oldOpposite_deleteLoop (m : Macro) (opp : OldOpposite T.oldLetters m) (s : Bool) (ℓA h : ℕ) (ox : List ℕ)
    (sub : [copyNode T.L (ℓA :: ox),cornerNode (T.L.corner s) ℓA h h].Subperm m.2.2) :
    OldOpposite T.oldLetters (T.deleteLoop m s ℓA h ox) := by
  unfold deleteLoop
  refine opp.replaceRegion _ _ _ [] sub (fun q hq hI _ => ?_) (fun e he => absurd he List.not_mem_nil)
  simp only [copyNode,cornerNode,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append,List.map_cons,
    List.mem_cons,List.mem_map,List.not_mem_nil,or_false] at hq
  rcases hq with (rfl | ⟨o,ho,rfl⟩) | (rfl | rfl | rfl)
  · exact absurd (by simp) hI
  · simp [copyNode,ho]
  · exact absurd (by simp) hI
  · exact absurd (by simp) hI
  · exact absurd (by simp) hI

/-- **The deletion of a lone corner with its COPY node keeps the two ends of the old ribbons**: its region carries only
the corner leg and the host ribbon. -/
theorem oldOpposite_deleteLoneCorner (m : Macro) (opp : OldOpposite T.oldLetters m) (s : Bool) (ℓA h : ℕ)
    (sub : [copyNode T.L [ℓA],cornerNode (T.L.corner s) ℓA h h].Subperm m.2.2) :
    OldOpposite T.oldLetters (T.deleteLoneCorner m s ℓA h) := by
  unfold deleteLoneCorner
  refine opp.replaceRegion _ _ _ [] sub (fun q hq hI _ => ?_) (fun e he => absurd he List.not_mem_nil)
  simp only [copyNode,cornerNode,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append,List.map_cons,
    List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> exact absurd (by simp) hI

/-! ## The grafts -/

/-- **Every crossing of a grafted leaf is a port of its nodes with the opposite flag.** -/
theorem graftNodes_crossPorts (f : FringeLeaf) (y y' g : ℕ) :
    ∀ c ∈ leafCrossings f.input (f.links ++ [(y,y',g,true)]),
      (c.1,!c.2) ∈ (T.graftNodes f y y' g).flatMap Prod.snd := by
  intro c hc
  have inChain : ∀ p, (∃ v ∈ linkNodes (T.strip f.shore) f.leg (f.links ++ [(y,y',g,true)]), p ∈ v.2) →
      p ∈ (T.graftNodes f y y' g).flatMap Prod.snd := fun p ⟨v,hv,hp⟩ =>
    List.mem_flatMap.mpr ⟨v,List.mem_cons_of_mem _ hv,hp⟩
  rcases leafCrossings_cases f.input (f.links ++ [(y,y',g,true)]) c hc with rfl | ⟨l,hl,rfl | rfl⟩
  · exact List.mem_flatMap.mpr ⟨_,List.mem_cons_self,by simp [decoderNode]⟩
  · exact inChain _ (linkNodes_y₁ _ _ _ l hl)
  · exact inChain _ (linkNodes_y₂ _ _ _ l hl)

/-- The graft nodes are physical. -/
theorem graftNodes_phys (f : FringeLeaf) (y y' g : ℕ) (dec : f.decoder ∈ T.decoders f.shore) :
    ∀ v ∈ T.graftNodes f y y' g, T.physNode v = true := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact T.physNode_decoder _ _ _ _ dec
  · exact T.physNode_linkNodes _ _ _ v hv

/-- Grafting after a plane does not change the non-physical nodes. -/
theorem nonPhys_graftAfter (m : Macro) (s : Bool) (f : FringeLeaf) (ℓA nA y₁ y₂ ym hin hmid hout g : ℕ)
    (others : List ℕ) (dec : f.decoder ∈ T.decoders f.shore) :
    T.nonPhys (T.graftAfter m s f ℓA nA y₁ y₂ ym hin hmid hout g others).2.2 = T.nonPhys m.2.2 := by
  unfold graftAfter
  rw [T.nonPhys_replaceRegion _ _ _ _ _ (by
    intro v hv
    simp only [graftAfterOld,List.mem_cons] at hv
    rcases hv with rfl | rfl | rfl | hv
    · exact T.physNode_copy _
    · exact T.physNode_strip _ _ _ _ _
    · exact T.physNode_corner _ _ _ _
    · exact T.physNode_leaf f dec v hv),T.nonPhys_of_phys (T.graftAfterNew s f ℓA nA y₁ y₂ ym hin hout g others) (by
    intro v hv
    simp only [graftAfterNew,List.mem_cons] at hv
    rcases hv with rfl | rfl | rfl | hv
    · exact T.physNode_copy _
    · exact T.physNode_strip _ _ _ _ _
    · exact T.physNode_corner _ _ _ _
    · exact T.graftNodes_phys f _ _ _ dec v hv),List.append_nil]

/-- Grafting after a plane writes junctions on old words without renaming. -/
theorem oldSteps_graftAfter (ws : WordProgram) (e₀ : ℕ) (m : Macro) (s : Bool) (f : FringeLeaf)
    (ℓA nA y₁ y₂ ym hin hmid hout g : ℕ) (others : List ℕ) (dec : f.decoder ∈ T.decoders f.shore) :
    T.OldSteps ws e₀ (fun x => x) m (T.graftAfter m s f ℓA nA y₁ y₂ ym hin hmid hout g others) :=
  OldSteps.of_adds T (AddsOldJunctions.of_eq T [] (by
    rw [T.nonPhys_graftAfter m s f ℓA nA y₁ y₂ ym hin hmid hout g others dec,List.append_nil])
    fun _ hv => absurd hv List.not_mem_nil) rfl

/-- Grafting before a plane writes junctions on old words without renaming. -/
theorem oldSteps_graftBefore (ws : WordProgram) (e₀ : ℕ) (m : Macro) (s : Bool) (f : FringeLeaf)
    (ℓA nA y₁ y₂ ym hin hmid hout g : ℕ) (others : List ℕ) (dec : f.decoder ∈ T.decoders f.shore) :
    T.OldSteps ws e₀ (fun x => x) m (T.graftBefore m s f ℓA nA y₁ y₂ ym hin hmid hout g others) :=
  OldSteps.of_adds T (AddsOldJunctions.of_eq T [] (by
    rw [T.nonPhys_graftBefore m s f ℓA nA y₁ y₂ ym hin hmid hout g others dec,List.append_nil])
    fun _ hv => absurd hv List.not_mem_nil) rfl

variable {T}

/-- **A graft keeps the based words of the old ribbons**: its fresh ribbons read words of ribbons of the drawing. -/
theorem OldBased.graftAfter {m : Macro} (based : T.OldBased m) (s : Bool) (f : FringeLeaf)
    (ℓA nA y₁ y₂ ym hin hmid hout g : ℕ) (others : List ℕ)
    (inM : ∀ x ∈ nA :: ℓA :: y₁ :: linkLegs f.leg f.links, x ∈ m.2.1.map Prod.fst) :
    T.OldBased (T.graftAfter m s f ℓA nA y₁ y₂ ym hin hmid hout g others) :=
  based.replaceRegion _ _ _ _ fun p hp => by
    unfold graftFresh at hp
    simp only [List.mem_append,List.mem_cons,List.mem_map,List.not_mem_nil,or_false] at hp
    rcases hp with ((rfl | rfl | rfl) | ⟨x,hx,rfl⟩) | rfl
    · exact based.address (inM _ (by simp))
    · exact based.address (inM _ (by simp))
    · exact based.address (inM _ (by simp))
    · exact based.address (inM _ (by simp [hx]))
    · exact based.address (inM _ (by simp [head_mem_linkLegs]))

/-- Grafting before a plane keeps the state based on old words. -/
theorem OldBased.graftBefore {m : Macro} (based : T.OldBased m) (s : Bool) (f : FringeLeaf)
    (ℓA nA y₁ y₂ ym hin hmid hout g : ℕ) (others : List ℕ)
    (inM : ∀ x ∈ nA :: ℓA :: y₂ :: linkLegs f.leg f.links, x ∈ m.2.1.map Prod.fst) :
    T.OldBased (T.graftBefore m s f ℓA nA y₁ y₂ ym hin hmid hout g others) :=
  based.replaceRegion _ _ _ _ fun p hp => by
    unfold graftFresh at hp
    simp only [List.mem_append,List.mem_cons,List.mem_map,List.not_mem_nil,or_false] at hp
    rcases hp with ((rfl | rfl | rfl) | ⟨x,hx,rfl⟩) | rfl
    · exact based.address (inM _ (by simp))
    · exact based.address (inM _ (by simp))
    · exact based.address (inM _ (by simp))
    · exact based.address (inM _ (by simp [hx]))
    · exact based.address (inM _ (by simp [head_mem_linkLegs]))

variable (T)

/-- **The graft of a leaf after the corner of `A` keeps the two ends of the old ribbons** (Section 14): the
cut piece `y_m` of the wire of `A` has both ends, at the strip of `A` and at the new strip of the leaf; the other
fresh ribbons carry letters that are not old. -/
theorem graftAfter_opposite (m : Macro) (opp : OldOpposite T.oldLetters m) (s : Bool) (f : FringeLeaf)
    (ℓA nA y₁ y₂ ym hin hmid hout g : ℕ) (others : List ℕ)
    (sub : (T.graftAfterOld s f ℓA nA y₁ y₂ hin hmid others).Subperm m.2.2)
    (fin : f.hostIn = hmid) (fout : f.hostOut = hout)
    (nd : (nA :: ℓA :: ym :: (linkLegs f.leg f.links ++ [g])).Nodup)
    (gNew : g ∉ m.2.1.map Prod.fst)
    (wI : ∀ e ∈ nA :: ℓA :: linkLegs f.leg f.links, ∃ x ∈ macroWord m e, x.1 ∉ T.oldLetters) :
    OldOpposite T.oldLetters (T.graftAfter m s f ℓA nA y₁ y₂ ym hin hmid hout g others) := by
  have ndF : ((graftFresh m f nA ℓA ym y₁ g).map Prod.fst).Nodup := by rw [graftFresh_names]; exact nd
  have node : ∀ v ∈ T.graftAfterNew s f ℓA nA y₁ y₂ ym hin hout g others, ∀ q ∈ v.2,
      q ∈ (T.graftAfterNew s f ℓA nA y₁ y₂ ym hin hout g others).flatMap Prod.snd :=
    fun v hv q hq => List.mem_flatMap.mpr ⟨v,hv,hq⟩
  have nCopy : copyNode T.L (nA :: g :: others) ∈ T.graftAfterNew s f ℓA nA y₁ y₂ ym hin hout g others := by
    unfold graftAfterNew; exact List.mem_cons_self
  have nStrip : stripNode (T.strip s) ℓA ym y₂ nA ∈ T.graftAfterNew s f ℓA nA y₁ y₂ ym hin hout g others := by
    unfold graftAfterNew; exact List.mem_cons_of_mem _ List.mem_cons_self
  have nA' : cornerNode (T.L.corner s) ℓA hin hout ∈ T.graftAfterNew s f ℓA nA y₁ y₂ ym hin hout g others := by
    unfold graftAfterNew; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have leaf : ∀ p ∈ (T.graftNodes f y₁ ym g).flatMap Prod.snd,
      p ∈ (T.graftAfterNew s f ℓA nA y₁ y₂ ym hin hout g others).flatMap Prod.snd := by
    intro p hp
    obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp hp
    refine node v ?_ p hp
    unfold graftAfterNew
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv))
  have cross : ∀ c ∈ leafCrossings f.input (f.links ++ [(y₁,ym,g,true)]),
      (c.1,!c.2) ∈ (T.graftAfterNew s f ℓA nA y₁ y₂ ym hin hout g others).flatMap Prod.snd :=
    fun c hc => leaf _ (T.graftNodes_crossPorts f y₁ ym g c hc)
  obtain ⟨crossOld,crossY₁,crossYm⟩ := leafCrossings_extend f.input f.links (y₁,ym,g,true)
  have nonOld : ∀ e x, (e,m.address x) ∈ graftFresh m f nA ℓA ym y₁ g →
      (e ∈ m.2.1.map Prod.fst → e ∈ nA :: ℓA :: hmid :: linkLegs f.leg f.links) →
      (∃ y ∈ macroWord m x, y.1 ∉ T.oldLetters) →
      ∃ y ∈ macroWord (m.replaceRegion (T.graftAfterOld s f ℓA nA y₁ y₂ hin hmid others)
        (T.graftAfterNew s f ℓA nA y₁ y₂ ym hin hout g others) (nA :: ℓA :: hmid :: linkLegs f.leg f.links)
        (graftFresh m f nA ℓA ym y₁ g)) e, y.1 ∉ T.oldLetters := by
    intro e x mem notKept w
    rw [macroWord_replaceRegion_fresh m _ _ _ _ ndF e _ mem notKept]
    exact w
  unfold graftAfter
  refine opp.replaceRegion _ _ _ _ sub (fun q hq hI _ => ?_) (fun e he => ?_)
  · simp only [graftAfterOld,List.flatMap_cons,List.mem_append] at hq
    rcases hq with hq | hq | hq | hq
    · simp only [copyNode,List.map_cons,List.mem_cons,List.mem_map] at hq
      rcases hq with rfl | ⟨o,ho,rfl⟩
      · exact absurd List.mem_cons_self hI
      · exact node _ nCopy _ (by simp [copyNode,ho])
    · simp only [stripNode,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact absurd (by simp) hI
      · exact cross _ crossY₁
      · exact absurd List.mem_cons_self hI
      · exact node _ nStrip _ (by simp [stripNode])
    · simp only [cornerNode,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact absurd (by simp) hI
      · exact node _ nA' _ (by simp [cornerNode])
      · exact absurd (by simp) hI
    · rcases T.leafNode_ports f q hq with hl | rfl | rfl | hc
      · exact absurd (by simp [hl]) hI
      · exact absurd (by simp [fin]) hI
      · exact node _ nA' _ (by simp [cornerNode,fout])
      · have := cross _ (crossOld _ hc)
        simpa using this
  · rw [graftFresh_names] at he
    simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at he
    rcases he with h | h | h | h | h
    · rw [h]
      exact Or.inr (nonOld nA nA (by simp [graftFresh]) (fun _ => by simp) (wI nA (by simp)))
    · rw [h]
      exact Or.inr (nonOld ℓA ℓA (by simp [graftFresh]) (fun _ => by simp) (wI ℓA (by simp)))
    · rw [h]
      exact Or.inl ⟨node _ nStrip _ (by simp [stripNode]),cross _ crossYm⟩
    · exact Or.inr (nonOld e e (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem h)))
        (fun _ => by simp [h]) (wI e (by simp [h])))
    · rw [h]
      exact Or.inr (nonOld g f.leg (by simp [graftFresh]) (fun h' => absurd h' gNew)
        (wI f.leg (by simp [head_mem_linkLegs])))

/-- **The graft of a leaf before the corner of `A` keeps the two ends of the old ribbons** (Section 14): the
cut piece `y_m` of the wire of `A` has both ends, at the strip of `A` and at the new strip of the leaf; the other
fresh ribbons carry letters that are not old. -/
theorem graftBefore_opposite (m : Macro) (opp : OldOpposite T.oldLetters m) (s : Bool) (f : FringeLeaf)
    (ℓA nA y₁ y₂ ym hin hmid hout g : ℕ) (others : List ℕ)
    (sub : (T.graftBeforeOld s f ℓA nA y₁ y₂ hmid hout others).Subperm m.2.2)
    (fin : f.hostIn = hin) (fout : f.hostOut = hmid)
    (nd : (nA :: ℓA :: ym :: (linkLegs f.leg f.links ++ [g])).Nodup)
    (gNew : g ∉ m.2.1.map Prod.fst)
    (wI : ∀ e ∈ nA :: ℓA :: linkLegs f.leg f.links, ∃ x ∈ macroWord m e, x.1 ∉ T.oldLetters) :
    OldOpposite T.oldLetters (T.graftBefore m s f ℓA nA y₁ y₂ ym hin hmid hout g others) := by
  have ndF : ((graftFresh m f nA ℓA ym y₂ g).map Prod.fst).Nodup := by rw [graftFresh_names]; exact nd
  have node : ∀ v ∈ T.graftBeforeNew s f ℓA nA y₁ y₂ ym hin hout g others, ∀ q ∈ v.2,
      q ∈ (T.graftBeforeNew s f ℓA nA y₁ y₂ ym hin hout g others).flatMap Prod.snd :=
    fun v hv q hq => List.mem_flatMap.mpr ⟨v,hv,hq⟩
  have nCopy : copyNode T.L (nA :: (others ++ [g])) ∈ T.graftBeforeNew s f ℓA nA y₁ y₂ ym hin hout g others := by
    unfold graftBeforeNew; exact List.mem_cons_self
  have nStrip : stripNode (T.strip s) ℓA y₁ ym nA ∈ T.graftBeforeNew s f ℓA nA y₁ y₂ ym hin hout g others := by
    unfold graftBeforeNew; exact List.mem_cons_of_mem _ List.mem_cons_self
  have nA' : cornerNode (T.L.corner s) ℓA hin hout ∈ T.graftBeforeNew s f ℓA nA y₁ y₂ ym hin hout g others := by
    unfold graftBeforeNew; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have leaf : ∀ p ∈ (T.graftNodes f ym y₂ g).flatMap Prod.snd,
      p ∈ (T.graftBeforeNew s f ℓA nA y₁ y₂ ym hin hout g others).flatMap Prod.snd := by
    intro p hp
    obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp hp
    refine node v ?_ p hp
    unfold graftBeforeNew
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv))
  have cross : ∀ c ∈ leafCrossings f.input (f.links ++ [(ym,y₂,g,true)]),
      (c.1,!c.2) ∈ (T.graftBeforeNew s f ℓA nA y₁ y₂ ym hin hout g others).flatMap Prod.snd :=
    fun c hc => leaf _ (T.graftNodes_crossPorts f ym y₂ g c hc)
  obtain ⟨crossOld,crossYm,crossY₂⟩ := leafCrossings_extend f.input f.links (ym,y₂,g,true)
  have nonOld : ∀ e x, (e,m.address x) ∈ graftFresh m f nA ℓA ym y₂ g →
      (e ∈ m.2.1.map Prod.fst → e ∈ nA :: ℓA :: hmid :: linkLegs f.leg f.links) →
      (∃ y ∈ macroWord m x, y.1 ∉ T.oldLetters) →
      ∃ y ∈ macroWord (m.replaceRegion (T.graftBeforeOld s f ℓA nA y₁ y₂ hmid hout others)
        (T.graftBeforeNew s f ℓA nA y₁ y₂ ym hin hout g others) (nA :: ℓA :: hmid :: linkLegs f.leg f.links)
        (graftFresh m f nA ℓA ym y₂ g)) e, y.1 ∉ T.oldLetters := by
    intro e x mem notKept w
    rw [macroWord_replaceRegion_fresh m _ _ _ _ ndF e _ mem notKept]
    exact w
  unfold graftBefore
  refine opp.replaceRegion _ _ _ _ sub (fun q hq hI _ => ?_) (fun e he => ?_)
  · simp only [graftBeforeOld,List.flatMap_cons,List.flatMap_append,List.flatMap_nil,List.append_nil,
      List.mem_append] at hq
    rcases hq with hq | hq | hq | hq
    · simp only [copyNode,List.map_cons,List.mem_cons,List.mem_map] at hq
      rcases hq with rfl | ⟨o,ho,rfl⟩
      · exact absurd List.mem_cons_self hI
      · exact node _ nCopy _ (by simp [copyNode,ho])
    · simp only [stripNode,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact absurd (by simp) hI
      · exact node _ nStrip _ (by simp [stripNode])
      · exact absurd List.mem_cons_self hI
      · exact cross _ crossY₂
    · rcases T.leafNode_ports f q hq with hl | rfl | rfl | hc
      · exact absurd (by simp [hl]) hI
      · exact node _ nA' _ (by simp [cornerNode,fin])
      · exact absurd (by simp [fout]) hI
      · have := cross _ (crossOld _ hc)
        simpa using this
    · simp only [cornerNode,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact absurd (by simp) hI
      · exact absurd (by simp) hI
      · exact node _ nA' _ (by simp [cornerNode])
  · rw [graftFresh_names] at he
    simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at he
    rcases he with h | h | h | h | h
    · rw [h]
      exact Or.inr (nonOld nA nA (by simp [graftFresh]) (fun _ => by simp) (wI nA (by simp)))
    · rw [h]
      exact Or.inr (nonOld ℓA ℓA (by simp [graftFresh]) (fun _ => by simp) (wI ℓA (by simp)))
    · rw [h]
      exact Or.inl ⟨cross _ crossYm,node _ nStrip _ (by simp [stripNode])⟩
    · exact Or.inr (nonOld e e (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem h)))
        (fun _ => by simp [h]) (wI e (by simp [h])))
    · rw [h]
      exact Or.inr (nonOld g f.leg (by simp [graftFresh]) (fun h' => absurd h' gNew)
        (wI f.leg (by simp [head_mem_linkLegs])))

/-- **The replay of a graft after the corner of `A`** (Section 14): the cut piece `y_m` receives the labels and
the word of the wire `y₁`; the other fresh ribbons keep the words of the ribbons they stand for, the new leg carrying a
letter that is not old; no other label changes. -/
theorem replaysOn_graftAfter (m : Macro) (s : Bool) (f : FringeLeaf) (ℓA nA y₁ y₂ ym hin hmid hout g : ℕ)
    (others : List ℕ) (nd : (nA :: ℓA :: ym :: (linkLegs f.leg f.links ++ [g])).Nodup)
    (inM : ∀ x ∈ nA :: ℓA :: y₁ :: linkLegs f.leg f.links, x ∈ m.2.1.map Prod.fst)
    (ymNew : ym ∉ m.2.1.map Prod.fst) (gNew : g ∉ m.2.1.map Prod.fst)
    (oldY : ∀ a ∈ macroWord m y₁, a.1 ∈ T.oldLetters) (legNotOld : ∃ a ∈ macroWord m f.leg, a.1 ∉ T.oldLetters)
    (L : ℕ → LabelledWord) (rep : ReplaysOn T.oldLetters m L) (empty : L ym = []) :
    ReplaysOn T.oldLetters (T.graftAfter m s f ℓA nA y₁ y₂ ym hin hmid hout g others)
      (replayRecord L (slideEvents (fun e => (macroWord m e).length) y₁ ym)) ∧
    replayRecord L (slideEvents (fun e => (macroWord m e).length) y₁ ym) ym = L y₁ ∧
    (∀ x, x ≠ ym → replayRecord L (slideEvents (fun e => (macroWord m e).length) y₁ ym) x = L x) ∧
    macroWord (T.graftAfter m s f ℓA nA y₁ y₂ ym hin hmid hout g others) ym = macroWord m y₁ := by
  have inY : y₁ ∈ m.2.1.map Prod.fst := inM _ (by simp)
  have notYm : ∀ {x : ℕ}, x ∈ m.2.1.map Prod.fst → x ≠ ym := fun hx e => ymNew (e ▸ hx)
  have lenY : (L y₁).length ≤ (macroWord m y₁).length := by rw [← rep y₁ inY oldY,List.length_map]
  obtain ⟨w₁,o₁⟩ := replay_slideEvents (fun e => (macroWord m e).length) y₁ ym L lenY (notYm inY) empty
  have ndF : ((graftFresh m f nA ℓA ym y₁ g).map Prod.fst).Nodup := by rw [graftFresh_names]; exact nd
  have hfF : ∀ x ∈ (graftFresh m f nA ℓA ym y₁ g).map Prod.fst, x ∈ m.2.1.map Prod.fst →
      x ∈ nA :: ℓA :: hmid :: linkLegs f.leg f.links := by
    intro x hx hm
    rw [graftFresh_names] at hx
    simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at hx ⊢
    rcases hx with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact absurd h (notYm hm)
    · exact Or.inr (Or.inr (Or.inr h))
    · exact absurd (h ▸ hm) gNew
  have words₁ := wordsVia_replaceRegion m (T.graftAfterOld s f ℓA nA y₁ y₂ hin hmid others)
    (T.graftAfterNew s f ℓA nA y₁ y₂ ym hin hout g others) _ _ ndF hfF
  refine ⟨rep.step words₁ (fun e he => o₁ e (notYm he)) (fun e _ hF hold => ?_),w₁,o₁,?_⟩
  · obtain ⟨a,ha,hw⟩ := hF
    rw [hw] at hold ⊢
    unfold graftFresh at ha
    simp only [List.mem_append,List.mem_cons,List.mem_map,Prod.mk.injEq,List.not_mem_nil,or_false] at ha
    rcases ha with ((⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | ⟨x,hx,rfl,rfl⟩) | ⟨rfl,rfl⟩
    · rw [o₁ _ (notYm (inM _ (by simp)))]; exact rep _ (inM _ (by simp)) hold
    · rw [o₁ _ (notYm (inM _ (by simp)))]; exact rep _ (inM _ (by simp)) hold
    · rw [w₁]; exact rep _ inY hold
    · have hxM : x ∈ m.2.1.map Prod.fst := inM _ (by simp [hx])
      rw [o₁ _ (notYm hxM)]; exact rep _ hxM hold
    · obtain ⟨a,ha,hna⟩ := legNotOld
      exact absurd (hold a ha) hna
  · exact macroWord_replaceRegion_fresh m _ _ _ _ ndF ym (m.address y₁) (by simp [graftFresh])
      (fun h => absurd h ymNew)

/-- **The replay of a graft before the corner of `A`** (Section 14): the cut piece `y_m` receives the labels and
the word of the wire `y₂`; the other fresh ribbons keep the words of the ribbons they stand for, the new leg carrying a
letter that is not old; no other label changes. -/
theorem replaysOn_graftBefore (m : Macro) (s : Bool) (f : FringeLeaf) (ℓA nA y₁ y₂ ym hin hmid hout g : ℕ)
    (others : List ℕ) (nd : (nA :: ℓA :: ym :: (linkLegs f.leg f.links ++ [g])).Nodup)
    (inM : ∀ x ∈ nA :: ℓA :: y₂ :: linkLegs f.leg f.links, x ∈ m.2.1.map Prod.fst)
    (ymNew : ym ∉ m.2.1.map Prod.fst) (gNew : g ∉ m.2.1.map Prod.fst)
    (oldY : ∀ a ∈ macroWord m y₂, a.1 ∈ T.oldLetters) (legNotOld : ∃ a ∈ macroWord m f.leg, a.1 ∉ T.oldLetters)
    (L : ℕ → LabelledWord) (rep : ReplaysOn T.oldLetters m L) (empty : L ym = []) :
    ReplaysOn T.oldLetters (T.graftBefore m s f ℓA nA y₁ y₂ ym hin hmid hout g others)
      (replayRecord L (slideEvents (fun e => (macroWord m e).length) y₂ ym)) ∧
    replayRecord L (slideEvents (fun e => (macroWord m e).length) y₂ ym) ym = L y₂ ∧
    (∀ x, x ≠ ym → replayRecord L (slideEvents (fun e => (macroWord m e).length) y₂ ym) x = L x) ∧
    macroWord (T.graftBefore m s f ℓA nA y₁ y₂ ym hin hmid hout g others) ym = macroWord m y₂ := by
  have inY : y₂ ∈ m.2.1.map Prod.fst := inM _ (by simp)
  have notYm : ∀ {x : ℕ}, x ∈ m.2.1.map Prod.fst → x ≠ ym := fun hx e => ymNew (e ▸ hx)
  have lenY : (L y₂).length ≤ (macroWord m y₂).length := by rw [← rep y₂ inY oldY,List.length_map]
  obtain ⟨w₁,o₁⟩ := replay_slideEvents (fun e => (macroWord m e).length) y₂ ym L lenY (notYm inY) empty
  have ndF : ((graftFresh m f nA ℓA ym y₂ g).map Prod.fst).Nodup := by rw [graftFresh_names]; exact nd
  have hfF : ∀ x ∈ (graftFresh m f nA ℓA ym y₂ g).map Prod.fst, x ∈ m.2.1.map Prod.fst →
      x ∈ nA :: ℓA :: hmid :: linkLegs f.leg f.links := by
    intro x hx hm
    rw [graftFresh_names] at hx
    simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at hx ⊢
    rcases hx with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact absurd h (notYm hm)
    · exact Or.inr (Or.inr (Or.inr h))
    · exact absurd (h ▸ hm) gNew
  have words₁ := wordsVia_replaceRegion m (T.graftBeforeOld s f ℓA nA y₁ y₂ hmid hout others)
    (T.graftBeforeNew s f ℓA nA y₁ y₂ ym hin hout g others) _ _ ndF hfF
  refine ⟨rep.step words₁ (fun e he => o₁ e (notYm he)) (fun e _ hF hold => ?_),w₁,o₁,?_⟩
  · obtain ⟨a,ha,hw⟩ := hF
    rw [hw] at hold ⊢
    unfold graftFresh at ha
    simp only [List.mem_append,List.mem_cons,List.mem_map,Prod.mk.injEq,List.not_mem_nil,or_false] at ha
    rcases ha with ((⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | ⟨x,hx,rfl,rfl⟩) | ⟨rfl,rfl⟩
    · rw [o₁ _ (notYm (inM _ (by simp)))]; exact rep _ (inM _ (by simp)) hold
    · rw [o₁ _ (notYm (inM _ (by simp)))]; exact rep _ (inM _ (by simp)) hold
    · rw [w₁]; exact rep _ inY hold
    · have hxM : x ∈ m.2.1.map Prod.fst := inM _ (by simp [hx])
      rw [o₁ _ (notYm hxM)]; exact rep _ hxM hold
    · obtain ⟨a,ha,hna⟩ := legNotOld
      exact absurd (hold a ha) hna
  · exact macroWord_replaceRegion_fresh m _ _ _ _ ndF ym (m.address y₂) (by simp [graftFresh])
      (fun h => absurd h ymNew)

end ReplayTable

end SymPlGH.Record.Direct
