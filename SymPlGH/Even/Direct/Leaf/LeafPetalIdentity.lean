module

public import SymPlGH.Even.Direct.Leaf.LeafPetalPrepareState
public import SymPlGH.Even.Direct.Bigon.BigonPrepareNodes

/-!
# The identity COPY node of the bare corner of the hub through the preparation of the black leaf petal

See Lemma 14.9. The two-leg COPY node written at step `0` on the host ribbon read by
the bare corner `ay` of the hub and its fresh host ribbon is a node of the prepared drawing (`tag2Prepare_identity`)
and lies among the other nodes of the state of the sweep (`tag2Prepare_identityX`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- A node outside the region of the leaf whose ports avoid the merged wires is kept by the preparation of the leaf. -/
theorem leafPrepare_keepNode (m : Macro) (s : Bool) (r₀ : ℕ) (La : List StripLink) (base K e₀ : ℕ)
    (v : MacroVertex) (hv : v ∈ m.2.2) (hR : v ∉ copyNode T.L [r₀] :: linkNodes (T.strip s) r₀ La)
    (hp : ∀ p ∈ v.2, p.1 ∉ (chainPairs La).map Prod.snd) (hc : v ≠ copyNode T.L [linkEnd r₀ La]) :
    v ∈ (T.leafPrepare m s r₀ La base K e₀).2.2 := by
  unfold leafPrepare
  refine T.insertStrip_keepNode _ _ _ _ _ _ _ _ v ?_ hc
  show v ∈ (m.mergeRegion (copyNode T.L [r₀] :: linkNodes (T.strip s) r₀ La) (linkLegs r₀ La).dropLast
    (chainPairs La)).2.2 ++ [copyNode T.L [linkEnd r₀ La]]
  refine List.mem_append_left _ ?_
  have e : renameNode (mergeRename (chainPairs La)) v = v :=
    renameNode_eq_self _ v fun p hp' => mergeRename_off_snd _ p.1 (hp p hp')
  have h := List.mem_map_of_mem (f := renameNode (mergeRename (chainPairs La))) (mem_eraseAll_keep _ _ hv hR)
  rw [e] at h
  exact h

/-- **The identity COPY node of the bare corner of the hub through the preparation** (Lemma 14.9): the COPY node on
`hostIn ay` and `sweepName b 0 4`, written at step `0`, is a node of the prepared drawing. -/
theorem tag2Prepare_identity (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) :
    copyNode T.L [hostIn (M.rot (M.rot (M.face d))),sweepName b 0 4] ∈
      (T.tag2Prepare M hostIn legs root stem fringe d b m).2.2 := by
  obtain ⟨nd3,inB,vby,vde,fe,se,sby,vx,vy,only⟩ :=
    blackLeaf_darts T m hostIn legs physical old root stem fringe W d bl hub
  have dB := inB d (by simp)
  have eB := inB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have byB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have below : ∀ x ∈ m.2.1.map Prod.fst, x < b := hb
  have oldNe : ∀ x ∈ m.2.1.map Prod.fst, ∀ j, x ≠ sweepName b 0 j := fun x hx j h => by
    have := below x hx; have := sweepName_ge b 0 j; omega
  have col := W.coloured
  have hostIn' := hostInWord_of T M m hostIn fringe col W.paths W.hostWord W.hostOutWord
  have hostInIn : ∀ i ∈ M.blackDarts, hostIn i ∈ m.2.1.map Prod.fst := fun i hi =>
    W.wf.ports _ (W.nodes.symm.subset (by
      simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map_of_mem hi))))))
      (hostIn i,false) (by simp [LiveMap.cornerOf,cornerNode])
  have rootE : root (M.face d) ∈ m.2.1.map Prod.fst := W.copy_leg_names vy _ (W.root_mem eB)
  have rootAy : root (M.rot (M.rot (M.face d))) ∈ m.2.1.map Prod.fst :=
    W.copy_leg_names vy _ (vby ▸ W.root_mem byB)
  have osyIn : ∀ x ∈ tag1OthersY M legs root d, x ∈ m.2.1.map Prod.fst := fun x hx =>
    W.copy_leg_names vy _ ((rotateAt_perm _ _).subset (List.drop_subset _ _ hx))
  have endE : linkEnd (root (M.face d)) (stem (M.face d)) ∈ m.2.1.map Prod.fst :=
    W.stemNames eB _ (List.mem_append_left _ (linkEnd_mem _ _))
  have endAy : linkEnd (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d)))) ∈ m.2.1.map Prod.fst :=
    W.stemNames byB _ (List.mem_append_left _ (linkEnd_mem _ _))
  -- the nodes of the written drawing differ from the identity node
  have fromM : ∀ (a j : ℕ), ∀ w ∈ m.2.2, w ≠ copyNode T.L [a,sweepName b 0 j] := fun a j w hw e => by
    have := W.wf.ports w hw (sweepName b 0 j,false) (by rw [e]; simp [copyNode])
    exact oldNe _ this j rfl
  have fd : ∀ (a j : ℕ), ∀ w ∈ (fringe d).flatMap (FringeLeaf.nodes T), w ≠ copyNode T.L [a,sweepName b 0 j] :=
    fun a j w hw => fromM a j w (W.nodeIn dB w (List.mem_append_right _ hw))
  have cv : ∀ v ∈ M.vertexReps, copyNode T.L (legs v) ∈ m.2.2 := fun v hv => W.nodes.symm.subset (by
    simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_map_of_mem hv)))))
  set La := passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) with hLa
  set a := hostIn (M.rot (M.rot (M.face d))) with ha
  set u := sweepName b 0 4 with hu
  have two := copyNode_two_length T.L a u
  have notOld : ∀ x ∈ m.2.1.map Prod.fst, u ≠ x := fun x hx h => oldNe x hx 4 h.symm
  have kne : ∀ k, k ≠ 0 → ∀ j', u ≠ sweepName b k j' := fun k hk j' h => hk (sweepName_injective b h).1.symm
  have chainNe : ∀ k, k ≠ 0 → ∀ (os : List ℕ) (i : ℕ), u ∉ ((clearChain b k os i).map (·.2.1)).reverse :=
    fun k hk os i h => by
      obtain ⟨j',-,e⟩ := (clearChain_fresh b k os i).2 _ (List.mem_append_left _ (List.mem_reverse.mp h))
      exact kne k hk j' e
  -- the merged wires of the stem of the leaf are old wires of the stem of `d` or the second pass wire
  have sndLa : ∀ x ∈ (chainPairs La).map Prod.snd, x ∈ chainYs (stem d) ∨ x = sweepName b 0 2 := by
    intro x hx
    simp only [chainPairs,List.map_map,Function.comp_def,List.mem_map] at hx
    obtain ⟨l,hl,rfl⟩ := hx
    rw [hLa] at hl
    unfold passLinks at hl
    split_ifs at hl with hfd
    · exact Or.inl (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)
    · rcases List.mem_append.mp hl with hl | hl
      · exact Or.inl (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)
      · rw [List.mem_singleton] at hl
        rw [hl]
        exact Or.inr rfl
  have aWord := hostIn' _ byB
  have aNotY : a ∉ chainYs (stem d) := by
    intro h
    obtain ⟨l,hl,hx⟩ := List.mem_flatMap.mp h
    have c := (W.chains d dB).2 l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    have host_not_old := T.physicalLetters.2.2
    rcases hx with hx | hx
    · have := c.2.1 (T.L.host,false) (by rw [← hx,aWord]; exact List.mem_singleton_self _)
      exact host_not_old this
    · have := c.2.1 (T.L.host,false) (by rw [← c.1,← hx,aWord]; exact List.mem_singleton_self _)
      exact host_not_old this
  have ysLt : ∀ y ∈ chainYs (stem d), y < b := fun y hy => below y (W.stemNames dB y (List.mem_append_right _ hy))
  -- the node through the steps after its insertion
  set m₂ := T.insertHostCopy (m.extendWords [.empty]) (T.L.corner (M.shore (M.face d)))
    (legName (M.name (M.rot (M.rot (M.face d))))) a (hostName (M.name (M.rot (M.rot (M.face d))))) u with hm₂
  have in₂ : copyNode T.L [a,u] ∈ m₂.2.2 := T.insertHostCopy_newNode _ _ _ _ _ _
  have in₃ := T.permCopy_keepNode _ (legs (M.vertex (M.face d))) (rotateAt (root (M.face d))
    (legs (M.vertex (M.face d)))) _ in₂ (fromM a 4 _ (cv _ vy)).symm
  have in₄ := T.passOpt_keepNode _ (M.shore d) (passName b 0 5 ((fringe d).flatMap leafOld)) (fringe d)
    (linkEnd (root d) (stem d)) (hostIn d) (hostIn (M.face d)) (hostName (M.name d)) (sweepName b 0 0)
    (sweepName b 0 1) (sweepName b 0 2) m.1.length _ in₃ two (fun h' => fd a 4 _ h' rfl)
  have in₅ := T.leafPrepare_keepNode _ (M.shore d) (root d) La b 1 m.1.length _ in₄
    (by
      intro h
      rcases List.mem_cons.mp h with h | h
      · exact absurd (two.symm.trans (congrArg (fun w : MacroVertex => w.2.length) h)) (by simp [copyNode])
      · exact absurd (two.symm.trans (linkNodes_length _ _ _ _ h)) (by decide))
    (by
      intro p hp hs
      simp only [copyNode,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hp
      obtain ⟨x,hx,rfl⟩ := hp
      rcases sndLa _ hs with h | h
      · rcases hx with rfl | rfl
        · exact aNotY h
        · have h' := ysLt u h
          have uge : b ≤ u := sweepName_ge b 0 4
          omega
      · rcases hx with rfl | rfl
        · exact oldNe _ (hostInIn _ byB) 2 h
        · exact absurd (sweepName_injective b h).2 (by omega))
    (fun h => absurd (two.symm.trans (congrArg (fun w : MacroVertex => w.2.length) h)) (by simp [copyNode]))
  unfold tag2Prepare
  dsimp only
  refine T.sideBY_keepCopy _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ (kne 6 (by omega)) (notOld _ endAy)
  · refine T.sideA_keepCopy _ _ _ _ _ _ _ _ _ _ in₅ ?_ (kne 4 (by omega)) (kne 5 (by omega)) (notOld _ endE)
    intro h
    rcases List.mem_cons.mp h with h | h
    · exact notOld _ rootE h
    · rcases List.mem_cons.mp h with h | h
      · exact notOld _ rootAy h
      · exact notOld _ (osyIn _ h) rfl
  · intro h
    rcases List.mem_cons.mp h with h | h
    · exact notOld _ endE h
    · rcases List.mem_cons.mp h with h | h
      · exact kne 5 (by omega) _ h
      · exact chainNe 5 (by omega) _ _ h

/-- **A two-leg COPY node on the fresh host ribbon of the bare corner of the hub is among the other nodes** of a state
of the sweep of the black leaf petal. -/
theorem SweepState2.copy_mem {m : Macro} {s : Bool} {U : SlideSide} {V : GraftSide} {uIn uOut vIn : ℕ}
    {fs : List FringeLeaf} {base e₀ k : ℕ} {X : List MacroVertex}
    (St : T.SweepState2 m s U V uIn uOut vIn fs base e₀ k X) (a : ℕ)
    (hv : copyNode T.L [a,U.bin] ∈ m.2.2) : copyNode T.L [a,U.bin] ∈ X := by
  have C := St.core
  have nd := C.nd
  have two := copyNode_two_length T.L a U.bin
  have hU : U.r ≠ U.bin := by
    have := nodup_of_count_le nd (l' := [U.r,U.bin]) fun x => by
      simp only [coreNames,graftNames,List.count_cons,List.count_append,List.count_nil]; omega
    simpa using this
  have uLeaf : U.bin ∉ fs.flatMap leafRibbons := by
    intro h
    exact List.disjoint_of_nodup_append nd (by simp [coreNames]) (List.mem_cons_of_mem _ h)
  have uSide : U.bin ∈ coreNames U (graftNames V) uIn ++ (uOut :: fs.flatMap leafRibbons) := by
    simp [coreNames]
  have hVn : V.n ≠ U.bin := by
    have := nodup_of_count_le nd (l' := [V.n,U.bin]) fun x => by
      simp only [coreNames,graftNames,List.count_cons,List.count_append,List.count_nil]; omega
    simpa using this
  have hVcopy : U.bin ∉ V.n :: V.others := by
    intro h
    rcases List.mem_cons.mp h with h | h
    · exact hVn h.symm
    · exact C.others U.bin (List.mem_append_right _ h) uSide
  rcases List.mem_append.mp (C.nodes.subset hv) with h | h
  · exfalso
    simp only [sideNodes,graftSideNodes,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with ((h | h | h | h) | (h | h | h)) | h
    · exact copyNode_two_ne T.L a U.bin _ _ _ hU h
    · exact two_ne_of_length two (by simp [stripNode]) h
    · exact two_ne_of_length two (by simp [cornerNode]) h
    · exact two_ne_of_length two (by simp [cornerNode]) h
    · exact copyNode_ne_of_not_mem T.L a U.bin _ hVcopy h
    · exact two_ne_of_length two (by simp [stripNode]) h
    · exact two_ne_of_length two (by simp [cornerNode]) h
    · obtain ⟨f,hf,hw⟩ := List.mem_flatMap.mp h
      simp only [FringeLeaf.nodes,List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at hw
      rcases hw with hw | hw | hw
      · have e2 := congrArg (fun w : MacroVertex => w.2.map Prod.fst) hw
        simp only [copyNode,decoderNode,List.map_cons,List.map_nil,List.map_map,Function.comp_def,
          List.cons.injEq] at e2
        exact uLeaf (List.mem_flatMap.mpr ⟨f,hf,by rw [e2.2.1]; simp [leafRibbons,head_mem_linkLegs]⟩)
      · exact absurd (two.symm.trans (linkNodes_length _ _ _ _ hw)) (by decide)
      · exact two_ne_of_length two (by simp [cornerNode]) hw
  · exact h

/-- **The identity COPY node of the bare corner of the hub is among the other nodes of the state of the sweep** that
the preparation of the black leaf petal reaches (Lemma 14.9). -/
theorem tag2Prepare_identityX (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (X : List MacroVertex)
    (St : T.SweepState2 (T.tag2Prepare M hostIn legs root stem fringe d b m) (M.shore (M.face d))
      (tag1SideY M legs root stem d b)
      (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
      (hostIn (M.face d)) (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d)))
      (tag1Interval M hostIn fringe d b) b m.1.length 8 X) :
    copyNode T.L [hostIn (M.rot (M.rot (M.face d))),sweepName b 0 4] ∈ X :=
  St.copy_mem T _ (T.tag2Prepare_identity M m hostIn legs physical old root stem fringe W d bl hub b hb)

end ReplayTable

end SymPlGH.Record.Direct
