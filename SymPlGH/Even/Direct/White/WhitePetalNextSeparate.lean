module

public import SymPlGH.Even.Direct.White.WhitePetalNextLeaves

/-!
# The separation of the ribbons after the move of a white leaf petal

See Section 14. After the move the `Y` ribbons of the stems are
apart from the old ribbons of the fringe leaves, distinct along a stem and apart between stems at distinct vertices, and
the old ribbons of the fringe leaves are distinct (`tag4_separate`): the moved strips of the clearing carry names of the
clearing above the base, the shifted passed leaves names of the pass, the other material keeps its ribbons below the
base, and the old ribbons of the leaves `ext` lie off the material after the move.

* `ReplayTable.tag4_separate`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The separation of the ribbons after the move of a white petal.** -/
theorem tag4_separate (R : RouteTyping) (Pone : T.PhysicalOne R) (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (w : M.WhitePetalAt d) (hub : M.face (M.rot d) ≠ M.pair d)
    (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail = Ob₁ ++ [root (M.pair d)])
    (col' : M'.Coloured)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    (ext : List FringeLeaf)
    (extOld : ∀ f ∈ ext, ∀ y ∈ leafOld f, y ∉ portList (T.petalRestPhys M hostIn legs root stem fringe d ++
      T.tag4LoopPhysical M hostIn legs root stem fringe d base))
    (extNd : (ext.flatMap leafOld).Nodup) :
    (∀ i ∈ M'.blackDarts, ∀ j ∈ M'.blackDarts, ∀ f ∈ fringe4 M hostIn stem fringe d base ext j,
      ∀ y ∈ (stem4 M legs root stem d base i).flatMap (fun l => [l.1,l.2.1]),
      y ∉ f.input :: f.links.flatMap fun l => [l.1,l.2.1]) ∧
    (∀ i ∈ M'.blackDarts, ((stem4 M legs root stem d base i).flatMap fun l => [l.1,l.2.1]).Nodup) ∧
    (∀ i ∈ M'.blackDarts, ∀ j ∈ M'.blackDarts, M'.vertex i ≠ M'.vertex j →
      ∀ y ∈ (stem4 M legs root stem d base i).flatMap (fun l => [l.1,l.2.1]),
      y ∉ (stem4 M legs root stem d base j).flatMap fun l => [l.1,l.2.1]) ∧
    (M'.blackDarts.flatMap fun i =>
      (fringe4 M hostIn stem fringe d base ext i).flatMap fun f => f.input :: f.links.flatMap fun l =>
        [l.1,l.2.1]).Nodup := by
  have col := W.coloured
  have sh := W.shored
  obtain ⟨alt,dvlt,blt,ab,dvb,bb,fa,-,-,-,-,-,vdv,vb,va,-,-⟩ := w.facts col sh
  obtain ⟨p,plt,fp,pbk,pa,pdv,pb⟩ := w.facePred col sh hub
  have bB : M.face (M.rot d) ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨blt,bb⟩
  have pB : p ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨plt,pbk⟩
  have surv := whitePetal_survivors_src col sh w step
  have ndS : (M'.blackDarts.map (srcA M d)).Nodup := by rw [surv]; exact M.blackDarts_nodup.filter _
  have inj : ∀ i ∈ M'.blackDarts, ∀ j ∈ M'.blackDarts, srcA M d i = srcA M d j → i = j :=
    fun i hi j hj h => List.inj_on_of_nodup_map ndS hi hj h
  have nd : (dartCrosswalk M.count (M.vertexErased d)).Nodup := dartCrosswalk_nodup _ _
  have vert : ∀ i ∈ M'.blackDarts, ∀ j ∈ M'.blackDarts, M.vertex (srcA M d i) = M.vertex (srcA M d j) →
      M'.vertex i = M'.vertex j := by
    intro i hi j hj v
    obtain ⟨il,-⟩ := whitePetal_survivor col sh w step hi
    obtain ⟨jl,-⟩ := whitePetal_survivor col sh w step hj
    have := (whitePetal_cut_vertex col col' w step (step.getD_mem i il) (step.getD_mem j jl)).mpr v
    rwa [step.idxOf_getD nd i il,step.idxOf_getD nd j jl] at this
  -- the roots at the hub are other legs of the hub COPY node
  have rootIn : ∀ k ∈ M'.blackDarts, M.vertex (srcA M d k) = M.vertex (M.face (M.rot d)) →
      srcA M d k ≠ M.face (M.rot d) →
      root (srcA M d k) ∈ (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail := by
    intro k hk hv hn
    obtain ⟨-,oB,-,-⟩ := whitePetal_survivor col sh w step hk
    have pc := W.copyLegs (M.vertex (M.face (M.rot d))) (col.vertex_mem_reps _ blt)
    have q := (rotateAt_tail_perm (pc.symm.subset (List.mem_map_of_mem (List.mem_filter.mpr ⟨bB,by simp⟩)))).trans
      (erase_roots _ _ root _ (List.mem_filter.mpr ⟨bB,by simp⟩) pc)
    exact q.symm.subset (List.mem_map_of_mem ((List.mem_erase_of_ne hn).mpr (List.mem_filter.mpr ⟨oB,by simp [hv]⟩)))
  have oldY : ∀ k ∈ M'.blackDarts, ∀ y ∈ chainYs (stem (srcA M d k)), y < base := fun k hk y hy =>
    hbase y ((W.stem_in (whitePetal_survivor col sh w step hk).2.1).1 y (List.mem_append_right _ hy))
  -- the `Y` ribbons of a stem after the move
  have ysAll : ∀ k ∈ M'.blackDarts,
      (∀ y ∈ chainYs (stem4 M legs root stem d base k), y ∈ chainYs (stem (srcA M d k)) ∨
        (M.vertex (srcA M d k) = M.vertex (M.pair d) ∧ ∃ j, y = sweepName base 2 j)) ∧
      (chainYs (stem4 M legs root stem d base k)).Nodup := by
    intro k hk
    obtain ⟨-,oB,-,-⟩ := whitePetal_survivor col sh w step hk
    have ndOld : (chainYs (stem (srcA M d k))).Nodup := W.stemYs _ oB
    by_cases c₀ : srcA M d k = M.face (M.rot d)
    · rw [stem4_b M legs root stem d base k c₀]
      exact ⟨fun y hy => absurd hy List.not_mem_nil,List.nodup_nil⟩
    by_cases c₁ : M.vertex (srcA M d k) = M.vertex (M.pair d) ∧ stem (M.face (M.rot d)) ≠ []
    · rw [stem4_hub M legs root stem d base k c₀ c₁]
      obtain ⟨P₁,P₂⟩ := clearPrefix_ys base 2 _ _ (rootIn k hk (c₁.1.trans vb.symm) c₀) (stem (srcA M d k))
      exact ⟨fun y hy => (P₁ y hy).imp_right fun h => ⟨c₁.1,h⟩,P₂ ndOld (oldY k hk)⟩
    rw [stem4_else M legs root stem d base k c₀ c₁]
    exact ⟨fun y hy => Or.inl hy,ndOld⟩
  -- the fringe leaves after the move
  have leafCase : ∀ k, ∀ f ∈ fringe4 M hostIn stem fringe d base ext k, f ∈ fringe (srcA M d k) ∨
      (f ∈ shifted4 M hostIn stem fringe d base ∧ M.face (srcA M d k) = M.pair d) ∨
      (f ∈ ext ∧ M.face (srcA M d k) = M.pair d) := by
    intro k f hf
    unfold fringe4 at hf
    rcases List.mem_append.mp hf with h | h
    · exact Or.inl h
    · split_ifs at h with hface
      · rcases List.mem_append.mp h with h | h
        · exact Or.inr (Or.inl ⟨h,hface⟩)
        · exact Or.inr (Or.inr ⟨h,hface⟩)
      · exact absurd h List.not_mem_nil
  have oldLeaf : ∀ k ∈ M'.blackDarts, ∀ f ∈ fringe (srcA M d k), ∀ e ∈ leafOld f, e < base := fun k hk f hf e he =>
    hbase e ((W.stem_in (whitePetal_survivor col sh w step hk).2.1).2 f hf e (leafOld_mem_ribbons f e he))
  have shOld : ∀ f ∈ shifted4 M hostIn stem fringe d base, ∀ e ∈ leafOld f, ∃ e', e = sweepName base 0 (3 + e') := by
    intro f hf e he
    obtain ⟨g,-,-,-,-,links,input,-⟩ := shifted4_mem M hostIn stem fringe d base f hf
    unfold leafOld at he
    rw [input,links] at he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨_,rfl⟩
    obtain ⟨l,hl,hel⟩ := List.mem_flatMap.mp he
    obtain ⟨l₀,-,rfl⟩ := List.mem_map.mp hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hel
    rcases hel with rfl | rfl
    · exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩
  -- the material after the move holds the old ribbons of its stems and leaves
  obtain ⟨away,bLeaves⟩ := T.awayRibbons_rest M m hostIn legs physical old root stem fringe W d
  have restIn : ∀ e ∈ portList (T.petalRestPhys M hostIn legs root stem fringe d),
      e ∈ portList (T.petalRestPhys M hostIn legs root stem fringe d ++
        T.tag4LoopPhysical M hostIn legs root stem fringe d base) := fun e he => by
    rw [portList_append]; exact List.mem_append_left _ he
  have leafR : ∀ k ∈ M'.blackDarts, ∀ f ∈ fringe (srcA M d k), ∀ e ∈ leafOld f,
      e ∈ portList (T.petalRestPhys M hostIn legs root stem fringe d ++
        T.tag4LoopPhysical M hostIn legs root stem fringe d base) := by
    intro k hk f hf e he
    obtain ⟨-,oB,oa,odv⟩ := whitePetal_survivor col sh w step hk
    refine restIn e ?_
    by_cases h₀ : srcA M d k = M.face (M.rot d)
    · rw [h₀] at hf; exact bLeaves f hf e (leafOld_mem_ribbons f e he)
    · have on : srcA M d k ∉ [M.rot d,M.pair d,M.face (M.rot d)] := by
        simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨odv,oa,h₀⟩
      exact (away _ oB on).2.1 f hf e (leafOld_mem_ribbons f e he)
  have shR : ∀ f ∈ shifted4 M hostIn stem fringe d base, ∀ e ∈ leafOld f,
      e ∈ portList (T.petalRestPhys M hostIn legs root stem fringe d ++
        T.tag4LoopPhysical M hostIn legs root stem fringe d base) := fun f hf e he =>
    T.shifted4_ribbons M hostIn legs root stem fringe d base f hf e (leafOld_mem_ribbons f e he)
  have yR : ∀ k ∈ M'.blackDarts, ∀ y ∈ chainYs (stem4 M legs root stem d base k),
      y ∈ portList (T.petalRestPhys M hostIn legs root stem fringe d ++
        T.tag4LoopPhysical M hostIn legs root stem fringe d base) := by
    intro k hk y hy
    obtain ⟨-,oB,oa,odv⟩ := whitePetal_survivor col sh w step hk
    by_cases c₀ : srcA M d k = M.face (M.rot d)
    · rw [stem4_b M legs root stem d base k c₀] at hy; exact absurd hy List.not_mem_nil
    have on : srcA M d k ∉ [M.rot d,M.pair d,M.face (M.rot d)] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨odv,oa,c₀⟩
    have oldR : ∀ y ∈ chainYs (stem (srcA M d k)), y ∈ portList (T.petalRestPhys M hostIn legs root stem fringe d ++
        T.tag4LoopPhysical M hostIn legs root stem fringe d base) := fun y hy =>
      restIn y ((away _ oB on).1 y (List.mem_append_right _ hy))
    by_cases c₁ : M.vertex (srcA M d k) = M.vertex (M.pair d) ∧ stem (M.face (M.rot d)) ≠ []
    · rw [stem4_hub M legs root stem d base k c₀ c₁] at hy
      obtain ⟨l,hl,-⟩ := clearLinks_lookup (sweepName base 2 0) (revChain (tag4Chain M legs root d base))
        (root (srcA M d k)) (by
          rw [revChain_fst,List.mem_reverse,tag4Chain,clearChain_fst]
          exact rootIn k hk (c₁.1.trans vb.symm) c₀)
      rw [hl,Option.toList_some,List.singleton_append] at hy
      have cy : chainYs (l :: stem (srcA M d k)) = l.1 :: l.2.1 :: chainYs (stem (srcA M d k)) := by
        simp [chainYs]
      rw [cy] at hy
      have stripR : ∀ y ∈ chainYs [l], y ∈ portList (T.petalRestPhys M hostIn legs root stem fringe d ++
          T.tag4LoopPhysical M hostIn legs root stem fringe d base) := by
        intro y hy'
        have hv : ∀ v ∈ linkNodes (T.strip (M.shore (M.pair d)))
            (clearLeg (revChain (tag4Chain M legs root d base)) (root (srcA M d k))) [l],
            v ∈ T.tag4LoopPhysical M hostIn legs root stem fringe d base := by
          intro v hv
          have nx := T.newStrips4_perm M m hostIn legs physical old root stem fringe W d base w hub Ob₁ order
          have hv' : v ∈ (M.blackDarts.filter fun i => decide (i ∉ [M.rot d,M.pair d,M.face (M.rot d)])).flatMap
              fun o => T.newStrip4 M legs root stem d base o := by
            refine List.mem_flatMap.mpr ⟨srcA M d k,List.mem_filter.mpr ⟨oB,by simpa using on⟩,?_⟩
            unfold newStrip4
            rw [ite_eq_left_iff.mpr fun h => absurd c₁ h,hl,Option.toList_some]
            exact hv
          have := nx.subset hv'
          rw [ite_eq_right_iff.mpr fun h => absurd h c₁.2] at this
          unfold tag4LoopPhysical petalLoopPhysical
          rw [ite_eq_right_iff.mpr fun h => absurd h c₁.2]
          exact List.mem_append_right _ this
        obtain ⟨v,hv',hp⟩ := List.mem_flatMap.mp (mem_ports_linkNodes (T.strip (M.shore (M.pair d))) _ [l]
          (List.cons_ne_nil _ _) y (List.mem_append_right _ hy'))
        rw [portList_append]
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨v,hv v hv',hp⟩)
      rcases List.mem_cons.mp hy with rfl | hy
      · exact stripR _ (by simp [chainYs])
      rcases List.mem_cons.mp hy with rfl | hy
      · exact stripR _ (by simp [chainYs])
      · exact oldR y hy
    · rw [stem4_else M legs root stem d base k c₀ c₁] at hy
      exact oldR y hy
  have ge : ∀ k j y, y = sweepName base k j → base ≤ y := fun k j y h => h ▸ sweepName_ge base k j
  have slotNe : ∀ {k j k' j'}, k ≠ k' → sweepName base k j ≠ sweepName base k' j' := fun ne h =>
    ne (sweepName_injective base h).1
  refine ⟨?_,fun i hi => (ysAll i hi).2,?_,?_⟩
  · intro i hi j hj f hf y hy hy'
    change y ∈ chainYs _ at hy
    change y ∈ leafOld f at hy'
    obtain ⟨-,oBi,-,-⟩ := whitePetal_survivor col sh w step hi
    obtain ⟨-,oBj,-,-⟩ := whitePetal_survivor col sh w step hj
    rcases leafCase j f hf with hf' | ⟨hf',-⟩ | ⟨hf',-⟩
    · rcases (ysAll i hi).1 y hy with ho | ⟨-,ji,hji⟩
      · exact W.stemOld _ oBi _ oBj f hf' y ho hy'
      · have := oldLeaf j hj f hf' y hy'; have := ge _ _ _ hji; omega
    · obtain ⟨e',he'⟩ := shOld f hf' y hy'
      rcases (ysAll i hi).1 y hy with ho | ⟨-,ji,hji⟩
      · have := oldY i hi y ho; have := ge _ _ _ he'; omega
      · exact slotNe (by decide : (2 : ℕ) ≠ 0) (hji.symm.trans he')
    · exact extOld f hf' y hy' (yR i hi y hy)
  · intro i hi j hj vne y hy hy'
    change y ∈ chainYs _ at hy
    change y ∈ chainYs _ at hy'
    obtain ⟨-,oBi,-,-⟩ := whitePetal_survivor col sh w step hi
    obtain ⟨-,oBj,-,-⟩ := whitePetal_survivor col sh w step hj
    have vsrc : M.vertex (srcA M d i) ≠ M.vertex (srcA M d j) := fun v => vne (vert i hi j hj v)
    rcases (ysAll i hi).1 y hy with ho | ⟨vi,ji,hji⟩ <;>
      rcases (ysAll j hj).1 y hy' with ho' | ⟨vj,jj,hjj⟩
    · exact W.stemsApart _ oBi _ oBj vsrc y ho ho'
    · have := oldY i hi y ho; have := ge _ _ _ hjj; omega
    · have := oldY j hj y ho'; have := ge _ _ _ hji; omega
    · exact vsrc (vi.trans vj.symm)
  · change (M'.blackDarts.flatMap fun i => (fringe4 M hostIn stem fringe d base ext i).flatMap leafOld).Nodup
    have L : (M.blackDarts.flatMap fun i => (fringe i).flatMap leafOld).Nodup := W.leafOlds
    have C := T.tag4Connect_hyps R Pone M m hostIn legs physical old root stem fringe W d w hub base hbase
    have shNd : ((shifted4 M hostIn stem fringe d base).flatMap leafOld).Nodup := by
      unfold shifted4
      split_ifs with hp
      · exact List.nodup_nil
      rw [leafOld_shift,leafOld_rename]
      exact (List.nodup_append.mp (List.nodup_append.mp C.fresh).1).1
    have extraNd : ((shifted4 M hostIn stem fringe d base ++ ext).flatMap leafOld).Nodup := by
      rw [List.flatMap_append]
      refine List.nodup_append.mpr ⟨shNd,extNd,fun x hx x' hx' e => ?_⟩
      subst e
      obtain ⟨f,hf,hxf⟩ := List.mem_flatMap.mp hx
      obtain ⟨f',hf',hxf'⟩ := List.mem_flatMap.mp hx'
      exact extOld f' hf' x hxf' (shR f hf x hxf)
    have split : ∀ k, (fringe4 M hostIn stem fringe d base ext k).flatMap leafOld =
        (fringe (srcA M d k)).flatMap leafOld ++ (if M.face (srcA M d k) = M.pair d then
          (shifted4 M hostIn stem fringe d base ++ ext).flatMap leafOld else []) := by
      intro k; unfold fringe4; rw [List.flatMap_append]; split_ifs <;> simp
    have inI : ∀ k x, x ∈ (if M.face (srcA M d k) = M.pair d then
        (shifted4 M hostIn stem fringe d base ++ ext).flatMap leafOld else []) →
        M.face (srcA M d k) = M.pair d ∧ ((∃ e', x = sweepName base 0 (3 + e')) ∨ ∃ f ∈ ext, x ∈ leafOld f) := by
      intro k x hx
      split_ifs at hx with hface
      · obtain ⟨f,hf,hxf⟩ := List.mem_flatMap.mp hx
        rcases List.mem_append.mp hf with hf | hf
        · exact ⟨hface,Or.inl (shOld f hf x hxf)⟩
        · exact ⟨hface,Or.inr ⟨f,hf,hxf⟩⟩
      · exact absurd hx List.not_mem_nil
    have oldA : ∀ k ∈ M'.blackDarts, ∀ x ∈ (fringe (srcA M d k)).flatMap leafOld, x < base := by
      intro k hk x hx
      obtain ⟨f,hf,hxf⟩ := List.mem_flatMap.mp hx
      exact oldLeaf k hk f hf x hxf
    have oldR : ∀ k ∈ M'.blackDarts, ∀ x ∈ (fringe (srcA M d k)).flatMap leafOld,
        x ∈ portList (T.petalRestPhys M hostIn legs root stem fringe d ++
          T.tag4LoopPhysical M hostIn legs root stem fringe d base) := by
      intro k hk x hx
      obtain ⟨f,hf,hxf⟩ := List.mem_flatMap.mp hx
      exact leafR k hk f hf x hxf
    have apartOld : ∀ k ∈ M'.blackDarts, ∀ x ∈ (fringe (srcA M d k)).flatMap leafOld, ∀ k',
        x ∈ (if M.face (srcA M d k') = M.pair d then
          (shifted4 M hostIn stem fringe d base ++ ext).flatMap leafOld else []) → False := by
      intro k hk x hx k' hx'
      obtain ⟨-,h⟩ := inI k' x hx'
      rcases h with ⟨e',he'⟩ | ⟨f,hf,hxf⟩
      · have := oldA k hk x hx; have := ge _ _ _ he'; omega
      · exact extOld f hf x hxf (oldR k hk x hx)
    refine flatMap_nodup_of _ _ M'.blackDarts_nodup (fun k hk => ?_) (fun i hi j hj ne x hx hx' => ?_)
    · obtain ⟨-,oB,-,-⟩ := whitePetal_survivor col sh w step hk
      rw [split]
      refine List.nodup_append.mpr ⟨(List.nodup_flatMap.mp L).1 _ oB,?_,fun x hx x' hx' e => ?_⟩
      · split_ifs
        · exact extraNd
        · exact List.nodup_nil
      · subst e
        exact apartOld k hk x hx k hx'
    · obtain ⟨-,oBi,-,-⟩ := whitePetal_survivor col sh w step hi
      obtain ⟨-,oBj,-,-⟩ := whitePetal_survivor col sh w step hj
      rw [split] at hx hx'
      rcases List.mem_append.mp hx with hx | hx <;> rcases List.mem_append.mp hx' with hx' | hx'
      · exact flatMap_nodup_apart _ _ L _ oBi _ oBj (fun e => ne (inj i hi j hj e)) x hx hx'
      · exact apartOld i hi x hx j hx'
      · exact apartOld j hj x hx' i hx
      · obtain ⟨fi,-⟩ := inI i x hx
        obtain ⟨fj,-⟩ := inI j x hx'
        have oi := (whitePetal_survivor col sh w step hi).2.1
        have oj := (whitePetal_survivor col sh w step hj).2.1
        exact ne (inj i hi j hj (col.faceInj _ _ ((M.mem_blackDarts _).mp oi).1 ((M.mem_blackDarts _).mp oj).1
          (fi.trans fj.symm)))

end ReplayTable

end SymPlGH.Record.Direct
