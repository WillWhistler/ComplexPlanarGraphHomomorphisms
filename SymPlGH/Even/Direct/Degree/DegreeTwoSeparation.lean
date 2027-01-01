module

public import SymPlGH.Even.Direct.ShapeCounts

/-!
# The separation of the ribbons of a degree-two move in a written state

See Section 14. The seven separation hypotheses of
`ReplayTable.tag0WriteA_value` hold in a written state (`degreeTwo_separation`): the leg and host
ribbons of the region are told apart by their slots (`shape_separation`), the `Y` ribbons of one stem are
distinct, stems at different vertices share no `Y` ribbon, the old ribbons of the fringe leaves are distinct
and differ from the `Y` ribbons of the stems. The host ribbon read by the corner of `x` is written by the
corner (or the last fringe leaf) of the dart `p` with `face p = dx`, which is of the other shore: the core is
bipartite, so the black face of the move has at least four corners.

* `leafRibbons_split`, `pathInternal_mem`, `erase_roots`, `nodup_slots_old`.
* `degreeTwo_separation`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

/-- The ribbons of the leaves of a path: their outgoing host ribbons, their legs and their old ribbons. -/
theorem leafRibbons_split (fs : List FringeLeaf) :
    (fs.flatMap leafRibbons).Perm (fs.map FringeLeaf.hostOut ++ fs.flatMap (fun f => linkLegs f.leg f.links) ++
      fs.flatMap leafOld) := by
  rw [List.perm_iff_count]; intro x
  rw [List.count_append,List.count_append,List.count_flatMap,List.count_flatMap,List.count_flatMap,count_map_sum]
  simp only [Function.comp_def,leafRibbons,leafOld,List.count_cons,List.count_append,List.count_nil,
    List.sum_map_add,List.map_const',List.sum_replicate,smul_zero]
  omega

/-- A leaf ribbon is the host output, a leg or an old ribbon of the leaf. -/
theorem mem_leafRibbons {f : FringeLeaf} {e : ℕ} (h : e ∈ leafRibbons f) :
    e = f.hostOut ∨ e ∈ linkLegs f.leg f.links ∨ e ∈ leafOld f := by
  simp only [leafRibbons,leafOld,List.mem_cons,List.mem_append] at h ⊢
  tauto

/-- An internal ribbon of a path is a host output or a leg of one of its leaves. -/
theorem pathInternal_mem {e : ℕ} : ∀ fs : List FringeLeaf, e ∈ pathInternal fs →
    e ∈ fs.map FringeLeaf.hostOut ∨ e ∈ fs.flatMap (fun f => linkLegs f.leg f.links)
  | [], h => absurd h List.not_mem_nil
  | [f], h => Or.inr (by simpa [pathInternal] using h)
  | f :: g :: rest, h => by
      simp only [pathInternal,List.mem_cons,List.mem_append] at h
      rcases h with h | h | h
      · exact Or.inl (by simp [h])
      · exact Or.inr (List.mem_flatMap.mpr ⟨f,List.mem_cons_self,h⟩)
      · rcases pathInternal_mem (g :: rest) h with h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr (by rw [List.flatMap_cons]; exact List.mem_append_right _ h)

/-- The other legs of a COPY node are the roots of the other darts at its vertex. -/
theorem erase_roots (l F : List ℕ) (root : ℕ → ℕ) (dx : ℕ) (hdx : dx ∈ F) (p : l.Perm (F.map root)) :
    (l.erase (root dx)).Perm ((F.erase dx).map root) := by
  refine (p.erase _).trans ?_
  have q := ((List.perm_cons_erase hdx).map root).erase (root dx)
  rw [List.map_cons,List.erase_cons_head] at q
  exact q

/-- Flattening singleton slot lists gives the mapped roots. -/
theorem slots_singletons (root : ℕ → ℕ) : ∀ l : List ℕ,
    (l.map fun j => ((0,j),[root j])).flatMap Prod.snd = l.map root
  | [] => rfl
  | j :: l => by rw [List.map_cons,List.flatMap_cons,slots_singletons root l]; rfl

/-- **Slot ribbons and old ribbons together**: a list of slot ribbons, each part in its own slot, followed by
a duplicate-free list of old ribbons, is duplicate-free. -/
theorem nodup_slots_old {α : Type} (P : α → List ℕ) (S : List α) (O : List ℕ) (nd : (S.flatMap P).Nodup)
    (sep : ∀ e ∈ S.flatMap P, e ∉ O) (parts : List (α × List ℕ)) (hslots : (parts.map Prod.fst).Nodup)
    (hin : ∀ p ∈ parts, p.1 ∈ S) (hsub : ∀ p ∈ parts, p.2.Subperm (P p.1)) (old : List ℕ) (ndOld : old.Nodup)
    (hOld : ∀ e ∈ old, e ∈ O) : (parts.flatMap Prod.snd ++ old).Nodup := by
  refine List.nodup_append.mpr ⟨nodup_of_slots P S nd parts hslots hin hsub,ndOld,fun a ha b hb e => ?_⟩
  subst e
  obtain ⟨p,hp,ha⟩ := List.mem_flatMap.mp ha
  exact sep a (List.mem_flatMap.mpr ⟨p.1,hin p hp,(hsub p hp).subset ha⟩) (hOld a hb)

/-- **The separation of the ribbons of a degree-two move in a written state** (for Lemma 14.13): the seven
lists of `ReplayTable.tag0WriteA_value` (the contraction of the stem of `z`, the connecting path, the
stems at `x` and `x'`, the physical ribbons of the connection, the `Y` ribbons of the two stems and the
ribbons kept by the contraction). The hypotheses are the clauses of `Shape`: the coherence of the shores,
the `Y` ribbons of one stem distinct, stems at different vertices without common `Y` ribbon, the old
ribbons of the fringe leaves distinct and apart from the `Y` ribbons of the stems. -/
theorem degreeTwo_separation {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M : LiveMap) (m : Macro)
    (wf : m.WellFormed) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (col : M.Coloured)
    (hn : m.2.2.Perm (M.corners T.L hostIn ++ M.copies T.L legs ++ ([] : List (List ℕ)).map (copyNode T.L) ++
      physical ++ old))
    (hPhys : physical.Perm (M.blackDarts.flatMap fun i =>
      linkNodes (T.strip (M.shore i)) (root i) (stem i) ++ (fringe i).flatMap (FringeLeaf.nodes T)))
    (hEnd : ∀ i ∈ M.blackDarts, linkEnd (root i) (stem i) = legName (M.name i))
    (hLegs : ∀ v ∈ M.vertexReps, (legs v).Perm ((M.blackDarts.filter fun i => M.vertex i = v).map root))
    (hPath : ∀ i ∈ M.blackDarts, HostPath (hostName (M.name i)) (fringe i) (hostIn (M.face i)))
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    (stemY : ∀ i ∈ M.blackDarts, ∀ j ∈ M.blackDarts, ∀ f ∈ fringe j, ∀ y ∈ (stem i).flatMap (fun l => [l.1,l.2.1]),
      y ∉ f.input :: f.links.flatMap fun l => [l.1,l.2.1])
    (ysNodup : ∀ i ∈ M.blackDarts, ((stem i).flatMap fun l => [l.1,l.2.1]).Nodup)
    (ysApart : ∀ i ∈ M.blackDarts, ∀ j ∈ M.blackDarts, M.vertex i ≠ M.vertex j →
      ∀ y ∈ (stem i).flatMap (fun l => [l.1,l.2.1]), y ∉ (stem j).flatMap fun l => [l.1,l.2.1])
    (leafNodup : (M.blackDarts.flatMap fun i =>
      (fringe i).flatMap fun f => f.input :: f.links.flatMap fun l => [l.1,l.2.1]).Nodup)
    (d : ℕ) (z : M.DegreeTwoAt d) :
    let dz := M.degreeTwoBlack d; let dx := M.pair (M.rot dz); let dx' := M.face dz
    (hostIn dz :: hostName (M.name dz) :: (linkLegs (root dz) (stem dz) ++ chainYs (stem dz))).Nodup ∧
    (hostName (M.name dx) :: (fringe dx ++ fringe dz).flatMap leafRibbons).Nodup ∧
    ((rotateAt (root dx) (legs (M.vertex dx))).tail ++ (linkLegs (root dx) (stem dx) ++ chainYs (stem dx))).Nodup ∧
    ((rotateAt (root dx') (legs (M.vertex dx'))).tail ++ (linkLegs (root dx') (stem dx') ++ chainYs (stem dx'))).Nodup ∧
    ((rotateAt (root dx) (legs (M.vertex dx))).tail ++ linkLegs (root dx) (stem dx) ++
        ((rotateAt (root dx') (legs (M.vertex dx'))).tail ++ linkLegs (root dx') (stem dx')) ++
        (hostIn dx :: hostName (M.name dx) :: (fringe dx ++ fringe dz).flatMap leafRibbons ++
          [hostName (M.name dx')])).Nodup ∧
    (∀ y ∈ chainYs (stem dx) ++ chainYs (stem dx'),
        y ∉ (rotateAt (root dx) (legs (M.vertex dx))).tail ++ linkLegs (root dx) (stem dx) ++
          ((rotateAt (root dx') (legs (M.vertex dx'))).tail ++ linkLegs (root dx') (stem dx')) ++
          hostName (M.name dx) :: pathInternal (fringe dx ++ fringe dz)) ∧
    (∀ e ∈ hostIn dx :: hostName (M.name dx) :: (fringe dx ++ fringe dz).flatMap leafRibbons ++
          ((rotateAt (root dx) (legs (M.vertex dx))).tail ++ (linkLegs (root dx) (stem dx) ++ chainYs (stem dx))) ++
          ((rotateAt (root dx') (legs (M.vertex dx'))).tail ++ (linkLegs (root dx') (stem dx') ++ chainYs (stem dx'))) ++
          [hostName (M.name dx')],
        e ∉ linkLegs (root dz) (stem dz) ∧ e ∉ (stemPairs (hostIn dz) (hostName (M.name dz)) (stem dz)).map Prod.snd) ∧
    (hostIn dx :: hostName (M.name dx) :: (linkLegs (root dx) (stem dx) ++ chainYs (stem dx))).Nodup ∧
    (hostIn dx' :: hostName (M.name dx') :: (linkLegs (root dx') (stem dx') ++ chainYs (stem dx'))).Nodup ∧
    (∀ e ∈ hostIn dx :: hostName (M.name dx) :: (linkLegs (root dx) (stem dx) ++ chainYs (stem dx)),
      e ∉ linkLegs (root dz) (stem dz) ∧ e ∉ (stemPairs (hostIn dz) (hostName (M.name dz)) (stem dz)).map Prod.snd) ∧
    (∀ e ∈ hostIn dz :: hostName (M.name dz) :: (linkLegs (root dz) (stem dz) ++ chainYs (stem dz)),
      e ∉ linkLegs (root dx') (stem dx') ∧
        e ∉ (stemPairs (hostIn dx') (hostName (M.name dx')) (stem dx')).map Prod.snd) := by
  dsimp only
  obtain ⟨dzlt,dzb,-,facedx,dxb,dx'b,-,-,dx'lt⟩ := z.facts col
  have vNd := z.vertices col
  obtain ⟨-,sx',-⟩ := z.shores col sh
  set dz := M.degreeTwoBlack d with hdz
  set dx := M.pair (M.rot dz) with hdx
  set dx' := M.face dz with hdx'
  have rzlt := col.rotLt dz dzlt
  have dxlt : dx < M.count := col.pairLt _ rzlt
  have memB : ∀ i, i < M.count → M.black i = true → i ∈ M.blackDarts := fun i hi hb =>
    (M.mem_blackDarts i).mpr ⟨hi,hb⟩
  have dzB := memB dz dzlt dzb
  have dxB := memB dx dxlt dxb
  have dx'B := memB dx' dx'lt dx'b
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,
    not_false_eq_true] at vNd
  obtain ⟨⟨vzx,vzx'⟩,vxx'⟩ := vNd
  have dzx : dz ≠ dx := fun e => vzx (by rw [e])
  have dzx' : dz ≠ dx' := fun e => vzx' (by rw [e])
  have dxx' : dx ≠ dx' := fun e => vxx' (by rw [e])
  obtain ⟨p,plt,hp⟩ := col.face_surj dx dxlt
  have pB : p ∈ M.blackDarts := memB p plt (by rw [← col.blackFace p plt,hp]; exact dxb)
  have sp : M.shore dx = !M.shore p := by
    rw [← hp]; simp only [LiveMap.face]; rw [(sh _ (col.pairLt p plt)).1,(sh p plt).2]
  have pdx : p ≠ dx := by intro e; rw [e] at sp; cases h : M.shore dx <;> simp [h] at sp
  have pdx' : p ≠ dx' := by intro e; rw [e,sx'] at sp; cases h : M.shore dx <;> simp [h] at sp
  have pdz : p ≠ dz := by intro e; apply dxx'; rw [← hp,e]
  obtain ⟨ndG,sepG⟩ := shape_separation T M m wf hostIn legs physical old root stem fringe col hn hPhys hEnd hLegs hPath
  set P := shapePiece M root stem fringe with hP
  set S := shapeSlots M with hS
  set O := M.blackDarts.flatMap (shapeOld stem fringe) with hO
  have slotIn : ∀ k j, k < 3 → j ∈ M.blackDarts → (k,j) ∈ S := fun k j hk hj => mem_shapeSlots M k j hk hj
  have apart : ∀ k j k' j' e, k < 3 → j ∈ M.blackDarts → k' < 3 → j' ∈ M.blackDarts → (k,j) ≠ (k',j') →
      e ∈ P (k,j) → e ∈ P (k',j') → False := fun k j k' j' _ hk hj hk' hj' ne he he' =>
    slot_apart P S ndG (slotIn k j hk hj) (slotIn k' j' hk' hj') ne he he'
  have pieceNd : ∀ k j, k < 3 → j ∈ M.blackDarts → (P (k,j)).Nodup := fun k j hk hj =>
    (List.nodup_flatMap.mp ndG).1 _ (slotIn k j hk hj)
  have GO : ∀ k j e, k < 3 → j ∈ M.blackDarts → e ∈ P (k,j) → e ∉ O := fun k j e hk hj he =>
    sepG e (List.mem_flatMap.mpr ⟨(k,j),slotIn k j hk hj,he⟩)
  have ysO : ∀ j ∈ M.blackDarts, ∀ y ∈ chainYs (stem j), y ∈ O := fun j hj y hy =>
    List.mem_flatMap.mpr ⟨j,hj,List.mem_append_left _ hy⟩
  have leafO : ∀ j ∈ M.blackDarts, ∀ f ∈ fringe j, ∀ y ∈ leafOld f, y ∈ O := fun j hj f hf y hy =>
    List.mem_flatMap.mpr ⟨j,hj,List.mem_append_right _ (List.mem_flatMap.mpr ⟨f,hf,hy⟩)⟩
  have P1 : ∀ j, P (1,j) = hostName (M.name j) :: (fringe j).map FringeLeaf.hostOut := fun j => rfl
  have P2 : ∀ j, P (2,j) = (fringe j).flatMap fun f => linkLegs f.leg f.links := fun j => rfl
  have outMem : ∀ j, ∀ f ∈ fringe j, f.hostOut ∈ P (1,j) := fun j f hf =>
    List.mem_cons_of_mem _ (List.mem_map_of_mem hf)
  have legMem : ∀ j, ∀ f ∈ fringe j, ∀ e ∈ linkLegs f.leg f.links, e ∈ P (2,j) := fun j f hf e he =>
    List.mem_flatMap.mpr ⟨f,hf,he⟩
  -- the host ribbons read by the corners of `z` and `x`
  have hostInMem : ∀ j ∈ M.blackDarts, hostIn (M.face j) ∈ P (1,j) := by
    intro j hj
    rw [P1,← hostPath_ins (fringe j) _ _ (hPath j hj)]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have inDz : hostIn dz ∈ P (1,dx) := by have := hostInMem dx dxB; rwa [facedx] at this
  have inDx : hostIn dx ∈ P (1,p) := by have := hostInMem p pB; rwa [hp] at this
  -- the other legs at a vertex are the roots of the other darts there
  have memOfor : ∀ x, ∀ j, j ∈ (M.blackDarts.filter fun i => M.vertex i = M.vertex x).erase x ↔
      j ≠ x ∧ j ∈ M.blackDarts ∧ M.vertex j = M.vertex x := by
    intro x j
    rw [(M.blackDarts_nodup.filter _).mem_erase_iff]
    simp
  have Ofor : ∀ x ∈ M.blackDarts, ((rotateAt (root x) (legs (M.vertex x))).tail).Perm
      (((M.blackDarts.filter fun i => M.vertex i = M.vertex x).erase x).map root) := fun x hx =>
    (rotateAt_tail_perm ((hLegs _ (col.vertex_mem_reps x ((M.mem_blackDarts x).mp hx).1)).symm.subset
      (List.mem_map_of_mem (List.mem_filter.mpr ⟨hx,by simp⟩)))).trans
    (erase_roots _ _ root x (List.mem_filter.mpr ⟨hx,by simp⟩)
      (hLegs _ (col.vertex_mem_reps x ((M.mem_blackDarts x).mp hx).1)))
  have clsO : ∀ x ∈ M.blackDarts, ∀ e ∈ (rotateAt (root x) (legs (M.vertex x))).tail,
      ∃ j ∈ M.blackDarts, j ≠ x ∧ M.vertex j = M.vertex x ∧ e ∈ P (0,j) := by
    intro x hx e he
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ((Ofor x hx).subset he)
    obtain ⟨n,b,v⟩ := (memOfor x j).mp hj
    exact ⟨j,b,n,v,head_mem_linkLegs _ _⟩
  have clsX : ∀ x ∈ M.blackDarts, ∀ e ∈ (rotateAt (root x) (legs (M.vertex x))).tail ++ linkLegs (root x) (stem x),
      ∃ j ∈ M.blackDarts, M.vertex j = M.vertex x ∧ e ∈ P (0,j) := by
    intro x hx e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨j,jB,-,v,hj⟩ := clsO x hx e he
      exact ⟨j,jB,v,hj⟩
    · exact ⟨x,hx,rfl,he⟩
  have sepStem : ∀ x ∈ M.blackDarts,
      ((rotateAt (root x) (legs (M.vertex x))).tail ++ (linkLegs (root x) (stem x) ++ chainYs (stem x))).Nodup := by
    intro x hx
    have ndO : ((rotateAt (root x) (legs (M.vertex x))).tail).Nodup := by
      refine (Ofor x hx).nodup_iff.mpr (List.Nodup.map_on ?_ ((M.blackDarts_nodup.filter _).erase x))
      intro a ha b hb e
      obtain ⟨-,aB,-⟩ := (memOfor x a).mp ha
      obtain ⟨-,bB,-⟩ := (memOfor x b).mp hb
      by_contra ne
      exact apart 0 a 0 b (root a) (by omega) aB (by omega) bB (by simp [ne]) (head_mem_linkLegs _ _)
        (by rw [e]; exact head_mem_linkLegs _ _)
    refine List.nodup_append.mpr ⟨ndO,List.nodup_append.mpr ⟨pieceNd 0 x (by omega) hx,ysNodup x hx,?_⟩,?_⟩
    · intro a ha b hb e
      exact GO 0 x a (by omega) hx ha (by rw [e]; exact ysO x hx b hb)
    · intro a ha b hb e
      obtain ⟨j,jB,jx,-,hj⟩ := clsO x hx a ha
      rcases List.mem_append.mp hb with hb | hb
      · exact apart 0 j 0 x a (by omega) jB (by omega) hx (by simp [jx]) hj (by rw [e]; exact hb)
      · exact GO 0 j a (by omega) jB hj (by rw [e]; exact ysO x hx b hb)
  -- the contraction of the stem of `z`
  have sZ : (hostIn dz :: hostName (M.name dz) :: (linkLegs (root dz) (stem dz) ++ chainYs (stem dz))).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨?_,List.nodup_append.mpr ⟨pieceNd 0 dz (by omega) dzB,
      ysNodup dz dzB,fun a ha b hb e => GO 0 dz a (by omega) dzB ha (by rw [e]; exact ysO dz dzB b hb)⟩⟩⟩
    · intro h
      rcases List.mem_cons.mp h with h | h
      · exact apart 1 dx 1 dz _ (by omega) dxB (by omega) dzB (by simp [Ne.symm dzx]) inDz
          (by rw [h]; exact List.mem_cons_self)
      · rcases List.mem_append.mp h with h | h
        · exact apart 1 dx 0 dz _ (by omega) dxB (by omega) dzB (by simp) inDz h
        · exact GO 1 dx _ (by omega) dxB inDz (ysO dz dzB _ h)
    · intro h
      rcases List.mem_append.mp h with h | h
      · exact apart 1 dz 0 dz _ (by omega) dzB (by omega) dzB (by simp) List.mem_cons_self h
      · exact GO 1 dz _ (by omega) dzB List.mem_cons_self (ysO dz dzB _ h)
  -- the connecting path
  have sPath : (hostName (M.name dx) :: (fringe dx ++ fringe dz).flatMap leafRibbons).Nodup := by
    have ndOld : ((fringe dx ++ fringe dz).flatMap leafOld).Nodup := by
      have sub : [dx,dz].Subperm M.blackDarts :=
        (List.nodup_cons.mpr ⟨by simp [Ne.symm dzx],List.nodup_singleton _⟩).subperm (by
          intro i hi
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
          rcases hi with rfl | rfl <;> assumption)
      obtain ⟨l,pl,sl⟩ := sub
      have big : (M.blackDarts.flatMap fun i => (fringe i).flatMap leafOld).Nodup := leafNodup
      have := (pl.flatMap_right (fun i => (fringe i).flatMap leafOld)).nodup_iff.mp (big.sublist (sl.flatMap _))
      rw [List.flatMap_append]
      simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using this
    have key := nodup_slots_old P S O ndG sepG
      [((1,dx),P (1,dx)),((1,dz),(fringe dz).map FringeLeaf.hostOut),((2,dx),P (2,dx)),((2,dz),P (2,dz))]
      (by simp [Ne.symm dzx,dzx])
      (by
        intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact slotIn 1 dx (by omega) dxB
        · exact slotIn 1 dz (by omega) dzB
        · exact slotIn 2 dx (by omega) dxB
        · exact slotIn 2 dz (by omega) dzB)
      (by
        intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact List.Subperm.refl _
        · exact (List.sublist_cons_self _ _).subperm
        · exact List.Subperm.refl _
        · exact List.Subperm.refl _)
      _ ndOld (by
        intro e he
        obtain ⟨f,hf,he⟩ := List.mem_flatMap.mp he
        rcases List.mem_append.mp hf with hf | hf
        · exact leafO dx dxB f hf e he
        · exact leafO dz dzB f hf e he)
    refine (List.Perm.nodup_iff ?_).mp key
    rw [List.perm_iff_count]; intro x
    have c := (leafRibbons_split (fringe dx ++ fringe dz)).count_eq x
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,P1,P2,List.map_append,List.flatMap_append,
      List.count_append,List.count_cons] at c ⊢
    omega
  -- the classes of the ribbons of the connecting path
  have clsPath : ∀ e ∈ hostName (M.name dx) :: (fringe dx ++ fringe dz).flatMap leafRibbons,
      (∃ k j, 1 ≤ k ∧ k < 3 ∧ (j = dx ∨ j = dz) ∧ e ∈ P (k,j)) ∨ e ∈ O := by
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact Or.inl ⟨1,dx,le_refl _,by omega,Or.inl rfl,List.mem_cons_self⟩
    obtain ⟨f,hf,he⟩ := List.mem_flatMap.mp he
    have hj : ∃ j, (j = dx ∨ j = dz) ∧ j ∈ M.blackDarts ∧ f ∈ fringe j := by
      rcases List.mem_append.mp hf with hf | hf
      · exact ⟨dx,Or.inl rfl,dxB,hf⟩
      · exact ⟨dz,Or.inr rfl,dzB,hf⟩
    obtain ⟨j,jd,jB,fj⟩ := hj
    rcases mem_leafRibbons he with rfl | he | he
    · exact Or.inl ⟨1,j,le_refl _,by omega,jd,outMem j f fj⟩
    · exact Or.inl ⟨2,j,by omega,by omega,jd,legMem j f fj e he⟩
    · exact Or.inr (leafO j jB f fj e he)
  have jB : ∀ j, (j = dx ∨ j = dz) → j ∈ M.blackDarts := fun j h => by rcases h with rfl | rfl <;> assumption
  -- the physical ribbons of the connection
  have sPhys : ((rotateAt (root dx) (legs (M.vertex dx))).tail ++ linkLegs (root dx) (stem dx) ++
      ((rotateAt (root dx') (legs (M.vertex dx'))).tail ++ linkLegs (root dx') (stem dx')) ++
      (hostIn dx :: hostName (M.name dx) :: (fringe dx ++ fringe dz).flatMap leafRibbons ++
        [hostName (M.name dx')])).Nodup := by
    have ndX := (sepStem dx dxB).sublist (List.Sublist.append_left (List.sublist_append_left _ _) _)
    have ndX' := (sepStem dx' dx'B).sublist (List.Sublist.append_left (List.sublist_append_left _ _) _)
    have hx'Mem : hostName (M.name dx') ∈ P (1,dx') := List.mem_cons_self
    have ndH : (hostIn dx :: hostName (M.name dx) :: (fringe dx ++ fringe dz).flatMap leafRibbons ++
        [hostName (M.name dx')]).Nodup := by
      refine List.nodup_append.mpr ⟨List.nodup_cons.mpr ⟨fun h => ?_,sPath⟩,List.nodup_singleton _,?_⟩
      · rcases clsPath _ h with ⟨k,j,k1,k3,jd,hk⟩ | hO'
        · refine apart 1 p k j _ (by omega) pB k3 (jB j jd) ?_ inDx hk
          intro e; simp only [Prod.mk.injEq] at e
          rcases jd with rfl | rfl
          · exact pdx e.2
          · exact pdz e.2
        · exact GO 1 p _ (by omega) pB inDx hO'
      · intro a ha b hb e
        rw [List.mem_singleton] at hb
        subst hb; subst e
        rcases List.mem_cons.mp ha with h | h
        · exact apart 1 p 1 dx' _ (by omega) pB (by omega) dx'B (by simp [pdx']) (h ▸ inDx) hx'Mem
        · rcases clsPath _ h with ⟨k,j,_,k3,jd,hk⟩ | hO'
          · refine apart k j 1 dx' _ k3 (jB j jd) (by omega) dx'B ?_ hk hx'Mem
            intro e; simp only [Prod.mk.injEq] at e
            rcases jd with rfl | rfl
            · exact dxx' e.2
            · exact dzx' e.2
          · exact GO 1 dx' _ (by omega) dx'B hx'Mem hO'
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨ndX,ndX',?_⟩,ndH,?_⟩
    · intro a ha b hb e
      subst e
      obtain ⟨j,jB',vj,hj⟩ := clsX dx dxB a ha
      obtain ⟨j',jB'',vj',hj'⟩ := clsX dx' dx'B a hb
      refine apart 0 j 0 j' a (by omega) jB' (by omega) jB'' ?_ hj hj'
      intro e; simp only [Prod.mk.injEq] at e
      exact vxx' (by rw [← vj,← vj',e.2])
    · intro a ha b hb e
      subst e
      have cl : ∃ j ∈ M.blackDarts, a ∈ P (0,j) := by
        rcases List.mem_append.mp ha with ha | ha
        · obtain ⟨j,jB',-,hj⟩ := clsX dx dxB a ha; exact ⟨j,jB',hj⟩
        · obtain ⟨j,jB',-,hj⟩ := clsX dx' dx'B a ha; exact ⟨j,jB',hj⟩
      obtain ⟨j,jB',hj⟩ := cl
      rcases List.mem_append.mp hb with hb | hb
      · rcases List.mem_cons.mp hb with h | h
        · exact apart 0 j 1 p a (by omega) jB' (by omega) pB (by simp) hj (h ▸ inDx)
        · rcases clsPath _ h with ⟨k,j',k1,k3,jd,hk⟩ | hO'
          · exact apart 0 j k j' a (by omega) jB' k3 (jB j' jd) (by simp; omega) hj hk
          · exact GO 0 j a (by omega) jB' hj hO'
      · rw [List.mem_singleton] at hb
        exact apart 0 j 1 dx' a (by omega) jB' (by omega) dx'B (by simp) hj (hb ▸ hx'Mem)
  -- the `Y` ribbons of the two stems
  have sYs : ∀ y ∈ chainYs (stem dx) ++ chainYs (stem dx'),
      y ∉ (rotateAt (root dx) (legs (M.vertex dx))).tail ++ linkLegs (root dx) (stem dx) ++
        ((rotateAt (root dx') (legs (M.vertex dx'))).tail ++ linkLegs (root dx') (stem dx')) ++
        hostName (M.name dx) :: pathInternal (fringe dx ++ fringe dz) := by
    intro y hy h
    have yO : y ∈ O := by
      rcases List.mem_append.mp hy with hy | hy
      · exact ysO dx dxB y hy
      · exact ysO dx' dx'B y hy
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨j,jB',-,hj⟩ := clsX dx dxB y h; exact GO 0 j y (by omega) jB' hj yO
      · obtain ⟨j,jB',-,hj⟩ := clsX dx' dx'B y h; exact GO 0 j y (by omega) jB' hj yO
    · rcases List.mem_cons.mp h with h | h
      · exact GO 1 dx y (by omega) dxB (h ▸ List.mem_cons_self) yO
      · rcases pathInternal_mem _ h with h | h
        · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
          rcases List.mem_append.mp hf with hf | hf
          · exact GO 1 dx _ (by omega) dxB (outMem dx f hf) yO
          · exact GO 1 dz _ (by omega) dzB (outMem dz f hf) yO
        · obtain ⟨f,hf,he⟩ := List.mem_flatMap.mp h
          rcases List.mem_append.mp hf with hf | hf
          · exact GO 2 dx y (by omega) dxB (legMem dx f hf y he) yO
          · exact GO 2 dz y (by omega) dzB (legMem dz f hf y he) yO
  -- the ribbons kept by the contraction of the stem of `z`
  have pairsMem : ∀ e, e ∈ (stemPairs (hostIn dz) (hostName (M.name dz)) (stem dz)).map Prod.snd →
      e = hostName (M.name dz) ∨ e ∈ chainYs (stem dz) := by
    intro e he
    simp only [stemPairs,List.map_cons,List.map_map,List.mem_cons,List.mem_map,Function.comp_def] at he
    rcases he with h | ⟨l,hl,rfl⟩
    · exact Or.inl h
    · exact Or.inr (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)
  have zName : hostName (M.name dz) ∈ P (1,dz) := List.mem_cons_self
  have fixG : ∀ k j e, k < 3 → j ∈ M.blackDarts → (k,j) ≠ (0,dz) → (k,j) ≠ (1,dz) → e ∈ P (k,j) →
      e ∉ linkLegs (root dz) (stem dz) ∧ e ∉ (stemPairs (hostIn dz) (hostName (M.name dz)) (stem dz)).map Prod.snd := by
    intro k j e hk hj n0 n1 he
    refine ⟨fun h => apart k j 0 dz e hk hj (by omega) dzB n0 he h,fun h => ?_⟩
    rcases pairsMem e h with h | h
    · exact apart k j 1 dz e hk hj (by omega) dzB n1 he (h ▸ zName)
    · exact GO k j e hk hj he (ysO dz dzB e h)
  have fixO : ∀ e ∈ O, e ∉ chainYs (stem dz) →
      e ∉ linkLegs (root dz) (stem dz) ∧ e ∉ (stemPairs (hostIn dz) (hostName (M.name dz)) (stem dz)).map Prod.snd := by
    intro e eO nY
    refine ⟨fun h => GO 0 dz e (by omega) dzB h eO,fun h => ?_⟩
    rcases pairsMem e h with h | h
    · exact GO 1 dz e (by omega) dzB (h ▸ zName) eO
    · exact nY h
  have fixOut : ∀ f ∈ fringe dz,
      f.hostOut ∉ linkLegs (root dz) (stem dz) ∧
        f.hostOut ∉ (stemPairs (hostIn dz) (hostName (M.name dz)) (stem dz)).map Prod.snd := by
    intro f hf
    refine ⟨fun h => apart 1 dz 0 dz _ (by omega) dzB (by omega) dzB (by simp) (outMem dz f hf) h,fun h => ?_⟩
    rcases pairsMem _ h with h | h
    · have nd := pieceNd 1 dz (by omega) dzB
      rw [P1] at nd
      exact (List.nodup_cons.mp nd).1 (h ▸ List.mem_map_of_mem hf)
    · exact GO 1 dz _ (by omega) dzB (outMem dz f hf) (ysO dz dzB _ h)
  have fixX : ∀ x ∈ M.blackDarts, M.vertex x ≠ M.vertex dz →
      ∀ e ∈ (rotateAt (root x) (legs (M.vertex x))).tail ++ (linkLegs (root x) (stem x) ++ chainYs (stem x)),
        e ∉ linkLegs (root dz) (stem dz) ∧
          e ∉ (stemPairs (hostIn dz) (hostName (M.name dz)) (stem dz)).map Prod.snd := by
    intro x hx vx e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨j,jB',-,vj,hj⟩ := clsO x hx e he
      have jz : j ≠ dz := fun h => vx (by rw [← vj,h])
      exact fixG 0 j e (by omega) jB' (by simp [jz]) (by simp) hj
    · rcases List.mem_append.mp he with he | he
      · have xz : x ≠ dz := fun h => vx (by rw [h])
        exact fixG 0 x e (by omega) hx (by simp [xz]) (by simp) he
      · exact fixO e (ysO x hx e he) (ysApart x hx dz dzB vx e he)
  have sFixed : ∀ e ∈ hostIn dx :: hostName (M.name dx) :: (fringe dx ++ fringe dz).flatMap leafRibbons ++
        ((rotateAt (root dx) (legs (M.vertex dx))).tail ++ (linkLegs (root dx) (stem dx) ++ chainYs (stem dx))) ++
        ((rotateAt (root dx') (legs (M.vertex dx'))).tail ++ (linkLegs (root dx') (stem dx') ++ chainYs (stem dx'))) ++
        [hostName (M.name dx')],
      e ∉ linkLegs (root dz) (stem dz) ∧
        e ∉ (stemPairs (hostIn dz) (hostName (M.name dz)) (stem dz)).map Prod.snd := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · rcases List.mem_append.mp he with he | he
        · rcases List.mem_cons.mp he with rfl | he
          · exact fixG 1 p _ (by omega) pB (by simp) (by simp [pdz]) inDx
          rcases List.mem_cons.mp he with rfl | he
          · exact fixG 1 dx _ (by omega) dxB (by simp) (by simp [Ne.symm dzx]) List.mem_cons_self
          obtain ⟨f,hf,he⟩ := List.mem_flatMap.mp he
          rcases mem_leafRibbons he with rfl | he | he
          · rcases List.mem_append.mp hf with hf | hf
            · exact fixG 1 dx _ (by omega) dxB (by simp) (by simp [Ne.symm dzx]) (outMem dx f hf)
            · exact fixOut f hf
          · rcases List.mem_append.mp hf with hf | hf
            · exact fixG 2 dx e (by omega) dxB (by simp) (by simp) (legMem dx f hf e he)
            · exact fixG 2 dz e (by omega) dzB (by simp) (by simp) (legMem dz f hf e he)
          · have hj : ∃ j ∈ M.blackDarts, f ∈ fringe j := by
              rcases List.mem_append.mp hf with hf | hf
              · exact ⟨dx,dxB,hf⟩
              · exact ⟨dz,dzB,hf⟩
            obtain ⟨j,jB',fj⟩ := hj
            exact fixO e (leafO j jB' f fj e he) fun hY => stemY dz dzB j jB' f fj e hY he
        · exact fixX dx dxB (Ne.symm vzx) e he
      · exact fixX dx' dx'B (Ne.symm vzx') e he
    · rw [List.mem_singleton] at he
      subst he
      exact fixG 1 dx' _ (by omega) dx'B (by simp) (by simp [Ne.symm dzx']) List.mem_cons_self
  -- the corners of the neighbours, for the moves where a neighbour has degree two
  have qOf : ∀ j ∈ M.blackDarts, ∃ q ∈ M.blackDarts, q ≠ j ∧ hostIn j ∈ P (1,q) := by
    intro j hj
    obtain ⟨jlt,jb⟩ := (M.mem_blackDarts j).mp hj
    obtain ⟨q,qlt,hq⟩ := col.face_surj j jlt
    have qB : q ∈ M.blackDarts := memB q qlt (by rw [← col.blackFace q qlt,hq]; exact jb)
    refine ⟨q,qB,fun e => ?_,by have := hostInMem q qB; rwa [hq] at this⟩
    rw [e] at hq
    have sf : M.shore (M.face j) = !M.shore j := by
      simp only [LiveMap.face]; rw [(sh _ (col.pairLt j jlt)).1,(sh j jlt).2]
    rw [hq] at sf
    cases h : M.shore j <;> simp [h] at sf
  have sCorner : ∀ j ∈ M.blackDarts,
      (hostIn j :: hostName (M.name j) :: (linkLegs (root j) (stem j) ++ chainYs (stem j))).Nodup := by
    intro j hj
    obtain ⟨q,qB,qj,hq⟩ := qOf j hj
    refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨?_,List.nodup_append.mpr ⟨pieceNd 0 j (by omega) hj,
      ysNodup j hj,fun a ha b hb e => GO 0 j a (by omega) hj ha (by rw [e]; exact ysO j hj b hb)⟩⟩⟩
    · intro h
      rcases List.mem_cons.mp h with h | h
      · exact apart 1 q 1 j _ (by omega) qB (by omega) hj (by simp [qj]) hq (by rw [h]; exact List.mem_cons_self)
      · rcases List.mem_append.mp h with h | h
        · exact apart 1 q 0 j _ (by omega) qB (by omega) hj (by simp) hq h
        · exact GO 1 q _ (by omega) qB hq (ysO j hj _ h)
    · intro h
      rcases List.mem_append.mp h with h | h
      · exact apart 1 j 0 j _ (by omega) hj (by omega) hj (by simp) List.mem_cons_self h
      · exact GO 1 j _ (by omega) hj List.mem_cons_self (ysO j hj _ h)
  have fixedX : ∀ e ∈ hostIn dx :: hostName (M.name dx) :: (linkLegs (root dx) (stem dx) ++ chainYs (stem dx)),
      e ∉ linkLegs (root dz) (stem dz) ∧
        e ∉ (stemPairs (hostIn dz) (hostName (M.name dz)) (stem dz)).map Prod.snd := by
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact fixG 1 p _ (by omega) pB (by simp) (by simp [pdz]) inDx
    rcases List.mem_cons.mp he with rfl | he
    · exact fixG 1 dx _ (by omega) dxB (by simp) (by simp [Ne.symm dzx]) List.mem_cons_self
    · exact fixX dx dxB (Ne.symm vzx) e (List.mem_append_right _ he)
  have pairsMem' : ∀ e, e ∈ (stemPairs (hostIn dx') (hostName (M.name dx')) (stem dx')).map Prod.snd →
      e = hostName (M.name dx') ∨ e ∈ chainYs (stem dx') := by
    intro e he
    simp only [stemPairs,List.map_cons,List.map_map,List.mem_cons,List.mem_map,Function.comp_def] at he
    rcases he with h | ⟨l,hl,rfl⟩
    · exact Or.inl h
    · exact Or.inr (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)
  have x'Name : hostName (M.name dx') ∈ P (1,dx') := List.mem_cons_self
  have fixedZ' : ∀ e ∈ hostIn dz :: hostName (M.name dz) :: (linkLegs (root dz) (stem dz) ++ chainYs (stem dz)),
      e ∉ linkLegs (root dx') (stem dx') ∧
        e ∉ (stemPairs (hostIn dx') (hostName (M.name dx')) (stem dx')).map Prod.snd := by
    have slotCase : ∀ k j e, k < 3 → j ∈ M.blackDarts → j ≠ dx' → e ∈ P (k,j) →
        e ∉ linkLegs (root dx') (stem dx') ∧
          e ∉ (stemPairs (hostIn dx') (hostName (M.name dx')) (stem dx')).map Prod.snd := by
      intro k j e hk hj jx he
      refine ⟨fun h => apart k j 0 dx' e hk hj (by omega) dx'B (by simp [jx]) he h,fun h => ?_⟩
      rcases pairsMem' e h with h | h
      · exact apart k j 1 dx' e hk hj (by omega) dx'B (by simp [jx]) he (h ▸ x'Name)
      · exact GO k j e hk hj he (ysO dx' dx'B e h)
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact slotCase 1 dx _ (by omega) dxB dxx' inDz
    rcases List.mem_cons.mp he with rfl | he
    · exact slotCase 1 dz _ (by omega) dzB dzx' List.mem_cons_self
    rcases List.mem_append.mp he with he | he
    · exact slotCase 0 dz e (by omega) dzB dzx' he
    · have eO := ysO dz dzB e he
      refine ⟨fun h => GO 0 dx' e (by omega) dx'B h eO,fun h => ?_⟩
      rcases pairsMem' e h with h | h
      · exact GO 1 dx' e (by omega) dx'B (h ▸ x'Name) eO
      · exact ysApart dz dzB dx' dx'B vzx' e he h
  exact ⟨sZ,sPath,sepStem dx dxB,sepStem dx' dx'B,sPhys,sYs,sFixed,sCorner dx dxB,sCorner dx' dx'B,fixedX,fixedZ'⟩

end SymPlGH.Record.Direct
