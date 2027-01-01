module

public import SymPlGH.Even.Direct.Degree.DegreeTwoWritten
public import SymPlGH.Even.Direct.BlackBigonAt

/-!
# The separation of the ribbons of a black bigon move in a written state

See Section 14. In a written state, the ribbons that the writer of a black
bigon reads are told apart by their slots (`shape_separation`): the leg ribbons of the stems of the two corners of
the face and of the two bare corners next to them, the other COPY legs at the two vertices, the host ribbons written
along the two corners of the face and by the two bare corners, and the legs of the fringe leaves of the face. The
`Y` ribbons of the stems and the old ribbons of the fringe leaves lie outside these. The two vertices of the bigon
are distinct, and no bare corner reads the host ribbon it writes: the shores flip along every edge.

* `shore_rot_iter`, `shore_of_vertex`, `face_pred_ne`, `bigon_vertices`.
* `LiveMap.BlackBigonAt.afterFace`: the black dart `rot (rot e)` just after `e = face d` at `y`, the bare corner of `y`.
* `blackBigon_separation`, for any bare corner at `y` other than `e`, and any listing of the other legs of the two
  COPY nodes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

variable {M : LiveMap}

/-- Iterating the rotation stays on the shore of the starting dart. -/
theorem shore_rot_iter (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i) :
    ∀ (n i : ℕ), i < M.count → M.shore (M.rot^[n] i) = M.shore i
  | 0, _, _ => rfl
  | n + 1, i, hi => by
      rw [Function.iterate_succ_apply,shore_rot_iter col sh n (M.rot i) (col.rotLt i hi)]
      exact (sh i hi).1

/-- In a map whose darts all lie on one vertex orbit, all darts have the same shore. -/
theorem shore_of_vertex (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i) {i j : ℕ}
    (hi : i < M.count) (hj : j < M.count) (v : M.vertex i = M.vertex j) : M.shore i = M.shore j := by
  obtain ⟨n,hn⟩ := col.reach_of_vertex i j hi hj v
  rw [← hn,shore_rot_iter col sh n i hi]

/-- No dart is its own face successor: the shores flip along every edge. -/
theorem face_pred_ne (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i) {p : ℕ}
    (hp : p < M.count) : M.face p ≠ p := by
  intro e
  have h₁ := (sh _ (col.pairLt p hp)).1
  have h₂ := (sh p hp).2
  simp only [LiveMap.face] at e
  rw [e,h₂] at h₁
  cases hs : M.shore p <;> simp [hs] at h₁

/-- **The two vertices of a black bigon are distinct.** -/
theorem bigon_vertices (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i) {d : ℕ}
    (b : M.BlackBigonAt d) : M.vertex d ≠ M.vertex (M.face d) := by
  intro v
  have elt : M.face d < M.count := col.face_lt d b.lt
  have h := shore_of_vertex col sh b.lt elt v
  have h₁ := (sh _ (col.pairLt d b.lt)).1
  have h₂ := (sh d b.lt).2
  simp only [LiveMap.face] at h
  rw [h₁,h₂] at h
  cases hs : M.shore d <;> simp [hs] at h

/-- **The bare corner of `y`** (Lemma 14.9): the black dart `rot (rot e)` just after `e = face d` in the rotation at
`y`, across the edge of `e` from the face, is a black dart at `y` other than `e` and `d`, of the shore of `e`. -/
theorem LiveMap.BlackBigonAt.afterFace (h : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    {d : ℕ} (b : M.BlackBigonAt d) :
    let e := M.face d
    let ay := M.rot (M.rot e)
    ay ∈ M.blackDarts ∧ M.vertex ay = M.vertex e ∧ ay ≠ e ∧ ay ≠ d ∧ M.shore ay = M.shore e := by
  intro e ay
  obtain ⟨elt,eb,-,pd,-,pdw,-,-,rpd,-⟩ := b.facts h
  obtain ⟨-,-,-,-,bylt,rby,-,byE,-,-⟩ := b.others h sh
  have r1 := h.rotLt e elt
  have aylt : ay < M.count := h.rotLt _ r1
  have ayb : M.black ay = true := by
    show M.black (M.rot (M.rot e)) = true
    rw [h.black_rot _ r1,h.black_rot e elt,eb]; rfl
  have vay : M.vertex ay = M.vertex e := by
    show M.vertex (M.rot (M.rot e)) = M.vertex e
    rw [h.vertex_rot _ r1,h.vertex_rot e elt]
  have aye : ay ≠ e := by
    intro x
    -- the rotation at `y` would have the two darts `e` and `rot e = pair d` only
    have hre : M.rot e = M.pair d := by
      have := h.rotInj _ r1 _ pd (x.trans rpd.symm)
      exact this
    simp only [LiveMap.bigonErased,List.mem_cons,List.not_mem_nil,or_false,not_or] at byE
    exact byE.2.1 (h.rotInj _ bylt _ elt (rby.trans hre.symm))
  have vde := bigon_vertices h sh b
  refine ⟨(M.mem_blackDarts ay).mpr ⟨aylt,ayb⟩,vay,aye,fun x => vde ((congrArg M.vertex x).symm.trans vay),?_⟩
  show M.shore (M.rot (M.rot e)) = M.shore e
  rw [(sh _ r1).1,(sh e elt).1]

/-- The legs of the COPY node of a vertex are the roots of two of its black darts `r`, `c` and the other legs. -/
theorem legs_perm_two {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (m : Macro) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) {r c : ℕ}
    (rB : r ∈ M.blackDarts) (cB : c ∈ M.blackDarts) (vc : M.vertex c = M.vertex r) (cr : c ≠ r) :
    (legs (M.vertex r)).Perm (root r :: root c :: ((legs (M.vertex r)).erase (root r)).erase (root c)) := by
  have col := W.coloured
  set F := M.blackDarts.filter fun i => M.vertex i = M.vertex r with hF
  have rF : r ∈ F := by simp [hF,rB]
  have cF : c ∈ F.erase r := (List.mem_erase_of_ne cr).mpr (by simp [hF,cB,vc])
  have p := W.copyLegs (M.vertex r) (col.vertex_mem_reps r ((M.mem_blackDarts r).mp rB).1)
  have p₁ := erase_roots _ _ root r rF p
  have rIn : root r ∈ legs (M.vertex r) := p.symm.subset (List.mem_map_of_mem rF)
  have cIn : root c ∈ (legs (M.vertex r)).erase (root r) := p₁.symm.subset (List.mem_map_of_mem cF)
  exact (List.perm_cons_erase rIn).trans (List.Perm.cons _ (List.perm_cons_erase cIn))

/-- **The separation of the ribbons of a black bigon move in a written state** (Section 14): for a bare corner
`cy` at `y` other than `e` and listings `osx`, `osy` of the other legs of the two COPY nodes, the leg and host ribbons
read by the writer are distinct (`master`), the `Y` ribbons of the four stems and the old ribbons of the fringe leaves
of the face lie outside them, each stem has distinct `Y` ribbons, the old ribbons of the fringe leaves are distinct and
differ from the `Y` ribbons of the stems, and each bare corner reads a host ribbon other than the one it writes and
other than its leg. -/
theorem blackBigon_separation {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (m : Macro) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (b : M.BlackBigonAt d) (cy : ℕ) (cyB : cy ∈ M.blackDarts) (vcy : M.vertex cy = M.vertex (M.face d))
    (cye : cy ≠ M.face d) (osx osy : List ℕ)
    (hx : (legs (M.vertex d)).Perm (root d :: root (M.rotBefore (M.pair (M.face d))) :: osx))
    (hy : (legs (M.vertex (M.face d))).Perm (root (M.face d) :: root cy :: osy)) :
    let e := M.face d
    let bx := M.rotBefore (M.pair e)
    let master := linkLegs (root d) (stem d) ++ linkLegs (root bx) (stem bx) ++ linkLegs (root e) (stem e) ++
      linkLegs (root cy) (stem cy) ++ osx ++ osy ++ (hostName (M.name d) :: (fringe d).map FringeLeaf.hostOut) ++
      (hostName (M.name e) :: (fringe e).map FringeLeaf.hostOut) ++ [hostName (M.name bx),hostName (M.name cy)] ++
      ((fringe d).flatMap fun f => linkLegs f.leg f.links) ++ ((fringe e).flatMap fun f => linkLegs f.leg f.links)
    M.vertex d ≠ M.vertex e ∧
    master.Nodup ∧
    (∀ j ∈ [d,bx,e,cy], ∀ y ∈ chainYs (stem j), y ∉ master) ∧
    (∀ y ∈ (fringe d).flatMap leafOld ++ (fringe e).flatMap leafOld, y ∉ master) ∧
    (∀ j ∈ [d,bx,e,cy], (chainYs (stem j)).Nodup) ∧
    ((fringe d).flatMap leafOld ++ (fringe e).flatMap leafOld).Nodup ∧
    (∀ j ∈ [d,bx,e,cy], ∀ y ∈ chainYs (stem j), y ∉ (fringe d).flatMap leafOld ++ (fringe e).flatMap leafOld) ∧
    (∀ j ∈ [bx,cy], hostIn j ≠ hostName (M.name j) ∧ legName (M.name j) ≠ hostIn j ∧
      legName (M.name j) ≠ hostName (M.name j)) := by
  intro e bx master
  have col := W.coloured
  have sh := W.shored
  obtain ⟨elt,eb,-,-,-,-,-,-,-,ed⟩ := b.facts col
  obtain ⟨bxlt,-,bxb,bxE,-,-,-,-,vbx,-⟩ := b.others col sh
  have memB : ∀ i, i < M.count → M.black i = true → i ∈ M.blackDarts := fun i hi hb =>
    (M.mem_blackDarts i).mpr ⟨hi,hb⟩
  have dB := memB d b.lt b.black
  have eB := memB e elt eb
  have bxB := memB bx bxlt bxb
  have vde := bigon_vertices col sh b
  simp only [LiveMap.bigonErased,List.mem_cons,List.not_mem_nil,or_false,not_or] at bxE
  obtain ⟨bxd,bxe,-,-⟩ := bxE
  have cyd : cy ≠ d := fun h => vde ((congrArg M.vertex h).symm.trans vcy)
  have bxcy : bx ≠ cy := fun h => vde (vbx.symm.trans ((congrArg M.vertex h).trans vcy))
  -- the darts at the two vertices
  set Fx := M.blackDarts.filter fun i => M.vertex i = M.vertex d with hFx
  set Fy := M.blackDarts.filter fun i => M.vertex i = M.vertex e with hFy
  have inFx : ∀ i, i ∈ Fx ↔ i ∈ M.blackDarts ∧ M.vertex i = M.vertex d := fun i => by simp [hFx]
  have inFy : ∀ i, i ∈ Fy ↔ i ∈ M.blackDarts ∧ M.vertex i = M.vertex e := fun i => by simp [hFy]
  have dFx : d ∈ Fx := (inFx d).mpr ⟨dB,rfl⟩
  have bxFx : bx ∈ Fx.erase d := (List.mem_erase_of_ne bxd).mpr ((inFx bx).mpr ⟨bxB,vbx⟩)
  have eFy : e ∈ Fy := (inFy e).mpr ⟨eB,rfl⟩
  have cyFy : cy ∈ Fy.erase e := (List.mem_erase_of_ne cye).mpr ((inFy cy).mpr ⟨cyB,vcy⟩)
  have px := W.copyLegs (M.vertex d) (col.vertex_mem_reps d b.lt)
  have py := W.copyLegs (M.vertex e) (col.vertex_mem_reps e elt)
  set Ox := (Fx.erase d).erase bx with hOx
  set Oy := (Fy.erase e).erase cy with hOy
  have hFxp : Fx.Perm (d :: bx :: Ox) := (List.perm_cons_erase dFx).trans (List.Perm.cons _ (List.perm_cons_erase bxFx))
  have hFyp : Fy.Perm (e :: cy :: Oy) := (List.perm_cons_erase eFy).trans (List.Perm.cons _ (List.perm_cons_erase cyFy))
  have px₂ : osx.Perm (Ox.map root) := by
    have h₁ : (root d :: root bx :: osx).Perm (root d :: root bx :: Ox.map root) :=
      (hx.symm.trans px).trans (by simpa using hFxp.map root)
    exact (h₁.cons_inv).cons_inv
  have py₂ : osy.Perm (Oy.map root) := by
    have h₁ : (root e :: root cy :: osy).Perm (root e :: root cy :: Oy.map root) :=
      (hy.symm.trans py).trans (by simpa using hFyp.map root)
    exact (h₁.cons_inv).cons_inv
  -- the slots
  obtain ⟨ndG,sepG⟩ := shape_separation T M m W.wf hostIn legs physical old root stem fringe col W.nodes W.phys W.ends
    W.copyLegs W.paths
  set P := shapePiece M root stem fringe with hP
  set S := shapeSlots M with hS
  set O := M.blackDarts.flatMap (shapeOld stem fringe) with hO
  have slotIn : ∀ k j, k < 3 → j ∈ M.blackDarts → (k,j) ∈ S := fun k j hk hj => mem_shapeSlots M k j hk hj
  have OxB : ∀ j ∈ Ox, j ∈ M.blackDarts ∧ M.vertex j = M.vertex d := fun j hj =>
    (inFx j).mp (List.erase_subset (List.erase_subset hj))
  have OyB : ∀ j ∈ Oy, j ∈ M.blackDarts ∧ M.vertex j = M.vertex e := fun j hj =>
    (inFy j).mp (List.erase_subset (List.erase_subset hj))
  have ndF : (Fx ++ Fy).Nodup := List.nodup_append.mpr ⟨M.blackDarts_nodup.filter _,M.blackDarts_nodup.filter _,
    fun a ha b hb h => by
      subst h
      exact vde (((inFx a).mp ha).2.symm.trans ((inFy a).mp hb).2)⟩
  have permZ : ([d,bx,e,cy] ++ Ox ++ Oy).Perm (Fx ++ Fy) := by
    refine List.Perm.trans ?_ (hFxp.symm.append hFyp.symm)
    rw [List.perm_iff_count]; intro a
    simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]
    omega
  have ndZ : ([d,bx,e,cy] ++ Ox ++ Oy).Nodup := permZ.nodup_iff.mpr ndF
  set parts : List ((ℕ × ℕ) × List ℕ) :=
    ([((0,d),linkLegs (root d) (stem d)),((0,bx),linkLegs (root bx) (stem bx)),((0,e),linkLegs (root e) (stem e)),
      ((0,cy),linkLegs (root cy) (stem cy))] ++ Ox.map (fun j => ((0,j),[root j])) ++
      Oy.map (fun j => ((0,j),[root j]))) ++
    [((1,d),P (1,d)),((1,e),P (1,e)),((1,bx),[hostName (M.name bx)]),((1,cy),[hostName (M.name cy)]),
      ((2,d),P (2,d)),((2,e),P (2,e))] with hparts
  have slotsEq : parts.map Prod.fst = ([d,bx,e,cy] ++ Ox ++ Oy).map (fun j => ((0:ℕ),j)) ++
      [(1,d),(1,e),(1,bx),(1,cy),(2,d),(2,e)] := by
    simp [hparts,List.map_map,Function.comp_def]
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_append,List.mem_append]
    at ndZ
  have hslots : (parts.map Prod.fst).Nodup := by
    rw [slotsEq]
    refine List.nodup_append.mpr ⟨?_,?_,?_⟩
    · refine List.Nodup.map (fun a b h => by simpa using h) ?_
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_append,List.mem_append]
      exact ndZ
    · have h₁ : d ≠ e := Ne.symm ed
      have h₂ : d ≠ bx := Ne.symm bxd
      have h₃ : d ≠ cy := Ne.symm cyd
      have h₄ : e ≠ bx := Ne.symm bxe
      have h₅ : e ≠ cy := Ne.symm cye
      simp [h₁,h₂,h₃,h₄,h₅,bxcy]
    · intro a ha b hb h
      subst h
      obtain ⟨j,-,rfl⟩ := List.mem_map.mp ha
      simp at hb
  have hin : ∀ p ∈ parts, p.1 ∈ S := by
    intro p hp
    simp only [hparts,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map] at hp
    rcases hp with (((rfl | rfl | rfl | rfl) | ⟨j,hj,rfl⟩) | ⟨j,hj,rfl⟩) | rfl | rfl | rfl | rfl | rfl | rfl
    · exact slotIn 0 d (by omega) dB
    · exact slotIn 0 bx (by omega) bxB
    · exact slotIn 0 e (by omega) eB
    · exact slotIn 0 cy (by omega) cyB
    · exact slotIn 0 j (by omega) (OxB j hj).1
    · exact slotIn 0 j (by omega) (OyB j hj).1
    · exact slotIn 1 d (by omega) dB
    · exact slotIn 1 e (by omega) eB
    · exact slotIn 1 bx (by omega) bxB
    · exact slotIn 1 cy (by omega) cyB
    · exact slotIn 2 d (by omega) dB
    · exact slotIn 2 e (by omega) eB
  have hsub : ∀ p ∈ parts, p.2.Subperm (P p.1) := by
    intro p hp
    simp only [hparts,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map] at hp
    rcases hp with (((rfl | rfl | rfl | rfl) | ⟨j,hj,rfl⟩) | ⟨j,hj,rfl⟩) | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact List.Subperm.refl _
      | exact List.singleton_subperm_iff.mpr (head_mem_linkLegs _ _)
      | exact List.singleton_subperm_iff.mpr List.mem_cons_self
  have key := nodup_of_slots P S ndG parts hslots hin hsub
  have flat : parts.flatMap Prod.snd = linkLegs (root d) (stem d) ++ linkLegs (root bx) (stem bx) ++
      linkLegs (root e) (stem e) ++ linkLegs (root cy) (stem cy) ++ Ox.map root ++ Oy.map root ++
      (hostName (M.name d) :: (fringe d).map FringeLeaf.hostOut) ++
      (hostName (M.name e) :: (fringe e).map FringeLeaf.hostOut) ++ [hostName (M.name bx),hostName (M.name cy)] ++
      ((fringe d).flatMap fun f => linkLegs f.leg f.links) ++ ((fringe e).flatMap fun f => linkLegs f.leg f.links) := by
    simp only [hparts,List.flatMap_append,slots_singletons,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.append_assoc,hP,shapePiece,List.cons_append,List.singleton_append,List.nil_append]
  have permM : master.Perm (parts.flatMap Prod.snd) := by
    rw [flat]
    refine List.Perm.append_right _ (List.Perm.append_right _ (List.Perm.append_right _ (List.Perm.append_right _
      (List.Perm.append_right _ ((px₂.append_left _).append py₂)))))
  have inG : ∀ x ∈ master, x ∈ S.flatMap P := fun x hx => by
    obtain ⟨p,hp,hx'⟩ := List.mem_flatMap.mp (permM.subset hx)
    exact List.mem_flatMap.mpr ⟨p.1,hin p hp,(hsub p hp).subset hx'⟩
  have ysO : ∀ j ∈ M.blackDarts, ∀ y ∈ chainYs (stem j), y ∈ O := fun j hj y hy =>
    List.mem_flatMap.mpr ⟨j,hj,List.mem_append_left _ hy⟩
  have leafO : ∀ j ∈ M.blackDarts, ∀ f ∈ fringe j, ∀ y ∈ leafOld f, y ∈ O := fun j hj f hf y hy =>
    List.mem_flatMap.mpr ⟨j,hj,List.mem_append_right _ (List.mem_flatMap.mpr ⟨f,hf,hy⟩)⟩
  have fourB : ∀ j ∈ [d,bx,e,cy], j ∈ M.blackDarts := fun j hj => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl <;> assumption
  have apart : ∀ k j k' j' x, k < 3 → j ∈ M.blackDarts → k' < 3 → j' ∈ M.blackDarts → (k,j) ≠ (k',j') →
      x ∈ P (k,j) → x ∈ P (k',j') → False := fun k j k' j' _ hk hj hk' hj' ne hx hx' =>
    slot_apart P S ndG (slotIn k j hk hj) (slotIn k' j' hk' hj') ne hx hx'
  have ndOld : ((fringe d).flatMap leafOld ++ (fringe e).flatMap leafOld).Nodup := by
    have sub : [d,e].Subperm M.blackDarts :=
      (List.nodup_cons.mpr ⟨by simpa using fun h => ed h.symm,List.nodup_singleton _⟩).subperm (by
        intro i hi
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
        rcases hi with rfl | rfl <;> assumption)
    obtain ⟨l,pl,sl⟩ := sub
    have big : (M.blackDarts.flatMap fun i => (fringe i).flatMap leafOld).Nodup := W.leafOlds
    have := (pl.flatMap_right (fun i => (fringe i).flatMap leafOld)).nodup_iff.mp (big.sublist (sl.flatMap _))
    simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using this
  refine ⟨vde,permM.nodup_iff.mpr key,fun j hj y hy hm => sepG y (inG y hm) (ysO j (fourB j hj) y hy),
    fun y hy hm => ?_,fun j hj => W.stemYs j (fourB j hj),ndOld,fun j hj y hy hm => ?_,fun j hj => ?_⟩
  · rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨f,hf,hy⟩ := List.mem_flatMap.mp hy
      exact sepG y (inG y hm) (leafO d dB f hf y hy)
    · obtain ⟨f,hf,hy⟩ := List.mem_flatMap.mp hy
      exact sepG y (inG y hm) (leafO e eB f hf y hy)
  · rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨f,hf,hm⟩ := List.mem_flatMap.mp hm
      exact W.stemOld j (fourB j hj) d dB f hf y hy hm
    · obtain ⟨f,hf,hm⟩ := List.mem_flatMap.mp hm
      exact W.stemOld j (fourB j hj) e eB f hf y hy hm
  · have jB : j ∈ M.blackDarts := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl <;> assumption
    have jlt := ((M.mem_blackDarts j).mp jB).1
    obtain ⟨p,plt,hp⟩ := col.face_surj j jlt
    have pB : p ∈ M.blackDarts := memB p plt (by rw [← col.blackFace p plt,hp]; exact ((M.mem_blackDarts j).mp jB).2)
    have pj : p ≠ j := fun h => face_pred_ne col sh plt (by rw [hp,h])
    have inProgram : hostIn j ∈ P (1,p) := by
      have := hostPath_ins (fringe p) _ _ (W.paths p pB)
      rw [hp] at this
      show hostIn j ∈ hostName (M.name p) :: (fringe p).map FringeLeaf.hostOut
      rw [← this]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    have inH : hostName (M.name j) ∈ P (1,j) := List.mem_cons_self
    have inL : legName (M.name j) ∈ P (0,j) := by
      show legName (M.name j) ∈ linkLegs (root j) (stem j)
      rw [← W.ends j jB]; exact linkEnd_mem _ _
    refine ⟨fun h => apart 1 p 1 j _ (by omega) pB (by omega) jB (by simp [pj]) inProgram (h ▸ inH),
      fun h => apart 0 j 1 p _ (by omega) jB (by omega) pB (by simp) inL (h ▸ inProgram),
      fun h => apart 0 j 1 j _ (by omega) jB (by omega) jB (by simp) inL (h ▸ inH)⟩

end SymPlGH.Record.Direct
