module

public import SymPlGH.Even.Direct.Leaf.LeafPetalLayout
public import SymPlGH.Even.Direct.ShapeMixedLetters

/-!
# The separation of the ribbons of a black leaf petal in a written state

See Section 14. At a black leaf petal `{d, e = face d}` and a bare corner
`cy` of the hub other than `e`, the leg and host ribbons the writer reads are distinct, the `Y` ribbons of the three
stems and the old ribbons of the fringe leaves of the face lie outside them (`blackLeaf_separation`), and the pass of
the corner of `d` over its fringe leaves has its separation hypotheses (`leaf_pass_sep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

variable {M : LiveMap}

/-- **The separation of the ribbons of a black leaf petal in a written state** (Section 14): for a bare corner
`cy` of the hub other than `e` and a listing `osy` of the other legs of the COPY node of the hub, the leg and host
ribbons read by the writer are distinct (`master`), the `Y` ribbons of the three stems and the old ribbons of the fringe
leaves of the face lie outside them, each stem has distinct `Y` ribbons, the old ribbons of the fringe leaves are
distinct and differ from the `Y` ribbons of the stems, and the bare corner reads a host ribbon other than the one it
writes and other than its leg. -/
theorem blackLeaf_separation {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (m : Macro) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (b : M.BlackLeafAt d) (cy : ℕ) (cyB : cy ∈ M.blackDarts) (vcy : M.vertex cy = M.vertex (M.face d))
    (cye : cy ≠ M.face d) (osy : List ℕ)
    (hy : (legs (M.vertex (M.face d))).Perm (root (M.face d) :: root cy :: osy)) :
    let e := M.face d
    let master := linkLegs (root d) (stem d) ++ linkLegs (root e) (stem e) ++ linkLegs (root cy) (stem cy) ++ osy ++
      (hostName (M.name d) :: (fringe d).map FringeLeaf.hostOut) ++
      (hostName (M.name e) :: (fringe e).map FringeLeaf.hostOut) ++ [hostName (M.name cy)] ++
      ((fringe d).flatMap fun f => linkLegs f.leg f.links) ++ ((fringe e).flatMap fun f => linkLegs f.leg f.links)
    M.vertex d ≠ M.vertex e ∧
    master.Nodup ∧
    (∀ j ∈ [d,e,cy], ∀ y ∈ chainYs (stem j), y ∉ master) ∧
    (∀ y ∈ (fringe d).flatMap leafOld ++ (fringe e).flatMap leafOld, y ∉ master) ∧
    (∀ j ∈ [d,e,cy], (chainYs (stem j)).Nodup) ∧
    ((fringe d).flatMap leafOld ++ (fringe e).flatMap leafOld).Nodup ∧
    (∀ j ∈ [d,e,cy], ∀ y ∈ chainYs (stem j), y ∉ (fringe d).flatMap leafOld ++ (fringe e).flatMap leafOld) ∧
    (hostIn cy ≠ hostName (M.name cy) ∧ legName (M.name cy) ≠ hostIn cy ∧
      legName (M.name cy) ≠ hostName (M.name cy)) := by
  intro e master
  have col := W.coloured
  have sh := W.shored
  obtain ⟨-,elt,eb,-,ed,-,-,ve,-⟩ := b.facts col sh
  have memB : ∀ i, i < M.count → M.black i = true → i ∈ M.blackDarts := fun i hi hb =>
    (M.mem_blackDarts i).mpr ⟨hi,hb⟩
  have dB := memB d b.lt b.black
  have eB := memB e elt eb
  have vde : M.vertex d ≠ M.vertex e := Ne.symm ve
  have cyd : cy ≠ d := fun h => vde ((congrArg M.vertex h).symm.trans vcy)
  -- the darts at the hub
  set Fy := M.blackDarts.filter fun i => M.vertex i = M.vertex e with hFy
  have inFy : ∀ i, i ∈ Fy ↔ i ∈ M.blackDarts ∧ M.vertex i = M.vertex e := fun i => by simp [hFy]
  have eFy : e ∈ Fy := (inFy e).mpr ⟨eB,rfl⟩
  have cyFy : cy ∈ Fy.erase e := (List.mem_erase_of_ne cye).mpr ((inFy cy).mpr ⟨cyB,vcy⟩)
  have py := W.copyLegs (M.vertex e) (col.vertex_mem_reps e elt)
  set Oy := (Fy.erase e).erase cy with hOy
  have hFyp : Fy.Perm (e :: cy :: Oy) := (List.perm_cons_erase eFy).trans (List.Perm.cons _ (List.perm_cons_erase cyFy))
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
  have OyB : ∀ j ∈ Oy, j ∈ M.blackDarts ∧ M.vertex j = M.vertex e := fun j hj =>
    (inFy j).mp (List.erase_subset (List.erase_subset hj))
  have dFy : d ∉ Fy := fun h => vde ((inFy d).mp h).2
  have ndF : (d :: Fy).Nodup := List.nodup_cons.mpr ⟨dFy,M.blackDarts_nodup.filter _⟩
  have permZ : ([d,e,cy] ++ Oy).Perm (d :: Fy) := by
    refine List.Perm.trans ?_ (List.Perm.cons _ hFyp.symm)
    simp only [List.cons_append,List.nil_append]
    exact List.Perm.refl _
  have ndZ : ([d,e,cy] ++ Oy).Nodup := permZ.nodup_iff.mpr ndF
  set parts : List ((ℕ × ℕ) × List ℕ) :=
    ([((0,d),linkLegs (root d) (stem d)),((0,e),linkLegs (root e) (stem e)),
      ((0,cy),linkLegs (root cy) (stem cy))] ++ Oy.map (fun j => ((0,j),[root j]))) ++
    [((1,d),P (1,d)),((1,e),P (1,e)),((1,cy),[hostName (M.name cy)]),((2,d),P (2,d)),((2,e),P (2,e))] with hparts
  have slotsEq : parts.map Prod.fst = ([d,e,cy] ++ Oy).map (fun j => ((0:ℕ),j)) ++
      [(1,d),(1,e),(1,cy),(2,d),(2,e)] := by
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
      have h₃ : d ≠ cy := Ne.symm cyd
      have h₅ : e ≠ cy := Ne.symm cye
      simp [h₁,h₃,h₅]
    · intro a ha b hb h
      subst h
      obtain ⟨j,-,rfl⟩ := List.mem_map.mp ha
      simp at hb
  have hin : ∀ p ∈ parts, p.1 ∈ S := by
    intro p hp
    simp only [hparts,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map] at hp
    rcases hp with ((rfl | rfl | rfl) | ⟨j,hj,rfl⟩) | rfl | rfl | rfl | rfl | rfl
    · exact slotIn 0 d (by omega) dB
    · exact slotIn 0 e (by omega) eB
    · exact slotIn 0 cy (by omega) cyB
    · exact slotIn 0 j (by omega) (OyB j hj).1
    · exact slotIn 1 d (by omega) dB
    · exact slotIn 1 e (by omega) eB
    · exact slotIn 1 cy (by omega) cyB
    · exact slotIn 2 d (by omega) dB
    · exact slotIn 2 e (by omega) eB
  have hsub : ∀ p ∈ parts, p.2.Subperm (P p.1) := by
    intro p hp
    simp only [hparts,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map] at hp
    rcases hp with ((rfl | rfl | rfl) | ⟨j,hj,rfl⟩) | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact List.Subperm.refl _
      | exact List.singleton_subperm_iff.mpr (head_mem_linkLegs _ _)
      | exact List.singleton_subperm_iff.mpr List.mem_cons_self
  have key := nodup_of_slots P S ndG parts hslots hin hsub
  have flat : parts.flatMap Prod.snd = linkLegs (root d) (stem d) ++ linkLegs (root e) (stem e) ++
      linkLegs (root cy) (stem cy) ++ Oy.map root ++
      (hostName (M.name d) :: (fringe d).map FringeLeaf.hostOut) ++
      (hostName (M.name e) :: (fringe e).map FringeLeaf.hostOut) ++ [hostName (M.name cy)] ++
      ((fringe d).flatMap fun f => linkLegs f.leg f.links) ++ ((fringe e).flatMap fun f => linkLegs f.leg f.links) := by
    simp only [hparts,List.flatMap_append,slots_singletons,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.append_assoc,hP,shapePiece,List.cons_append,List.singleton_append,List.nil_append]
  have permM : master.Perm (parts.flatMap Prod.snd) := by
    rw [flat]
    exact List.Perm.append_right _ (List.Perm.append_right _ (List.Perm.append_right _ (List.Perm.append_right _
      (List.Perm.append_right _ (py₂.append_left _)))))
  have inG : ∀ x ∈ master, x ∈ S.flatMap P := fun x hx => by
    obtain ⟨p,hp,hx'⟩ := List.mem_flatMap.mp (permM.subset hx)
    exact List.mem_flatMap.mpr ⟨p.1,hin p hp,(hsub p hp).subset hx'⟩
  have ysO : ∀ j ∈ M.blackDarts, ∀ y ∈ chainYs (stem j), y ∈ O := fun j hj y hy =>
    List.mem_flatMap.mpr ⟨j,hj,List.mem_append_left _ hy⟩
  have leafO : ∀ j ∈ M.blackDarts, ∀ f ∈ fringe j, ∀ y ∈ leafOld f, y ∈ O := fun j hj f hf y hy =>
    List.mem_flatMap.mpr ⟨j,hj,List.mem_append_right _ (List.mem_flatMap.mpr ⟨f,hf,hy⟩)⟩
  have threeB : ∀ j ∈ [d,e,cy], j ∈ M.blackDarts := fun j hj => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl | rfl <;> assumption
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
  refine ⟨vde,permM.nodup_iff.mpr key,fun j hj y hy hm => sepG y (inG y hm) (ysO j (threeB j hj) y hy),
    fun y hy hm => ?_,fun j hj => W.stemYs j (threeB j hj),ndOld,fun j hj y hy hm => ?_,?_⟩
  · rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨f,hf,hy⟩ := List.mem_flatMap.mp hy
      exact sepG y (inG y hm) (leafO d dB f hf y hy)
    · obtain ⟨f,hf,hy⟩ := List.mem_flatMap.mp hy
      exact sepG y (inG y hm) (leafO e eB f hf y hy)
  · rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨f,hf,hm⟩ := List.mem_flatMap.mp hm
      exact W.stemOld j (threeB j hj) d dB f hf y hy hm
    · obtain ⟨f,hf,hm⟩ := List.mem_flatMap.mp hm
      exact W.stemOld j (threeB j hj) e eB f hf y hy hm
  · have jlt := ((M.mem_blackDarts cy).mp cyB).1
    obtain ⟨p,plt,hp⟩ := col.face_surj cy jlt
    have pB : p ∈ M.blackDarts := memB p plt (by rw [← col.blackFace p plt,hp]; exact ((M.mem_blackDarts cy).mp cyB).2)
    have pj : p ≠ cy := fun h => face_pred_ne col sh plt (by rw [hp,h])
    have inProgram : hostIn cy ∈ P (1,p) := by
      have := hostPath_ins (fringe p) _ _ (W.paths p pB)
      rw [hp] at this
      show hostIn cy ∈ hostName (M.name p) :: (fringe p).map FringeLeaf.hostOut
      rw [← this]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    have inH : hostName (M.name cy) ∈ P (1,cy) := List.mem_cons_self
    have inL : legName (M.name cy) ∈ P (0,cy) := by
      show legName (M.name cy) ∈ linkLegs (root cy) (stem cy)
      rw [← W.ends cy cyB]; exact linkEnd_mem _ _
    exact ⟨fun h => apart 1 p 1 cy _ (by omega) pB (by omega) cyB (by simp [pj]) inProgram (h ▸ inH),
      fun h => apart 0 cy 1 p _ (by omega) cyB (by omega) pB (by simp) inL (h ▸ inProgram),
      fun h => apart 0 cy 1 cy _ (by omega) cyB (by omega) cyB (by simp) inL (h ▸ inH)⟩

/-- **The separation hypotheses of the pass of the corner of `d` at a black leaf petal** (Lemma 14.9): the host ribbon
written by the corner and the ribbons of the fringe leaves after it are distinct; the corner leg and the host ribbon
read by the corner are not among them; the legs and `Y` ribbons of the stem of `d` are not inside the path. -/
theorem leaf_pass_sep {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (m : Macro) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (b : M.BlackLeafAt d) (hub : M.rot (M.rot (M.face d)) ≠ M.face d) :
    (hostName (M.name d) :: (fringe d).flatMap leafRibbons).Nodup ∧
    linkEnd (root d) (stem d) ∉ hostName (M.name d) :: (fringe d).flatMap leafRibbons ∧
    hostIn d ∉ hostName (M.name d) :: (fringe d).flatMap leafRibbons ∧
    (∀ x ∈ linkLegs (root d) (stem d) ++ chainYs (stem d), x ∉ hostName (M.name d) :: pathInternal (fringe d)) := by
  have col := W.coloured
  obtain ⟨-,inB,vay,-,fe,-,-,-,-,-⟩ := blackLeaf_darts T m hostIn legs physical old root stem fringe W d b hub
  have eB : M.face d ∈ M.blackDarts := inB _ (by simp)
  have ayB : M.rot (M.rot (M.face d)) ∈ M.blackDarts := inB _ (by simp)
  obtain ⟨-,ndM,ysOut,oldOut,-,ndOld,ysOld,-⟩ := blackLeaf_separation T m hostIn legs physical old root stem fringe W
    d b (M.rot (M.rot (M.face d))) ayB vay hub _
    (legs_perm_two T m hostIn legs physical old root stem fringe W eB ayB vay hub)
  have inE : hostIn d ∈ hostName (M.name (M.face d)) :: (fringe (M.face d)).map FringeLeaf.hostOut := by
    have := hostPath_ins (fringe (M.face d)) _ _ (W.paths _ eB)
    rw [fe] at this
    rw [← this]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  set master := linkLegs (root d) (stem d) ++ linkLegs (root (M.face d)) (stem (M.face d)) ++
      linkLegs (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d)))) ++
      ((legs (M.vertex (M.face d))).erase (root (M.face d))).erase (root (M.rot (M.rot (M.face d)))) ++
      (hostName (M.name d) :: (fringe d).map FringeLeaf.hostOut) ++
      (hostName (M.name (M.face d)) :: (fringe (M.face d)).map FringeLeaf.hostOut) ++
      [hostName (M.name (M.rot (M.rot (M.face d))))] ++
      ((fringe d).flatMap fun f => linkLegs f.leg f.links) ++
      ((fringe (M.face d)).flatMap fun f => linkLegs f.leg f.links) with hmaster
  have ndOd : ((fringe d).flatMap leafOld).Nodup := (List.nodup_append.mp ndOld).1
  have oldOutD : ∀ y ∈ (fringe d).flatMap leafOld, y ∉ master := fun y hy => oldOut y (List.mem_append_left _ hy)
  -- the ribbons of the path
  have big : ((hostName (M.name d) :: ((fringe d).map FringeLeaf.hostOut ++
      (fringe d).flatMap (fun f => linkLegs f.leg f.links))) ++ (fringe d).flatMap leafOld).Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_iff_count_le_one.mpr fun x =>
      le_trans ?_ (List.nodup_iff_count_le_one.mp ndM x),ndOd,fun a ha b hb e => ?_⟩
    · simp only [hmaster,List.count_append,List.count_cons,List.count_nil]; omega
    · subst e
      refine oldOutD a hb ?_
      rw [hmaster]
      rcases List.mem_cons.mp ha with ha | ha
      · rw [ha]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ List.mem_cons_self))))
      · rcases List.mem_append.mp ha with ha | ha
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ (List.mem_cons_of_mem _ ha)))))
        · exact List.mem_append_left _ (List.mem_append_right _ ha)
  have pPath : (hostName (M.name d) :: (fringe d).flatMap leafRibbons).Perm
      ((hostName (M.name d) :: ((fringe d).map FringeLeaf.hostOut ++
        (fringe d).flatMap (fun f => linkLegs f.leg f.links))) ++ (fringe d).flatMap leafOld) := by
    refine (List.Perm.cons _ (leafRibbons_split (fringe d))).trans ?_
    simp only [List.cons_append,List.append_assoc]
    exact List.Perm.refl _
  have clsPath : ∀ x ∈ hostName (M.name d) :: (fringe d).flatMap leafRibbons,
      (x ∈ hostName (M.name d) :: (fringe d).map FringeLeaf.hostOut ∨
        x ∈ (fringe d).flatMap (fun f => linkLegs f.leg f.links)) ∨ x ∈ (fringe d).flatMap leafOld := by
    intro x hx
    have := pPath.subset hx
    simp only [List.mem_append,List.mem_cons] at this ⊢
    tauto
  have inMaster : ∀ x, (x ∈ hostName (M.name d) :: (fringe d).map FringeLeaf.hostOut ∨
      x ∈ (fringe d).flatMap (fun f => linkLegs f.leg f.links)) → x ∈ master := by
    intro x hx
    rw [hmaster]
    rcases hx with hx | hx
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ hx))))
    · exact List.mem_append_left _ (List.mem_append_right _ hx)
  -- the pieces apart from the path
  have sub2 : ∀ L₁ : List ℕ, (∀ x, (L₁ ++ ((hostName (M.name d) :: (fringe d).map FringeLeaf.hostOut) ++
      (fringe d).flatMap (fun f => linkLegs f.leg f.links))).count x ≤ master.count x) →
      ∀ x ∈ L₁, x ∉ hostName (M.name d) :: (fringe d).flatMap leafRibbons := by
    intro L₁ h x hx hp
    have nd := List.nodup_iff_count_le_one.mpr fun y => le_trans (h y) (List.nodup_iff_count_le_one.mp ndM y)
    rcases clsPath x hp with hq | hq
    · exact (List.nodup_append.mp nd).2.2 x hx x (List.mem_append.mpr hq) rfl
    · exact oldOutD x hq (by
        have := List.count_pos_iff.mpr (List.mem_append_left _ hx : x ∈ L₁ ++
          ((hostName (M.name d) :: (fringe d).map FringeLeaf.hostOut) ++
            (fringe d).flatMap (fun f => linkLegs f.leg f.links)))
        exact List.count_pos_iff.mp (lt_of_lt_of_le this (h x)))
  have apA := sub2 (linkLegs (root d) (stem d)) fun x => by
    simp only [hmaster,List.count_append,List.count_cons,List.count_nil]; omega
  have apE := sub2 (hostName (M.name (M.face d)) :: (fringe (M.face d)).map FringeLeaf.hostOut) fun x => by
    simp only [hmaster,List.count_append,List.count_cons,List.count_nil]; omega
  refine ⟨pPath.nodup_iff.mpr big,apA _ (linkEnd_mem _ _),apE _ inE,fun x hx hp => ?_⟩
  have hp' : x ∈ hostName (M.name d) :: (fringe d).flatMap leafRibbons := by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ ((pathInternal_sublist _).subset hp)
  rcases List.mem_append.mp hx with hx | hx
  · exact apA x hx hp'
  · rcases clsPath x hp' with hq | hq
    · exact ysOut d (by simp) x hx (inMaster x hq)
    · exact ysOld d (by simp) x hx (List.mem_append_left _ hq)

end SymPlGH.Record.Direct
