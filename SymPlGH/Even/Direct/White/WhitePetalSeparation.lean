module

public import SymPlGH.Even.Direct.Degree.DegreeTwoSeparation
public import SymPlGH.Even.Direct.Degree.DegreeTwoShape
public import SymPlGH.Even.Direct.White.WhitePetalAt

/-!
# The separation of the ribbons of the move of a white leaf petal in a written state

See Section 14. For a white leaf petal at `d` whose hub has degree at least
four, with `a = pair d` (the corner `P_i`), `dv = rot d` (the corner of the leaf) and `b = face dv` (the corner `P_j`),
the separation hypotheses of the front of the move (`petalFront_spec`) hold in a written state (`petal_separation`): the
leg and host ribbons of the region are told apart by their slots (`shape_separation`), the `Y` ribbons of one stem are
distinct, stems at different vertices share no `Y` ribbon, the old ribbons of the fringe leaves are distinct and differ
from the `Y` ribbons of the stems. The host ribbon read by `P_i` is written by the corner (or the last fringe leaf) of
the dart `p` before `a` in the black face, a fourth black dart (`WhitePetalAt.facePred`). The nodes of the region of
the move are listed first (`petal_nodes`): the COPY node, stem and corner of the leaf, the corner `P_i` with the two
fringes, the stem of `P_i`, the hub COPY node with the stem of `P_j`, the corner `P_j` and its fringe.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

/-- **The separation of the ribbons of the move of a white leaf petal in a written state** (Section 14): the
lists of `petalFront_spec` (the contraction of the stem of the leaf, the host interval, the stem of `P_j` with the other
legs of the hub, the stem of `P_i`, the physical ribbons of the loop passage, the `Y` ribbons of the two hub stems and
the ribbons kept by the contraction), and the root of `P_i` among the other legs of the hub read from the root of
`P_j`. The hypotheses are the clauses of `Shape`. -/
theorem petal_separation {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M : LiveMap) (m : Macro)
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
    (d : ℕ) (w : M.WhitePetalAt d) (hub : M.face (M.rot d) ≠ M.pair d) :
    let a := M.pair d; let dv := M.rot d; let b := M.face dv
    (hostIn dv :: hostName (M.name dv) :: (linkLegs (root dv) (stem dv) ++ chainYs (stem dv))).Nodup ∧
    (hostName (M.name a) :: (fringe a ++ fringe dv).flatMap leafRibbons).Nodup ∧
    ((rotateAt (root b) (legs (M.vertex b))).tail ++ (linkLegs (root b) (stem b) ++ chainYs (stem b))).Nodup ∧
    ((linkLegs (root a) (stem a)).tail ++ chainYs (stem a)).Nodup ∧
    ((rotateAt (root b) (legs (M.vertex b))).tail ++ linkLegs (root b) (stem b) ++ (linkLegs (root a) (stem a)).tail ++
        (hostIn a :: hostName (M.name a) :: (fringe a ++ fringe dv).flatMap leafRibbons ++
          [hostName (M.name b)])).Nodup ∧
    (∀ y ∈ chainYs (stem a) ++ chainYs (stem b),
        y ∉ (rotateAt (root b) (legs (M.vertex b))).tail ++ linkLegs (root b) (stem b) ++
          (linkLegs (root a) (stem a)).tail ++ hostName (M.name a) :: pathInternal (fringe a ++ fringe dv)) ∧
    (∀ e ∈ hostIn a :: hostName (M.name a) :: (fringe a ++ fringe dv).flatMap leafRibbons ++
          ((rotateAt (root b) (legs (M.vertex b))).tail ++ (linkLegs (root b) (stem b) ++ chainYs (stem b))) ++
          ((linkLegs (root a) (stem a)).tail ++ chainYs (stem a)) ++ [hostName (M.name b)],
        e ∉ linkLegs (root dv) (stem dv) ∧ e ∉ (stemPairs (hostIn dv) (hostName (M.name dv)) (stem dv)).map Prod.snd) ∧
    root a ∈ (rotateAt (root b) (legs (M.vertex b))).tail := by
  dsimp only
  obtain ⟨alt,dvlt,blt,ab,dvb,bb,faceA,-,-,-,-,-,vdv,vb,va,-,-⟩ := w.facts col sh
  obtain ⟨p,plt,hp,pbl,pa,pdv,pb⟩ := w.facePred col sh hub
  set a := M.pair d with ha
  set dv := M.rot d with hdv
  set b := M.face dv with hb
  have memB : ∀ i, i < M.count → M.black i = true → i ∈ M.blackDarts := fun i hi hb =>
    (M.mem_blackDarts i).mpr ⟨hi,hb⟩
  have aB := memB a alt ab
  have dvB := memB dv dvlt dvb
  have bB := memB b blt bb
  have pB := memB p plt pbl
  have adv : a ≠ dv := fun e => va (by rw [e]; exact vdv)
  have bdv : b ≠ dv := fun e => va (by rw [← vb,e]; exact vdv)
  have ab' : a ≠ b := fun e => hub e.symm
  have vadv : M.vertex a ≠ M.vertex dv := by rw [vdv]; exact va
  have vbdv : M.vertex b ≠ M.vertex dv := by rw [vb]; exact vadv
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
  have P0 : ∀ j, P (0,j) = linkLegs (root j) (stem j) := fun j => rfl
  have P1 : ∀ j, P (1,j) = hostName (M.name j) :: (fringe j).map FringeLeaf.hostOut := fun j => rfl
  have P2 : ∀ j, P (2,j) = (fringe j).flatMap fun f => linkLegs f.leg f.links := fun j => rfl
  have outMem : ∀ j, ∀ f ∈ fringe j, f.hostOut ∈ P (1,j) := fun j f hf =>
    List.mem_cons_of_mem _ (List.mem_map_of_mem hf)
  have legMem : ∀ j, ∀ f ∈ fringe j, ∀ e ∈ linkLegs f.leg f.links, e ∈ P (2,j) := fun j f hf e he =>
    List.mem_flatMap.mpr ⟨f,hf,he⟩
  have hostInMem : ∀ j ∈ M.blackDarts, hostIn (M.face j) ∈ P (1,j) := by
    intro j hj
    rw [P1,← hostPath_ins (fringe j) _ _ (hPath j hj)]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have inDv : hostIn dv ∈ P (1,a) := by have := hostInMem a aB; rwa [faceA] at this
  have inA : hostIn a ∈ P (1,p) := by have := hostInMem p pB; rwa [hp] at this
  -- the other legs at the hub are the roots of the other darts there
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
      ∃ j ∈ M.blackDarts, j ≠ x ∧ M.vertex j = M.vertex x ∧ e = root j := by
    intro x hx e he
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ((Ofor x hx).subset he)
    obtain ⟨n,b',v⟩ := (memOfor x j).mp hj
    exact ⟨j,b',n,v,rfl⟩
  have rootMem : ∀ j, root j ∈ P (0,j) := fun j => head_mem_linkLegs _ _
  have sepStem : ∀ x ∈ M.blackDarts,
      ((rotateAt (root x) (legs (M.vertex x))).tail ++ (linkLegs (root x) (stem x) ++ chainYs (stem x))).Nodup := by
    intro x hx
    have ndO : ((rotateAt (root x) (legs (M.vertex x))).tail).Nodup := by
      refine (Ofor x hx).nodup_iff.mpr (List.Nodup.map_on ?_ ((M.blackDarts_nodup.filter _).erase x))
      intro a' ha' b' hb' e
      obtain ⟨-,aB',-⟩ := (memOfor x a').mp ha'
      obtain ⟨-,bB',-⟩ := (memOfor x b').mp hb'
      by_contra ne
      exact apart 0 a' 0 b' (root a') (by omega) aB' (by omega) bB' (by simp [ne]) (rootMem a')
        (by rw [e]; exact rootMem b')
    refine List.nodup_append.mpr ⟨ndO,List.nodup_append.mpr ⟨pieceNd 0 x (by omega) hx,ysNodup x hx,?_⟩,?_⟩
    · intro a' ha' b' hb' e
      exact GO 0 x a' (by omega) hx ha' (by rw [e]; exact ysO x hx b' hb')
    · intro a' ha' b' hb' e
      obtain ⟨j,jB,jx,-,rfl⟩ := clsO x hx a' ha'
      rcases List.mem_append.mp hb' with hb' | hb'
      · exact apart 0 j 0 x _ (by omega) jB (by omega) hx (by simp [jx]) (rootMem j) (by rw [e]; exact hb')
      · exact GO 0 j _ (by omega) jB (rootMem j) (by rw [e]; exact ysO x hx b' hb')
  -- the contraction of the stem of the leaf
  have sV : (hostIn dv :: hostName (M.name dv) :: (linkLegs (root dv) (stem dv) ++ chainYs (stem dv))).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨?_,List.nodup_append.mpr ⟨pieceNd 0 dv (by omega) dvB,
      ysNodup dv dvB,fun a' ha' b' hb' e => GO 0 dv a' (by omega) dvB ha' (by rw [e]; exact ysO dv dvB b' hb')⟩⟩⟩
    · intro h
      rcases List.mem_cons.mp h with h | h
      · exact apart 1 a 1 dv _ (by omega) aB (by omega) dvB (by simp [adv]) inDv
          (by rw [h]; exact List.mem_cons_self)
      · rcases List.mem_append.mp h with h | h
        · exact apart 1 a 0 dv _ (by omega) aB (by omega) dvB (by simp) inDv h
        · exact GO 1 a _ (by omega) aB inDv (ysO dv dvB _ h)
    · intro h
      rcases List.mem_append.mp h with h | h
      · exact apart 1 dv 0 dv _ (by omega) dvB (by omega) dvB (by simp) List.mem_cons_self h
      · exact GO 1 dv _ (by omega) dvB List.mem_cons_self (ysO dv dvB _ h)
  -- the host interval
  have sPath : (hostName (M.name a) :: (fringe a ++ fringe dv).flatMap leafRibbons).Nodup := by
    have ndOld : ((fringe a ++ fringe dv).flatMap leafOld).Nodup := by
      have sub : [a,dv].Subperm M.blackDarts :=
        (List.nodup_cons.mpr ⟨by simp [adv],List.nodup_singleton _⟩).subperm (by
          intro i hi
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
          rcases hi with rfl | rfl <;> assumption)
      obtain ⟨l,pl,sl⟩ := sub
      have big : (M.blackDarts.flatMap fun i => (fringe i).flatMap leafOld).Nodup := leafNodup
      have := (pl.flatMap_right (fun i => (fringe i).flatMap leafOld)).nodup_iff.mp (big.sublist (sl.flatMap _))
      rw [List.flatMap_append]
      simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using this
    have key := nodup_slots_old P S O ndG sepG
      [((1,a),P (1,a)),((1,dv),(fringe dv).map FringeLeaf.hostOut),((2,a),P (2,a)),((2,dv),P (2,dv))]
      (by simp [adv,Ne.symm adv])
      (by
        intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact slotIn 1 a (by omega) aB
        · exact slotIn 1 dv (by omega) dvB
        · exact slotIn 2 a (by omega) aB
        · exact slotIn 2 dv (by omega) dvB)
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
        · exact leafO a aB f hf e he
        · exact leafO dv dvB f hf e he)
    refine (List.Perm.nodup_iff ?_).mp key
    rw [List.perm_iff_count]; intro x
    have c := (leafRibbons_split (fringe a ++ fringe dv)).count_eq x
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,P1,P2,List.map_append,List.flatMap_append,
      List.count_append,List.count_cons] at c ⊢
    omega
  have clsPath : ∀ e ∈ hostName (M.name a) :: (fringe a ++ fringe dv).flatMap leafRibbons,
      (∃ k j, 1 ≤ k ∧ k < 3 ∧ (j = a ∨ j = dv) ∧ e ∈ P (k,j)) ∨ e ∈ O := by
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact Or.inl ⟨1,a,le_refl _,by omega,Or.inl rfl,List.mem_cons_self⟩
    obtain ⟨f,hf,he⟩ := List.mem_flatMap.mp he
    have hj : ∃ j, (j = a ∨ j = dv) ∧ j ∈ M.blackDarts ∧ f ∈ fringe j := by
      rcases List.mem_append.mp hf with hf | hf
      · exact ⟨a,Or.inl rfl,aB,hf⟩
      · exact ⟨dv,Or.inr rfl,dvB,hf⟩
    obtain ⟨j,jd,jB,fj⟩ := hj
    rcases mem_leafRibbons he with rfl | he | he
    · exact Or.inl ⟨1,j,le_refl _,by omega,jd,outMem j f fj⟩
    · exact Or.inl ⟨2,j,by omega,by omega,jd,legMem j f fj e he⟩
    · exact Or.inr (leafO j jB f fj e he)
  have jB : ∀ j, (j = a ∨ j = dv) → j ∈ M.blackDarts := fun j h => by rcases h with rfl | rfl <;> assumption
  -- the stem of `P_i` without its root
  have tailA : ∀ e ∈ (linkLegs (root a) (stem a)).tail, e ∈ P (0,a) ∧ e ≠ root a := by
    intro e he
    have nd := pieceNd 0 a (by omega) aB
    rw [P0,linkLegs_eq_cons_tail] at nd
    refine ⟨by rw [P0,linkLegs_eq_cons_tail]; exact List.mem_cons_of_mem _ he,fun h => ?_⟩
    rw [h] at he
    exact (List.nodup_cons.mp nd).1 he
  have sX : ((linkLegs (root a) (stem a)).tail ++ chainYs (stem a)).Nodup := by
    refine List.nodup_append.mpr ⟨?_,ysNodup a aB,fun x hx y hy e => ?_⟩
    · have nd := pieceNd 0 a (by omega) aB
      rw [P0,linkLegs_eq_cons_tail] at nd
      exact (List.nodup_cons.mp nd).2
    · exact GO 0 a x (by omega) aB (tailA x hx).1 (by rw [e]; exact ysO a aB y hy)
  -- the legs of the hub
  have clsLeg : ∀ e ∈ (rotateAt (root b) (legs (M.vertex b))).tail ++ linkLegs (root b) (stem b) ++
      (linkLegs (root a) (stem a)).tail, ∃ j ∈ M.blackDarts, e ∈ P (0,j) := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · obtain ⟨j,jB',-,-,rfl⟩ := clsO b bB e he
        exact ⟨j,jB',rootMem j⟩
      · exact ⟨b,bB,he⟩
    · exact ⟨a,aB,(tailA e he).1⟩
  have hbMem : hostName (M.name b) ∈ P (1,b) := List.mem_cons_self
  -- the physical ribbons of the loop passage
  have sPhys : ((rotateAt (root b) (legs (M.vertex b))).tail ++ linkLegs (root b) (stem b) ++
      (linkLegs (root a) (stem a)).tail ++
      (hostIn a :: hostName (M.name a) :: (fringe a ++ fringe dv).flatMap leafRibbons ++
        [hostName (M.name b)])).Nodup := by
    have ndL : ((rotateAt (root b) (legs (M.vertex b))).tail ++ linkLegs (root b) (stem b) ++
        (linkLegs (root a) (stem a)).tail).Nodup := by
      refine List.nodup_append.mpr ⟨(sepStem b bB).sublist (List.Sublist.append_left
        (List.sublist_append_left _ _) _),(sX.sublist (List.sublist_append_left _ _)),?_⟩
      intro x hx y hy e
      subst e
      obtain ⟨ta,ra⟩ := tailA x hy
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨j,jB',-,-,rfl⟩ := clsO b bB _ hx
        by_cases ja : j = a
        · subst ja; exact ra rfl
        · exact apart 0 j 0 a _ (by omega) jB' (by omega) aB (by simp [ja]) (rootMem j) ta
      · exact apart 0 b 0 a x (by omega) bB (by omega) aB (by simp [Ne.symm ab']) hx ta
    have ndH : (hostIn a :: hostName (M.name a) :: (fringe a ++ fringe dv).flatMap leafRibbons ++
        [hostName (M.name b)]).Nodup := by
      refine List.nodup_append.mpr ⟨List.nodup_cons.mpr ⟨fun h => ?_,sPath⟩,List.nodup_singleton _,?_⟩
      · rcases clsPath _ h with ⟨k,j,k1,k3,jd,hk⟩ | hO'
        · refine apart 1 p k j _ (by omega) pB k3 (jB j jd) ?_ inA hk
          intro e; simp only [Prod.mk.injEq] at e
          rcases jd with rfl | rfl
          · exact pa e.2
          · exact pdv e.2
        · exact GO 1 p _ (by omega) pB inA hO'
      · intro x hx y hy e
        rw [List.mem_singleton] at hy
        subst hy; subst e
        rcases List.mem_cons.mp hx with h | h
        · exact apart 1 p 1 b _ (by omega) pB (by omega) bB (by simp [pb]) (h ▸ inA) hbMem
        · rcases clsPath _ h with ⟨k,j,_,k3,jd,hk⟩ | hO'
          · refine apart k j 1 b _ k3 (jB j jd) (by omega) bB ?_ hk hbMem
            intro e; simp only [Prod.mk.injEq] at e
            rcases jd with rfl | rfl
            · exact ab' e.2
            · exact Ne.symm bdv e.2
          · exact GO 1 b _ (by omega) bB hbMem hO'
    refine List.nodup_append.mpr ⟨ndL,ndH,fun x hx y hy e => ?_⟩
    subst e
    obtain ⟨j,jB',hj⟩ := clsLeg x hx
    rcases List.mem_append.mp hy with hy | hy
    · rcases List.mem_cons.mp hy with h | h
      · exact apart 0 j 1 p x (by omega) jB' (by omega) pB (by simp) hj (h ▸ inA)
      · rcases clsPath _ h with ⟨k,j',k1,k3,jd,hk⟩ | hO'
        · exact apart 0 j k j' x (by omega) jB' k3 (jB j' jd) (by simp; omega) hj hk
        · exact GO 0 j x (by omega) jB' hj hO'
    · rw [List.mem_singleton] at hy
      exact apart 0 j 1 b x (by omega) jB' (by omega) bB (by simp) hj (hy ▸ hbMem)
  -- the `Y` ribbons of the two hub stems
  have sYs : ∀ y ∈ chainYs (stem a) ++ chainYs (stem b),
      y ∉ (rotateAt (root b) (legs (M.vertex b))).tail ++ linkLegs (root b) (stem b) ++
        (linkLegs (root a) (stem a)).tail ++ hostName (M.name a) :: pathInternal (fringe a ++ fringe dv) := by
    intro y hy h
    have yO : y ∈ O := by
      rcases List.mem_append.mp hy with hy | hy
      · exact ysO a aB y hy
      · exact ysO b bB y hy
    rcases List.mem_append.mp h with h | h
    · obtain ⟨j,jB',hj⟩ := clsLeg y h
      exact GO 0 j y (by omega) jB' hj yO
    · rcases List.mem_cons.mp h with h | h
      · exact GO 1 a y (by omega) aB (h ▸ List.mem_cons_self) yO
      · rcases pathInternal_mem _ h with h | h
        · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
          rcases List.mem_append.mp hf with hf | hf
          · exact GO 1 a _ (by omega) aB (outMem a f hf) yO
          · exact GO 1 dv _ (by omega) dvB (outMem dv f hf) yO
        · obtain ⟨f,hf,he⟩ := List.mem_flatMap.mp h
          rcases List.mem_append.mp hf with hf | hf
          · exact GO 2 a y (by omega) aB (legMem a f hf y he) yO
          · exact GO 2 dv y (by omega) dvB (legMem dv f hf y he) yO
  -- the ribbons kept by the contraction of the stem of the leaf
  have pairsMem : ∀ e, e ∈ (stemPairs (hostIn dv) (hostName (M.name dv)) (stem dv)).map Prod.snd →
      e = hostName (M.name dv) ∨ e ∈ chainYs (stem dv) := by
    intro e he
    simp only [stemPairs,List.map_cons,List.map_map,List.mem_cons,List.mem_map,Function.comp_def] at he
    rcases he with h | ⟨l,hl,rfl⟩
    · exact Or.inl h
    · exact Or.inr (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)
  have vName : hostName (M.name dv) ∈ P (1,dv) := List.mem_cons_self
  have fixG : ∀ k j e, k < 3 → j ∈ M.blackDarts → (k,j) ≠ (0,dv) → (k,j) ≠ (1,dv) → e ∈ P (k,j) →
      e ∉ linkLegs (root dv) (stem dv) ∧ e ∉ (stemPairs (hostIn dv) (hostName (M.name dv)) (stem dv)).map Prod.snd := by
    intro k j e hk hj n0 n1 he
    refine ⟨fun h => apart k j 0 dv e hk hj (by omega) dvB n0 he h,fun h => ?_⟩
    rcases pairsMem e h with h | h
    · exact apart k j 1 dv e hk hj (by omega) dvB n1 he (h ▸ vName)
    · exact GO k j e hk hj he (ysO dv dvB e h)
  have fixO : ∀ e ∈ O, e ∉ chainYs (stem dv) →
      e ∉ linkLegs (root dv) (stem dv) ∧ e ∉ (stemPairs (hostIn dv) (hostName (M.name dv)) (stem dv)).map Prod.snd := by
    intro e eO nY
    refine ⟨fun h => GO 0 dv e (by omega) dvB h eO,fun h => ?_⟩
    rcases pairsMem e h with h | h
    · exact GO 1 dv e (by omega) dvB (h ▸ vName) eO
    · exact nY h
  have fixOut : ∀ f ∈ fringe dv,
      f.hostOut ∉ linkLegs (root dv) (stem dv) ∧
        f.hostOut ∉ (stemPairs (hostIn dv) (hostName (M.name dv)) (stem dv)).map Prod.snd := by
    intro f hf
    refine ⟨fun h => apart 1 dv 0 dv _ (by omega) dvB (by omega) dvB (by simp) (outMem dv f hf) h,fun h => ?_⟩
    rcases pairsMem _ h with h | h
    · have nd := pieceNd 1 dv (by omega) dvB
      rw [P1] at nd
      exact (List.nodup_cons.mp nd).1 (h ▸ List.mem_map_of_mem hf)
    · exact GO 1 dv _ (by omega) dvB (outMem dv f hf) (ysO dv dvB _ h)
  have fixHub : ∀ x ∈ M.blackDarts, M.vertex x ≠ M.vertex dv →
      ∀ e ∈ linkLegs (root x) (stem x) ++ chainYs (stem x),
        e ∉ linkLegs (root dv) (stem dv) ∧
          e ∉ (stemPairs (hostIn dv) (hostName (M.name dv)) (stem dv)).map Prod.snd := by
    intro x hx vx e he
    rcases List.mem_append.mp he with he | he
    · have xdv : x ≠ dv := fun h => vx (by rw [h])
      exact fixG 0 x e (by omega) hx (by simp [xdv]) (by simp) he
    · exact fixO e (ysO x hx e he) (ysApart x hx dv dvB vx e he)
  have sFixed : ∀ e ∈ hostIn a :: hostName (M.name a) :: (fringe a ++ fringe dv).flatMap leafRibbons ++
        ((rotateAt (root b) (legs (M.vertex b))).tail ++ (linkLegs (root b) (stem b) ++ chainYs (stem b))) ++
        ((linkLegs (root a) (stem a)).tail ++ chainYs (stem a)) ++ [hostName (M.name b)],
      e ∉ linkLegs (root dv) (stem dv) ∧
        e ∉ (stemPairs (hostIn dv) (hostName (M.name dv)) (stem dv)).map Prod.snd := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · rcases List.mem_append.mp he with he | he
        · rcases List.mem_cons.mp he with rfl | he
          · exact fixG 1 p _ (by omega) pB (by simp) (by simp [pdv]) inA
          rcases List.mem_cons.mp he with rfl | he
          · exact fixG 1 a _ (by omega) aB (by simp) (by simp [adv]) List.mem_cons_self
          obtain ⟨f,hf,he⟩ := List.mem_flatMap.mp he
          rcases mem_leafRibbons he with rfl | he | he
          · rcases List.mem_append.mp hf with hf | hf
            · exact fixG 1 a _ (by omega) aB (by simp) (by simp [adv]) (outMem a f hf)
            · exact fixOut f hf
          · rcases List.mem_append.mp hf with hf | hf
            · exact fixG 2 a e (by omega) aB (by simp) (by simp) (legMem a f hf e he)
            · exact fixG 2 dv e (by omega) dvB (by simp) (by simp) (legMem dv f hf e he)
          · have hj : ∃ j ∈ M.blackDarts, f ∈ fringe j := by
              rcases List.mem_append.mp hf with hf | hf
              · exact ⟨a,aB,hf⟩
              · exact ⟨dv,dvB,hf⟩
            obtain ⟨j,jB',fj⟩ := hj
            exact fixO e (leafO j jB' f fj e he) fun hY => stemY dv dvB j jB' f fj e hY he
        · rcases List.mem_append.mp he with he | he
          · obtain ⟨j,jB',-,vj,rfl⟩ := clsO b bB e he
            have jdv : j ≠ dv := fun h => vbdv (by rw [← vj,h])
            exact fixG 0 j _ (by omega) jB' (by simp [jdv]) (by simp) (rootMem j)
          · exact fixHub b bB vbdv e he
      · rcases List.mem_append.mp he with he | he
        · exact fixG 0 a e (by omega) aB (by simp [adv]) (by simp) (tailA e he).1
        · exact fixHub a aB vadv e (List.mem_append_right _ he)
    · rw [List.mem_singleton] at he
      subst he
      exact fixG 1 b _ (by omega) bB (by simp) (by simp [bdv]) hbMem
  -- the root of `P_i` among the other legs of the hub
  have rootA : root a ∈ (rotateAt (root b) (legs (M.vertex b))).tail := by
    refine (Ofor b bB).symm.subset (List.mem_map_of_mem ((memOfor b a).mpr ⟨ab',aB,?_⟩))
    rw [vb]
  exact ⟨sV,sPath,sepStem b bB,sX,sPhys,sYs,sFixed,rootA⟩

/-- **The node layout of the move of a white leaf petal** (Section 14): the nodes of a written state are the COPY
node, stem and corner of the leaf `dv`, the corner of `a` with the fringes of `a` and `dv`, the stem of `a`, the hub
COPY node with the stem of `b`, the corner of `b` and the fringe of `b`, followed by everything else. -/
theorem petal_nodes {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M : LiveMap) (nodes : List MacroVertex)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex)
    (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (hn : nodes.Perm (M.corners T.L hostIn ++ M.copies T.L legs ++ ([] : List (List ℕ)).map (copyNode T.L) ++ physical ++
      old))
    (hPhys : physical.Perm (M.blackDarts.flatMap fun i =>
      linkNodes (T.strip (M.shore i)) (root i) (stem i) ++ (fringe i).flatMap (FringeLeaf.nodes T)))
    (dv a b vv vh : ℕ) (darts : [dv,a,b].Nodup) (inB : ∀ i ∈ [dv,a,b], i ∈ M.blackDarts)
    (verts : [vv,vh].Nodup) (inV : ∀ v ∈ [vv,vh], v ∈ M.vertexReps) :
    let S := fun i => linkNodes (T.strip (M.shore i)) (root i) (stem i)
    let F := fun i => (fringe i).flatMap (FringeLeaf.nodes T)
    nodes.Perm ((copyNode T.L (legs vv) :: (S dv ++ [M.cornerOf T.L hostIn dv])) ++
      ((M.cornerOf T.L hostIn a :: (F a ++ F dv)) ++
        (S a ++ ((copyNode T.L (legs vh) :: S b) ++
          ([M.cornerOf T.L hostIn b] ++
            (F b ++ ((M.blackDarts.filter fun i => decide (i ∉ [dv,a,b])).map (M.cornerOf T.L hostIn) ++
              (M.vertexReps.filter fun v => decide (v ∉ [vv,vh])).map (fun v => copyNode T.L (legs v)) ++
              (M.blackDarts.filter fun i => decide (i ∉ [dv,a,b])).flatMap (fun i => S i ++ F i) ++ old))))))) := by
  intro S F
  have bSplit := perm_split M.blackDarts [dv,a,b] M.blackDarts_nodup darts inB
  have vSplit := perm_split M.vertexReps [vv,vh] M.vertexReps_nodup verts inV
  have corners : (M.corners T.L hostIn).Perm
      ([dv,a,b].map (M.cornerOf T.L hostIn) ++
        (M.blackDarts.filter fun i => decide (i ∉ [dv,a,b])).map (M.cornerOf T.L hostIn)) := by
    rw [← List.map_append]; exact bSplit.map _
  have copies : (M.copies T.L legs).Perm
      ([vv,vh].map (fun v => copyNode T.L (legs v)) ++
        (M.vertexReps.filter fun v => decide (v ∉ [vv,vh])).map (fun v => copyNode T.L (legs v))) := by
    rw [← List.map_append]; exact vSplit.map _
  have phys : physical.Perm ([dv,a,b].flatMap (fun i => S i ++ F i) ++
      (M.blackDarts.filter fun i => decide (i ∉ [dv,a,b])).flatMap (fun i => S i ++ F i)) := by
    rw [← List.flatMap_append]; exact hPhys.trans (bSplit.flatMap_right _)
  refine hn.trans ?_
  have big := ((corners.append copies).append (List.Perm.refl ([] : List MacroVertex))).append phys |>.append
    (List.Perm.refl old)
  simp only [List.map_nil,List.append_nil] at big ⊢
  refine big.trans ?_
  rw [List.perm_iff_count]; intro v
  simp only [List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.count_append,
    List.count_cons,List.count_nil]
  omega

end SymPlGH.Record.Direct
