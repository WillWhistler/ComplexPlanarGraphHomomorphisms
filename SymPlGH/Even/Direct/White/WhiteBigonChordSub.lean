module

public import SymPlGH.Even.Direct.White.WhiteBigonChordRest
public import SymPlGH.Even.Direct.Degree.DegreeTwoNextCNodes

/-!
# The old region of a white bigon read as one chord is a part of the prepared drawing

Theorem 14.10 and Lemma 14.23: the move replaces the two COPY nodes of the
bigon, the strips on the stems of the two deleted corners, the interior, the four corners of the bigon and the corners
of the rest of the segment. In the prepared drawing these nodes are the renamed nodes of the written state: the corners
of the darts of the segment read the new names of their legs, every other node of the region keeps its ports
(`chordOld_subperm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

/-- Renaming a strip node renames its names. -/
theorem renameNode_stripNode (σ : ℕ → ℕ) (l a b c e : ℕ) :
    renameNode σ (stripNode l a b c e) = stripNode l (σ a) (σ b) (σ c) (σ e) := by
  simp [renameNode,stripNode]

/-- A node whose ports are fixed by a renaming is fixed by it. -/
theorem renameNode_of_ports (σ : ℕ → ℕ) (v : MacroVertex) (h : ∀ p ∈ v.2, σ p.1 = p.1) : renameNode σ v = v := by
  obtain ⟨k,ports⟩ := v
  show (k,ports.map fun p => (σ p.1,p.2)) = (k,ports)
  congr 1
  conv_rhs => rw [← List.map_id ports]
  exact List.map_congr_left fun p hp => Prod.ext (h p hp) rfl

/-- A flat map of concatenations is the concatenation of the flat maps, up to order. -/
theorem perm_flatMap_append {α β : Type} (A B : α → List β) : ∀ l : List α,
    (l.flatMap fun o => A o ++ B o).Perm (l.flatMap A ++ l.flatMap B)
  | [] => List.Perm.refl _
  | o :: l => by
      simp only [List.flatMap_cons,List.append_assoc]
      refine List.Perm.append_left (A o) ?_
      refine ((perm_flatMap_append A B l).append_left (B o)).trans ?_
      exact List.perm_append_comm_assoc _ _ _

/-- A flat map of pairs is the two maps, up to order. -/
theorem perm_flatMap_pair {α β : Type} (f g : α → β) : ∀ l : List α,
    (l.flatMap fun a => [f a,g a]).Perm (l.map f ++ l.map g)
  | [] => List.Perm.refl _
  | a :: l => by
      simp only [List.flatMap_cons,List.map_cons,List.cons_append,List.singleton_append]
      refine List.Perm.cons _ ?_
      exact ((perm_flatMap_pair f g l).cons (g a)).trans List.perm_middle.symm

/-- **Blocks of a flat map, regrouped**: the heads, the singletons after them, and the three parts of the inner flat
maps. -/
theorem perm_flatMap_blocks {α γ V : Type} (D : List α) (A : α → List V) (s : α → V) (Z : α → List γ)
    (X : γ → List V) (Y C : α → γ → V) :
    (D.flatMap fun o => A o ++ [s o] ++ (Z o).flatMap fun p => X p ++ [Y o p,C o p]).Perm
      (D.flatMap A ++ D.map s ++ D.flatMap (fun o => (Z o).flatMap X) ++ D.flatMap (fun o => (Z o).map (Y o)) ++
        D.flatMap (fun o => (Z o).map (C o))) := by
  have inner : ∀ o, ((Z o).flatMap fun p => X p ++ [Y o p,C o p]).Perm
      ((Z o).flatMap X ++ ((Z o).map (Y o) ++ (Z o).map (C o))) := fun o =>
    (perm_flatMap_append X (fun p => [Y o p,C o p]) (Z o)).trans
      (List.Perm.append_left _ (perm_flatMap_pair (Y o) (C o) (Z o)))
  refine (List.Perm.flatMap_left D fun o _ => List.Perm.append_left (A o ++ [s o]) (inner o)).trans ?_
  refine (perm_flatMap_append (fun o => A o ++ [s o])
    (fun o => (Z o).flatMap X ++ ((Z o).map (Y o) ++ (Z o).map (C o))) D).trans ?_
  refine ((perm_flatMap_append A (fun o => [s o]) D).append
    ((perm_flatMap_append (fun o => (Z o).flatMap X) (fun o => (Z o).map (Y o) ++ (Z o).map (C o)) D).trans
      (List.Perm.append_left _ (perm_flatMap_append (fun o => (Z o).map (Y o)) (fun o => (Z o).map (C o)) D)))).trans ?_
  exact List.Perm.of_eq (by rw [← List.map_eq_flatMap]; simp only [List.append_assoc])

/-- A part of a list, mapped, is a part of the mapped list. -/
theorem subperm_map {α β : Type} (f : α → β) {l₁ l₂ : List α} (h : l₁.Subperm l₂) : (l₁.map f).Subperm (l₂.map f) := by
  obtain ⟨l,p,s⟩ := h
  exact ⟨l.map f,p.map f,s.map f⟩

/-- A flat map of conses is a permutation of the heads followed by the flat map. -/
theorem perm_flatMap_cons {α β : Type} (a : α → β) (f : α → List β) : ∀ l : List α,
    (l.flatMap fun o => a o :: f o).Perm (l.map a ++ l.flatMap f)
  | [] => List.Perm.refl _
  | o :: l => by
      simp only [List.flatMap_cons,List.map_cons,List.cons_append]
      refine List.Perm.cons _ ?_
      refine ((perm_flatMap_cons a f l).append_left (f o)).trans ?_
      exact List.perm_append_comm_assoc _ _ _


variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The nodes of the old region of the chord in the written state, before the renaming: the corners of the deleted
corners, the surviving `Q` and the darts of the segment, the strips of the two deleted stems, the corners of the fringe
leaves of the segment, the two COPY nodes of the bigon and the interior. -/
def chordOldBase (M : LiveMap) (hostIn root : ℕ → ℕ) (legs : ℕ → List ℕ) (fringe : ℕ → List FringeLeaf)
    (d e₁ u w e₃ : ℕ) (Oold : List MacroVertex) : List MacroVertex :=
  ([M.cornerOf T.L hostIn (M.bigonP d),M.cornerOf T.L hostIn (M.bigonQ d),M.cornerOf T.L hostIn (M.face (M.bigonP d))] ++
      (M.chordDarts d).map (M.cornerOf T.L hostIn)) ++
    ([stripNode (T.strip false) (root (M.bigonP d)) e₁ u (legName (M.name (M.bigonP d)))] ++
      ([stripNode (T.strip true) (legName (M.name (M.bigonQ d))) w e₃ (root (M.bigonQ d))] ++
        ([] ++ (M.chordDarts d).flatMap fun o => (fringe o).map (fringeCorner T.L)))) ++
    ([] ++ [copyNode T.L (legs (M.vertex (M.bigonP d))),copyNode T.L (legs (M.vertex (M.bigonQ d)))] ++ [] ++ Oold)

section Chord

variable {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ} {physical old : List MacroVertex}
  {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
  (W : WrittenData T M m hostIn legs physical old root stem fringe) {d : ℕ} (b : M.WhiteBigonAt d)

include W b in
/-- **The old region of the chord in the written state** (Section 14): the renamed nodes of `chordOldBase`, a
part of the nodes of the state. -/
theorem chordOld_layout (base : ℕ) (below : ∀ x ∈ m.2.1.map Prod.fst, x < base) (mod : base % 3 = 2)
    {e₁ u w e₃ : ℕ} {IO : List ℕ} {Oold : List MacroVertex} (C : ChordAt M old stem fringe d e₁ u w e₃ IO Oold) :
    (segCorners T.L (hostName (M.name (M.face (M.bigonQ d)))) (chordRest M fringe base d) ++
      T.chordOld ((legs (M.vertex (M.bigonP d))).map (chordRename M fringe base d))
        ((legs (M.vertex (M.bigonQ d))).map (chordRename M fringe base d)) Oold
        (chordNamesOf M hostIn root d e₁ u w e₃ base)).Perm
      ((chordOldBase T M hostIn root legs fringe d e₁ u w e₃ Oold).map (renameNode (chordRename M fringe base d))) ∧
    (chordOldBase T M hostIn root legs fringe d e₁ u w e₃ Oold).Subperm m.2.2 := by
  unfold chordOldBase
  have col := W.coloured
  obtain ⟨⟨pB,qB,qSB,pSB⟩,⟨spD,sqD,sqS,spS⟩,nd4,⟨vPS,vQS,vxy⟩⟩ := b.byShore col W.shored
  obtain ⟨q,qpos,Deq,lastF,Dnd,DB,pD,qD,qS⟩ := chordDarts_facts col W.shored b
  obtain ⟨inj,invol,pairs,-,headσ⟩ := chordRename_written T W b base mod
  obtain ⟨fixOld,fixSlot⟩ := chordRename_fixes T W b base below mod
  obtain ⟨-,sep⟩ := W.slots_nodup T
  set σ := chordRename M fringe base d with hσ
  set D := M.chordDarts d with hD
  -- the darts of the bigon
  set pDd := M.bigonP d with hpDd
  set qDd := M.bigonQ d with hqDd
  set qSd := M.face pDd with hqSd
  set pSd := M.face qDd with hpSd
  have hostSelf : ∀ i ∈ M.blackDarts, σ (hostIn i) = hostIn i := fun i hi => by
    obtain ⟨o',o'B,-,ha⟩ := W.hostIn_slot T hi
    exact fixSlot _ o'B 1 (by omega) _ ha (by omega)
  have hostNameSelf : ∀ i ∈ M.blackDarts, σ (hostName (M.name i)) = hostName (M.name i) := fun i hi =>
    fixSlot _ hi 1 (by omega) _ (hostName_slot M fringe i) (by omega)
  -- the renamed corners
  have cornerD : ∀ o ∈ D, renameNode σ (M.cornerOf T.L hostIn o) = chordCorner T.L M hostIn σ o := by
    intro o ho
    simp only [LiveMap.cornerOf,renameNode_cornerNode,chordCorner,LiveMap.cornerLabel_eq]
    rw [hostSelf o (DB o ho),hostNameSelf o (DB o ho)]
  have cornerFix : ∀ i ∈ M.blackDarts, i ∉ D → renameNode σ (M.cornerOf T.L hostIn i) = M.cornerOf T.L hostIn i := by
    intro i hi iD
    simp only [LiveMap.cornerOf,renameNode_cornerNode]
    rw [hostSelf i hi,hostNameSelf i hi,fixSlot _ hi 0 (by omega) _ (legName_slot M fringe W.ends hi) (fun _ => iD)]
  -- the fringe corners keep their ports
  have fringeFix : ∀ o ∈ M.blackDarts, ∀ f ∈ fringe o, renameNode σ (fringeCorner T.L f) = fringeCorner T.L f := by
    intro o oB f hf
    have path := W.paths o oB
    have hin : f.hostIn ∈ shapePiece M root stem fringe (1,o) := by
      -- the host ribbon read by a fringe leaf is written by the corner or by the fringe leaf before it
      have : ∀ (a : ℕ) (fs : List FringeLeaf) (z : ℕ), HostPath a fs z → (a = hostName (M.name o) ∨
          a ∈ (fringe o).map FringeLeaf.hostOut) → fs.Sublist (fringe o) → ∀ g ∈ fs,
          g.hostIn = hostName (M.name o) ∨ g.hostIn ∈ (fringe o).map FringeLeaf.hostOut := by
        intro a fs
        induction fs generalizing a with
        | nil => intro _ _ _ _ g hg; exact absurd hg List.not_mem_nil
        | cons g' fs ih =>
            intro z hp ha sub g hg
            obtain ⟨hin',hp'⟩ := hp
            rcases List.mem_cons.mp hg with rfl | hg
            · rw [hin']; exact ha
            · exact ih g'.hostOut z hp' (Or.inr (List.mem_map_of_mem (sub.subset List.mem_cons_self)))
                ((List.sublist_cons_self _ _).trans sub) g hg
      rcases this _ _ _ path (Or.inl rfl) (List.Sublist.refl _) f hf with h | h
      · rw [h]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ h
    simp only [fringeCorner,renameNode_cornerNode]
    rw [fixSlot _ oB 2 (by omega) _ (chainEnd_slot M fringe hf) (by omega),
      fixSlot _ oB 1 (by omega) _ hin (by omega),fixSlot _ oB 1 (by omega) _ (hostOut_slot M fringe hf) (by omega)]
  -- the strips on the deleted stems and the other names of the region keep their ports
  have yFix : ∀ i ∈ M.blackDarts, ∀ e ∈ chainYs (stem i), σ e = e := fun i hi e he =>
    fixOld e (W.stemNames hi e (List.mem_append_right _ he))
      (fun hs => sep e hs (List.mem_flatMap.mpr ⟨i,hi,List.mem_append_left _ he⟩))
  have rootFix : ∀ i ∈ M.blackDarts, i ∉ D → σ (root i) = root i := fun i hi iD =>
    fixSlot _ hi 0 (by omega) _ (root_slot M fringe i) (fun _ => iD)
  have legFix : ∀ i ∈ M.blackDarts, i ∉ D → σ (legName (M.name i)) = legName (M.name i) := fun i hi iD =>
    fixSlot _ hi 0 (by omega) _ (legName_slot M fringe W.ends hi) (fun _ => iD)
  have e₁F : σ e₁ = e₁ := yFix _ pB e₁ (by rw [C.stemP]; simp [chainYs])
  have uF : σ u = u := yFix _ pB u (by rw [C.stemP]; simp [chainYs])
  have wF : σ w = w := yFix _ qB w (by rw [C.stemQ]; simp [chainYs])
  have e₃F : σ e₃ = e₃ := yFix _ qB e₃ (by rw [C.stemQ]; simp [chainYs])
  have hn := W.nodes
  have inNodes : ∀ v ∈ Oold, v ∈ m.2.2 := fun v hv =>
    hn.symm.subset (List.mem_append_right _ (C.interior.subset hv))
  have ooldFix : Oold.map (renameNode σ) = Oold := by
    conv_rhs => rw [← List.map_id Oold]
    refine List.map_congr_left fun v hv => renameNode_of_ports σ v fun p hp =>
      fixOld p.1 (W.wf.ports v (inNodes v hv) p hp) (W.old_ports_apart T v (C.interior.subset hv) p hp)
  -- the host ribbons around the bigon
  have hPD := W.paths _ pB
  rw [C.fringeP] at hPD
  simp only [HostPath] at hPD
  change hostIn qSd = hostName (M.name pDd) at hPD
  have hQD := W.paths _ qB
  rw [C.fringeQ] at hQD
  simp only [HostPath] at hQD
  change hostIn pSd = hostName (M.name qDd) at hQD
  -- the nodes of the state split at the darts of the bigon and of the segment
  have Bnd : (pDd :: qDd :: qSd :: D).Nodup := by
    simp only [List.nodup_cons,List.mem_cons,not_or] at nd4 ⊢
    exact ⟨⟨nd4.1.1,nd4.1.2.1,pD⟩,⟨nd4.2.1.1,qD⟩,qS,Dnd⟩
  have BB : ∀ i ∈ pDd :: qDd :: qSd :: D, i ∈ M.blackDarts := by
    intro i hi
    simp only [List.mem_cons] at hi
    rcases hi with rfl | rfl | rfl | hi
    · exact pB
    · exact qB
    · exact qSB
    · exact DB i hi
  have split := written_nodes_split T M m.2.2 hostIn legs physical old root stem fringe hn W.phys
    (pDd :: qDd :: qSd :: D) Bnd BB
  have physP : linkNodes (T.strip (M.shore pDd)) (root pDd) (stem pDd) ++ (fringe pDd).flatMap (FringeLeaf.nodes T) =
      [stripNode (T.strip false) (root pDd) e₁ u (legName (M.name pDd))] := by
    rw [C.stemP,C.fringeP,spD,← hpDd]; simp [linkNodes]
  have physQ : linkNodes (T.strip (M.shore qDd)) (root qDd) (stem qDd) ++ (fringe qDd).flatMap (FringeLeaf.nodes T) =
      [stripNode (T.strip true) (legName (M.name qDd)) w e₃ (root qDd)] := by
    rw [C.stemQ,C.fringeQ,sqD,← hqDd]; simp [linkNodes]
  -- the fringe corners of the segment lie in its physical material
  have fcSub : (D.flatMap fun o => (fringe o).map (fringeCorner T.L)).Subperm (D.flatMap fun i =>
      linkNodes (T.strip (M.shore i)) (root i) (stem i) ++ (fringe i).flatMap (FringeLeaf.nodes T)) := by
    refine subperm_flatMap _ _ D fun o _ => ?_
    refine List.Subperm.trans ?_ (List.sublist_append_right _ _).subperm
    rw [List.map_eq_flatMap]
    exact subperm_flatMap (fun f => [fringeCorner T.L f]) (FringeLeaf.nodes T) (fringe o) fun f _ =>
      List.singleton_subperm_iff.mpr (by simp [FringeLeaf.nodes,fringeCorner])
  have copySub : [copyNode T.L (legs (M.vertex pDd)),copyNode T.L (legs (M.vertex qDd))].Subperm (M.copies T.L legs) := by
    have vx := col.vertex_mem_reps _ ((M.mem_blackDarts _).mp pB).1
    have vy := col.vertex_mem_reps _ ((M.mem_blackDarts _).mp qB).1
    have sub : [M.vertex pDd,M.vertex qDd].Subperm M.vertexReps :=
      List.Nodup.subperm (by simp [vxy]) (by simp [vx,vy])
    exact subperm_map (fun v => copyNode T.L (legs v)) sub
  set FC := D.flatMap fun o => (fringe o).map (fringeCorner T.L) with hFC
  have R₀sub : (([M.cornerOf T.L hostIn pDd,M.cornerOf T.L hostIn qDd,M.cornerOf T.L hostIn qSd] ++
      D.map (M.cornerOf T.L hostIn)) ++
      ([stripNode (T.strip false) (root pDd) e₁ u (legName (M.name pDd))] ++
        ([stripNode (T.strip true) (legName (M.name qDd)) w e₃ (root qDd)] ++ ([] ++ FC))) ++
      ([] ++ [copyNode T.L (legs (M.vertex pDd)),copyNode T.L (legs (M.vertex qDd))] ++ [] ++ Oold)).Subperm m.2.2 := by
    refine List.Subperm.trans ?_ split.symm.subperm
    refine List.Subperm.append (List.Subperm.append (List.Subperm.refl _) ?_) ?_
    · simp only [List.flatMap_cons]
      rw [physP,physQ]
      exact (List.Subperm.refl _).append ((List.Subperm.refl _).append ((List.nil_subperm).append fcSub))
    · exact ((List.nil_subperm.append copySub).append List.nil_subperm).append C.interior
  refine ⟨?_,R₀sub⟩
  -- the region is the renamed list, in another order
  have paths : ∀ i < q, HostPath (hostName (M.name (M.face^[i] pSd))) (fringe (M.face^[i] pSd))
      (hostIn (M.face (M.face^[i] pSd))) := fun i hi => by
    have mem : M.face^[i] pSd ∈ D := by rw [Deq]; exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
    exact W.paths _ (DB _ mem)
  have corners := (chordTerms_corners T.L M hostIn fringe base σ q 0 pSd paths (by rw [← Deq]; exact pairs)).2
  rw [← Deq] at corners
  have dsplit : D = pSd :: M.chordRun d := rfl
  have segEq : segCorners T.L (hostIn pSd) (chordTerms M fringe base 0 D) =
      cornerNode (T.L.corner (M.shore pSd)) (chordFresh base 0 4) (hostIn pSd) (hostName (M.name pSd)) ::
        segCorners T.L (hostName (M.name pSd)) (chordRest M fringe base d) := by
    have := chordSeg_eq M fringe base d
    unfold chordSeg at this
    rw [this]; rfl
  rw [segEq,dsplit,List.flatMap_cons] at corners
  simp only [List.cons_append,List.cons.injEq] at corners
  obtain ⟨-,restEq⟩ := corners
  have rmap : ∀ o ∈ D, renameNode σ (M.cornerOf T.L hostIn o) = chordCorner T.L M hostIn σ o := cornerD
  rw [restEq]
  have pqs : renameNode σ (M.cornerOf T.L hostIn pDd) = M.cornerOf T.L hostIn pDd := cornerFix _ pB pD
  have qqs : renameNode σ (M.cornerOf T.L hostIn qDd) = M.cornerOf T.L hostIn qDd := cornerFix _ qB qD
  have sqs : renameNode σ (M.cornerOf T.L hostIn qSd) = M.cornerOf T.L hostIn qSd := cornerFix _ qSB qS
  have stripPF : renameNode σ (stripNode (T.strip false) (root pDd) e₁ u (legName (M.name pDd))) =
      stripNode (T.strip false) (root pDd) e₁ u (legName (M.name pDd)) := by
    rw [renameNode_stripNode,rootFix _ pB pD,e₁F,uF,legFix _ pB pD]
  have stripQF : renameNode σ (stripNode (T.strip true) (legName (M.name qDd)) w e₃ (root qDd)) =
      stripNode (T.strip true) (legName (M.name qDd)) w e₃ (root qDd) := by
    rw [renameNode_stripNode,rootFix _ qB qD,wF,e₃F,legFix _ qB qD]
  have fcF : FC.map (renameNode σ) = FC := by
    rw [hFC,List.map_flatMap]
    refine (List.flatMap_congr fun o ho => ?_)
    rw [List.map_map]
    exact List.map_congr_left fun f hf => fringeFix o (DB o ho) f hf
  have dmap : D.map (fun o => renameNode σ (M.cornerOf T.L hostIn o)) = D.map (chordCorner T.L M hostIn σ) :=
    List.map_congr_left fun o ho => rmap o ho
  simp only [List.map_append,List.map_cons,List.map_nil,List.nil_append,List.append_nil,renameNode_copyNode,pqs,qqs,
    sqs,stripPF,stripQF,fcF,ooldFix,List.map_map,Function.comp_def]
  rw [dmap,dsplit,List.map_cons]
  -- the corners of the bigon
  have cPD : M.cornerOf T.L hostIn pDd = cornerNode (T.L.corner false) (legName (M.name pDd)) (hostIn pDd)
      (hostName (M.name pDd)) := by simp [LiveMap.cornerOf,LiveMap.cornerLabel_eq,spD]
  have cQS : M.cornerOf T.L hostIn qSd = cornerNode (T.L.corner true) (legName (M.name qSd)) (hostName (M.name pDd))
      (hostName (M.name qSd)) := by simp [LiveMap.cornerOf,LiveMap.cornerLabel_eq,sqS,hPD]
  have cQD : M.cornerOf T.L hostIn qDd = cornerNode (T.L.corner true) (legName (M.name qDd)) (hostIn qDd)
      (hostName (M.name qDd)) := by simp [LiveMap.cornerOf,LiveMap.cornerLabel_eq,sqD]
  have cPS : chordCorner T.L M hostIn σ pSd = cornerNode (T.L.corner false) (chordFresh base 0 4)
      (hostName (M.name qDd)) (hostName (M.name pSd)) := by simp [chordCorner,spS,headσ,hQD]
  rw [cPD,cQS,cQD,cPS]
  -- the interleaved corners and fringe corners of the rest of the run
  have il := perm_flatMap_cons (chordCorner T.L M hostIn σ) (fun o => (fringe o).map (fringeCorner T.L))
    (M.chordRun d)
  have fcSplit : FC = (fringe pSd).map (fringeCorner T.L) ++
      (M.chordRun d).flatMap fun o => (fringe o).map (fringeCorner T.L) := by
    rw [hFC,dsplit,List.flatMap_cons]
  rw [fcSplit]
  refine List.perm_iff_count.mpr fun v => ?_
  have c1 := il.count_eq v
  simp only [ReplayTable.chordOld,ReplayTable.chordFrame,ReplayTable.chordCorners,chordNamesOf,List.count_append,List.count_cons,List.count_nil] at c1 ⊢
  simp only [← hpDd,← hqDd,← hqSd,← hpSd]
  omega


include W b in
/-- **The old region of the chord is a part of the prepared drawing** (Section 14). -/
theorem chordOld_subperm (base : ℕ) (below : ∀ x ∈ m.2.1.map Prod.fst, x < base) (mod : base % 3 = 2)
    {e₁ u w e₃ : ℕ} {IO : List ℕ} {Oold : List MacroVertex} (C : ChordAt M old stem fringe d e₁ u w e₃ IO Oold) :
    (segCorners T.L (hostName (M.name (M.face (M.bigonQ d)))) (chordRest M fringe base d) ++
      T.chordOld ((legs (M.vertex (M.bigonP d))).map (chordRename M fringe base d))
        ((legs (M.vertex (M.bigonQ d))).map (chordRename M fringe base d)) Oold
        (chordNamesOf M hostIn root d e₁ u w e₃ base)).Subperm (chordPrepared M fringe base d m).2.2 := by
  obtain ⟨p,sub⟩ := chordOld_layout T W b base below mod C
  exact p.subperm.trans (subperm_map (renameNode (chordRename M fringe base d)) sub)

include W b in
/-- **The move on a white bigon read as one chord takes the value to `q⁻¹` times the new value**
(Section 14), in a written state: the interior natural for the passage of `A_L`, the base above every name of the
drawing in the residue class `2 (mod 3)`. -/
theorem tag3WriteChord_value_written (base : ℕ) (below : ∀ x ∈ m.2.1.map Prod.fst, x < base) (mod : base % 3 = 2)
    {e₁ u w e₃ : ℕ} {IO : List ℕ} {Oold : List MacroVertex} (C : ChordAt M old stem fringe d e₁ u w e₃ IO Oold)
    (natural : ∀ c : ℕ → List ℕ, IsNaturalMap T.old.dim T.q (T.pass false) (macroWord m w) (macroWord m u)
      (fun n' w' => regionValue T.alphabet m.1 (macroWord m) IO Oold
        (Function.update (Function.update c u n') w w'))) :
    macroDenote T.alphabet m = (T.q : K)⁻¹ *
      macroDenote T.alphabet (T.tag3WriteChord M hostIn root legs fringe d e₁ u w e₃ IO Oold base m) := by
  obtain ⟨inj,-,-,-,-⟩ := chordRename_written T W b base mod
  obtain ⟨⟨-,qB,-,-⟩,-,-,-⟩ := b.byShore W.coloured W.shored
  have he₃ : e₃ ∈ m.2.1.map Prod.fst :=
    W.stemNames qB e₃ (List.mem_append_right _ (by rw [C.stemQ]; simp [chainYs]))
  have we₃ : macroWord m e₃ = macroWord m w :=
    ((W.chains _ qB).2 (w,e₃,legName (M.name (M.bigonQ d)),false) (by rw [C.stemQ]; exact List.mem_singleton_self _)).1
  refine T.tag3WriteChord_value M hostIn root legs fringe d e₁ u w e₃ IO Oold base m (macroWord m u) (macroWord m w)
    W.wf inj he₃ we₃ fun _ => ?_
  have last := chordSeg_finish T W b base base
  rw [chordSeg_eq] at last
  obtain ⟨freshSeg,freshA',freshC'⟩ := chordSeg_fresh T W b base below mod
  rw [chordSeg_eq] at freshSeg
  obtain ⟨ndX,rxX,lxX,ndY,ryY,lyY⟩ := chordLegs_written T W b base below mod C
  have segNd := chordSeg_segNd T W b base below C
  rw [chordSeg_eq] at segNd
  obtain ⟨wrx,wlx₁,wry,wly₂,wu,we₁,ww,we₃,wh₁,wh₂,wa,wb,wly₁,wts,oldU,oldW,based⟩ :=
    chordPrepared_words T W b base below mod C
  rw [chordSeg_eq] at wts
  exact ⟨chordSeg_head_shore T W b base,last,chordOld_subperm T W b base below mod C,C.ports,freshSeg,freshA',freshC',
    ndX,rxX,lxX,ndY,ryY,lyY,segNd,wrx,wlx₁,wry,wly₂,wu,we₁,ww,we₃,wh₁,wh₂,wa,wb,wly₁,wts,oldU,oldW,based,
    chordPrepared_natural T W b base below mod C natural⟩

end Chord

end SymPlGH.Record.Direct
