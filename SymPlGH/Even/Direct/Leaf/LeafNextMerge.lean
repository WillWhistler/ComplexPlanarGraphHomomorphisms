module

public import SymPlGH.Even.Direct.Leaf.LeafNextLayout

/-!
# The merge of the identity COPY node of the bare corner after the black leaf petal

See Section 14. The sweep of the black leaf petal renames the host ribbon
read by the bare corner `ay` exactly when a leaf slides to it (`sweepTrackName2_bin`), and then the first slid leaf
reads the renamed ribbon (`sweepSlidU2_head`). The drawing before the merge is well formed, so that renamed ribbon has
two ends, one of them the identity COPY node of `ay` (`tag2PhysPre_count`): the other is the corner of `ay` when no leaf
slides, the first slid leaf otherwise. The merge renames it into the host ribbon before the COPY node, so it changes the
corner of `ay` and the slid leaves only (`tag2PhysPre_merge`): `ay` reads the fresh ribbon of step 0 when a leaf was
slid to it and its host ribbon otherwise.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- **No leaf is slid to the hub exactly when the renaming of the sweep of the black leaf petal fixes the host ribbon
read by the bare corner of the hub.** -/
theorem sweepTrackName2_bin (s : Bool) (base : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (U : SlideSide) (V : GraftSide),
    (∀ k', k ≤ k' → U.bin ≠ sweepName base k' 1) →
    (sweepTrackName2 s base n k fs U V U.bin = U.bin ↔ sweepSlidU2 s base n k fs U V = [])
  | 0, _, _, _, _, _ => by simp [sweepTrackName2,sweepSlidU2]
  | _ + 1, _, [], _, _, _ => by simp [sweepTrackName2,sweepSlidU2]
  | n + 1, k, f :: rest, U, V, hU => by
      by_cases hf : f.shore = s
      · simp only [sweepTrackName2,sweepSlidU2,hf,↓reduceIte,Equiv.swap_apply_right]
        rw [sweepTrackName2_fix s base n (k+1) rest { U with y₁ := sweepName base k 0 } V (sweepName base k 1)
          (fun k' h e => by have := (sweepName_injective base e).1; omega) (fun e => hU k le_rfl e.symm)]
        simp only [List.cons_ne_nil,iff_false]
        exact fun e => hU k le_rfl e.symm
      · simp only [sweepTrackName2,sweepSlidU2,hf,↓reduceIte]
        exact sweepTrackName2_bin s base n (k+2) _ U _ (fun k' h => hU k' (by omega))

/-- **The first leaf slid to the hub reads the renamed host ribbon of the bare corner of the hub.** -/
theorem sweepSlidU2_head (s : Bool) (base : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (U : SlideSide) (V : GraftSide),
    (∀ k', k ≤ k' → U.bin ≠ sweepName base k' 1) →
    ∀ g ∈ (sweepSlidU2 s base n k fs U V).head?, g.hostIn = sweepTrackName2 s base n k fs U V U.bin
  | 0, _, _, _, _, _, g, hg => by simp [sweepSlidU2] at hg
  | _ + 1, _, [], _, _, _, g, hg => by simp [sweepSlidU2] at hg
  | n + 1, k, f :: rest, U, V, hU, g, hg => by
      by_cases hf : f.shore = s
      · simp only [sweepSlidU2,hf,↓reduceIte,List.head?_cons,Option.mem_def,Option.some.injEq] at hg
        subst hg
        simp only [sweepTrackName2,hf,↓reduceIte,Equiv.swap_apply_right,FringeLeaf.renameAll,slideLeafBefore]
      · simp only [sweepSlidU2,hf,↓reduceIte] at hg
        simp only [sweepTrackName2,hf,↓reduceIte]
        exact sweepSlidU2_head s base n (k+2) _ U _ (fun k' h => hU k' (by omega)) g hg

/-- A list of nodes none of whose ports is `u` is not renamed by the merge of `u` into `a`. -/
theorem map_mergeRename_single_eq (L : List MacroVertex) (a u : ℕ) (h : (portList L).count u = 0) :
    L.map (renameNode (mergeRename [(a,u)])) = L :=
  map_renameNode_eq_self _ L fun x hx =>
    mergeRename_single_ne a u x fun e => by
      rw [e] at hx
      exact absurd (List.count_pos_iff.mpr hx) (by omega)

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The ports of the physical rest away from the move and of the strips moved by the two clearings of the preparation of
the hub are names below the base and names of the steps 5 and 6. -/
theorem tag2RestStrips_ports (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) :
    ∀ v ∈ blackLeafRest T M hostIn legs [] root stem fringe d ++ T.tag1StripsAY M legs root d b ++
      T.tag1StripsBY M legs root d b, ∀ p ∈ v.2,
      p.1 < b ∨ ∃ j, p.1 = sweepName b 5 j ∨ p.1 = sweepName b 6 j := by
  intro v hv p hp
  have hv' : v ∈ T.tag2PrepRest M hostIn legs root stem fringe d b := by
    simp only [tag2PrepRest,List.mem_append] at hv ⊢
    rcases hv with (h | h) | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  rcases T.tag2PrepRest_ports M m hostIn legs physical old root stem fringe W d bl hub b hb v hv' p hp with
    h | h | h
  · exact Or.inl h
  · -- the fresh host ribbon of `ay` is a port of its two-leg COPY node only
    exfalso
    simp only [List.mem_append] at hv
    rcases hv with (hv | hv) | hv
    · have restIn : v ∈ m.2.2 := by
        have L := (blackLeaf_layout T m hostIn legs physical old root stem fringe W d bl hub).2
        rw [T.blackLeafRest_old] at L
        refine L.symm.subset ?_
        simp only [List.mem_cons,List.mem_append,hv,true_or,or_true]
      have := hb _ (W.wf.ports v restIn p hp)
      rw [h] at this
      have := sweepName_ge b 0 4; omega
    · rcases stripChain_portCases _ _ _ v hv p hp with e | e | e | e
      · rw [h] at e; have := (sweepName_injective b e).1; omega
      · rw [clearChain_fst] at e
        have e' := List.mem_reverse.mp e
        have p' := (rotateAt_perm (root (M.face d)) (legs (M.vertex (M.face d)))).symm
        rw [W.tag2_hry bl hub] at p'
        obtain ⟨-,inB,-,-,-,-,-,-,vy,-⟩ := blackLeaf_darts T m hostIn legs physical old root stem fringe W d bl hub
        have := hb _ (W.copy_leg_names vy _ (p'.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e'))))
        rw [h] at this
        have := sweepName_ge b 0 4; omega
      · obtain ⟨j,-,e'⟩ := (clearChain_new_nodup b 5 _ 0).2 _ e
        rw [h] at e'; have := (sweepName_injective b e').1; omega
      · obtain ⟨j,-,e'⟩ := clearChain_out_mem b 5 _ 0 _ e
        rw [h] at e'; have := (sweepName_injective b e').1; omega
    · rcases stripChain_portCases _ _ _ v hv p hp with e | e | e | e
      · rw [h] at e; have := (sweepName_injective b e).1; omega
      · rw [clearChain_fst] at e
        have e' := List.mem_reverse.mp e
        simp only [tag1RestY,List.mem_reverse] at e'
        obtain ⟨j,e''⟩ := clearChain_new_mem b 5 _ 0 _ e'
        rw [h] at e''; have := (sweepName_injective b e'').1; omega
      · obtain ⟨j,-,e'⟩ := (clearChain_new_nodup b 6 _ 2).2 _ e
        rw [h] at e'; have := (sweepName_injective b e').1; omega
      · obtain ⟨j,-,e'⟩ := clearChain_out_mem b 6 _ 2 _ e
        rw [h] at e'; have := (sweepName_injective b e').1; omega
  · exact Or.inr h

/-- **The renamed fresh host ribbon of `ay` is a port of at most one physical node before the merge of the black
leaf petal** (Lemma 14.9): it is a port of the two-leg COPY node written by the closing, and every ribbon of the closed
drawing is a port of two nodes. -/
theorem tag2PhysPre_count (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (oldNP : ∀ v ∈ old, T.physNode v = false) :
    (portList (T.tag2PhysPre M hostIn legs root stem fringe d b)).count
      (tag2Track M hostIn legs root stem fringe d b (sweepName b 0 4)) ≤ 1 := by
  have Cl := T.tag2WriteHub_closed M m hostIn legs physical old root stem fringe W d bl hub b hb mates oldNP
  obtain ⟨mC,wfC,cC,neC,p₁,-⟩ := Cl
  set τ := tag2Track M hostIn legs root stem fringe d b with hτ
  set ay := M.rot (M.rot (M.face d)) with hay
  set hy₀ := τ (hostIn ay) with hhy₀
  set hy₁ := τ (sweepName b 0 4) with hhy₁
  have nameC : hy₁ ∈ mC.2.1.map Prod.fst := wfC.ports _ cC (hy₁,false) (by simp [copyNode])
  have tw := wfC.twice hy₁ nameC
  have split := ((T.physOf_nonPhys_perm mC.2.2).flatMap_right fun v => v.2.map Prod.fst).count_eq hy₁
  have pp := (p₁.flatMap_right fun v => v.2.map Prod.fst).count_eq hy₁
  unfold portList
  simp only [List.flatMap_append,List.count_append] at split pp
  rw [tw] at split
  simp only [copyNode,List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil,List.append_nil,
    List.count_cons,List.count_nil,beq_self_eq_true,↓reduceIte] at pp
  have : (hy₀ == hy₁) = false := by simp [neC]
  rw [this] at pp
  simp only [Bool.false_eq_true,↓reduceIte] at pp
  omega

/-- **The merge of the black leaf petal** (Lemma 14.9): the merge renames the corner of `ay`, which then reads the fresh
host ribbon of step 0 when a leaf was slid to it and its host ribbon otherwise, and the slid leaves; it keeps the
physical rest, the strips of the preparation of the hub, the grafted decoders, the chain of the closing clearing of
the hub and the two COPY nodes written by the closing. -/
theorem tag2PhysPre_merge (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (oldNP : ∀ v ∈ old, T.physNode v = false) :
    (T.tag2PhysPre M hostIn legs root stem fringe d b).map (renameNode (tag2Merge M hostIn legs root stem fringe d b)) =
      [cornerNode (T.L.corner (M.shore (M.rot (M.rot (M.face d))))) (legName (M.name (M.rot (M.rot (M.face d)))))
          (tag2HostIn M hostIn legs root stem fringe d b (M.rot (M.rot (M.face d))))
          (hostName (M.name (M.rot (M.rot (M.face d)))))] ++
      (blackLeafRest T M hostIn legs [] root stem fringe d ++ T.tag1StripsAY M legs root d b ++
        T.tag1StripsBY M legs root d b) ++
      ((tag2SlidU M hostIn legs root stem fringe d b).map
        (FringeLeaf.renameAll (tag2Merge M hostIn legs root stem fringe d b))).flatMap (FringeLeaf.nodes T) ++
      (graftsPetal M hostIn legs root stem fringe d b).flatMap (GraftedDecoder.nodes T) ++
      stripChain (T.strip (M.shore (M.face d))) (sweepName b (tag2StepY M hostIn fringe d b) 0)
        (tag2ChainCY M hostIn legs root stem fringe d b) ++
      [copyNode T.L ((clearChain b (tag2StepY M hostIn fringe d b)
        ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others) 0).map (·.2.1))] ++
      (detachedPetal M hostIn legs root stem fringe d b).map (copyNode T.L) := by
  obtain ⟨-,inB,vay,-,-,-,say,-,-,-⟩ := blackLeaf_darts T m hostIn legs physical old root stem fringe W d bl hub
  have ayB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  set τ := tag2Track M hostIn legs root stem fringe d b with hτ
  set ay := M.rot (M.rot (M.face d)) with hay
  set hy₀ := τ (hostIn ay) with hhy₀
  set hy₁ := τ (sweepName b 0 4) with hhy₁
  set μ := tag2Merge M hostIn legs root stem fringe d b with hμ
  have hμ' : μ = mergeRename [(hy₀,hy₁)] := rfl
  have below : ∀ x, x < b → ∀ k j, x ≠ sweepName b k j := fun x hx k j e => by
    have := sweepName_ge b k j; omega
  have hayb : hostIn ay < b := hb _ (W.wf.ports _ (W.nodes.symm.subset (by
    simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map_of_mem ayB))))))
    (hostIn ay,false) (by simp [LiveMap.cornerOf,cornerNode]))
  have τfix : ∀ x, x < b → τ x = x := fun x hx =>
    sweepTrackName2_fix _ b _ 8 _ _ _ x (fun k' _ => below x hx k' 1) (below x hx 0 4)
  have hy₀eq : hy₀ = hostIn ay := τfix _ hayb
  -- the renamed fresh host ribbon of `ay` is a port of at most one physical node before the merge
  have c₁ : (portList (T.tag2PhysPre M hostIn legs root stem fringe d b)).count hy₁ ≤ 1 :=
    T.tag2PhysPre_count M m hostIn legs physical old root stem fringe W d bl hub b hb mates oldNP
  -- the bin of the hub and the first slid leaf
  have hbin : ∀ k', 8 ≤ k' → (tag1SideY M legs root stem d b).bin ≠ sweepName b k' 1 := fun k' hk e => by
    have := (sweepName_injective b e).1; omega
  have binIff := sweepTrackName2_bin (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b)
    (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1) hbin
  have head := sweepSlidU2_head (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b)
    (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1) hbin
  have hτ1 : hy₁ = sweepTrackName2 (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
      (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b)
      (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
      (tag1SideY M legs root stem d b).bin := rfl
  -- the blocks of the physical nodes before the merge
  set Cr := cornerNode (T.L.corner (M.shore (M.face d))) (tag1SideY M legs root stem d b).r
    (tag1SideY M legs root stem d b).bin (tag1SideY M legs root stem d b).bout with hCr
  set Rs := (blackLeafRest T M hostIn legs [] root stem fringe d ++ T.tag1StripsAY M legs root d b ++
    T.tag1StripsBY M legs root d b).map (renameNode τ) with hRs
  set Sl := (tag2SlidU M hostIn legs root stem fringe d b).flatMap (FringeLeaf.nodes T) with hSl
  set Ot := (graftsPetal M hostIn legs root stem fringe d b).flatMap (GraftedDecoder.nodes T) ++
    stripChain (T.strip (M.shore (M.face d))) (sweepName b (tag2StepY M hostIn fringe d b) 0)
      (tag2ChainCY M hostIn legs root stem fringe d b) ++
    [copyNode T.L ((clearChain b (tag2StepY M hostIn fringe d b)
      ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others) 0).map (·.2.1))] ++
    (detachedPetal M hostIn legs root stem fringe d b).map (copyNode T.L) with hOt
  have pre : T.tag2PhysPre M hostIn legs root stem fringe d b = [Cr] ++ Rs ++ Sl ++ Ot := by
    simp only [tag2PhysPre,hCr,hRs,hSl,hOt,List.append_assoc,← hτ]
  rw [pre] at c₁ ⊢
  simp only [portList,List.flatMap_append,List.count_append] at c₁
  -- the renaming of the sweep keeps the rest and the strips of the preparation
  have RsEq : Rs = blackLeafRest T M hostIn legs [] root stem fringe d ++ T.tag1StripsAY M legs root d b ++
      T.tag1StripsBY M legs root d b := by
    rw [hRs]
    conv_rhs => rw [← List.map_id (blackLeafRest T M hostIn legs [] root stem fringe d ++
      T.tag1StripsAY M legs root d b ++ T.tag1StripsBY M legs root d b)]
    refine List.map_congr_left fun v hv => renameNode_eq_self _ v fun p hp => ?_
    have pp := T.tag2RestStrips_ports M m hostIn legs physical old root stem fringe W d bl hub b hb v hv p hp
    refine sweepTrackName2_fix _ b _ 8 _ _ _ _ (fun k' hk e => ?_) (fun e => ?_)
    · rcases pp with h | ⟨j,h | h⟩ <;> rw [e] at h
      · have := sweepName_ge b k' 1; omega
      · have := (sweepName_injective b h).1; omega
      · have := (sweepName_injective b h).1; omega
    · change p.1 = sweepName b 0 4 at e
      rcases pp with h | ⟨j,h | h⟩ <;> rw [e] at h
      · have := sweepName_ge b 0 4; omega
      · have := (sweepName_injective b h).1; omega
      · have := (sweepName_injective b h).1; omega
  have crR : (tag1SideY M legs root stem d b).r = legName (M.name ay) := W.ends _ ayB
  have crO : (tag1SideY M legs root stem d b).bout = hostName (M.name ay) := rfl
  have crB : (tag1SideY M legs root stem d b).bin = sweepName b 0 4 := rfl
  have lab : T.L.corner (M.shore (M.face d)) = T.L.corner (M.shore ay) := by rw [say]
  have slNodes : Sl.map (renameNode μ) =
      ((tag2SlidU M hostIn legs root stem fringe d b).map (FringeLeaf.renameAll μ)).flatMap (FringeLeaf.nodes T) := by
    rw [hSl,List.map_flatMap,List.flatMap_map]
    exact List.flatMap_congr fun g _ => fringeNodes_renameAll T μ g
  have hmap : ([Cr] ++ Rs ++ Sl ++ Ot).map (renameNode μ) =
      [renameNode μ Cr] ++ Rs.map (renameNode μ) ++ Sl.map (renameNode μ) ++ Ot.map (renameNode μ) := by
    simp only [List.map_append,List.map_cons,List.map_nil]
  rw [hmap,slNodes,RsEq]
  rw [RsEq] at c₁
  by_cases hs : tag2SlidU M hostIn legs root stem fringe d b = []
  · -- no leaf slid to the hub: the corner of `ay` reads the renamed fresh ribbon
    have b₁ : hy₁ = sweepName b 0 4 := binIff.mpr hs
    have inCr : 1 ≤ (portList [Cr]).count hy₁ := by
      rw [b₁]
      simp [portList,hCr,cornerNode,crB]
    simp only [portList] at inCr
    have zR := map_mergeRename_single_eq (blackLeafRest T M hostIn legs [] root stem fringe d ++
      T.tag1StripsAY M legs root d b ++ T.tag1StripsBY M legs root d b) hy₀ hy₁ (by unfold portList; omega)
    have zO := map_mergeRename_single_eq Ot hy₀ hy₁ (by unfold portList; omega)
    rw [hμ',zR,zO]
    have cnt : ([(tag1SideY M legs root stem d b).r,(tag1SideY M legs root stem d b).bin,
        (tag1SideY M legs root stem d b).bout].count hy₁) ≤ 1 := by
      have : (portList [Cr]).count hy₁ ≤ 1 := by unfold portList; omega
      simpa [portList,hCr,cornerNode] using this
    have binEq : (tag1SideY M legs root stem d b).bin = hy₁ := by rw [crB,b₁]
    have rne : legName (M.name ay) ≠ hy₁ := fun e => by
      rw [crR] at cnt
      simp only [List.count_cons,List.count_nil,e,binEq,beq_self_eq_true,↓reduceIte] at cnt
      omega
    have one : hostName (M.name ay) ≠ hy₁ := fun e => by
      rw [crO] at cnt
      simp only [List.count_cons,List.count_nil,e,binEq,beq_self_eq_true,↓reduceIte] at cnt
      omega
    have hI : tag2HostIn M hostIn legs root stem fringe d b ay = hostIn ay := by
      unfold tag2HostIn; exact ite_eq_right_iff.mpr fun h => absurd h.2 (by simpa using hs)
    simp only [hCr,hOt,renameNode_cornerNode,crR,crO,binEq,mergeRename_single_ne _ _ _ rne,
      mergeRename_single_ne _ _ _ one,mergeRename_head,hy₀eq,hI,hs,List.map_nil,List.flatMap_nil,List.append_nil,lab,
      List.append_assoc]
  · -- a leaf slid to the hub: the first slid leaf reads the renamed fresh ribbon
    obtain ⟨g,rest,hg⟩ := List.exists_cons_of_ne_nil hs
    have hg' : sweepSlidU2 (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
        (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b)
        (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1) =
        g :: rest := hg
    have hgIn : g.hostIn = hy₁ := head g (by rw [hg']; rfl)
    have inSl : 1 ≤ (Sl.flatMap fun v => v.2.map Prod.fst).count hy₁ := by
      refine List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨cornerNode (T.L.corner g.shore) (linkEnd g.leg g.links)
        g.hostIn g.hostOut,?_,?_⟩)
      · rw [hSl,hg]
        simp [FringeLeaf.nodes]
      · simp [cornerNode,hgIn]
    have zC := map_mergeRename_single_eq [Cr] hy₀ hy₁ (by unfold portList; omega)
    have zR := map_mergeRename_single_eq (blackLeafRest T M hostIn legs [] root stem fringe d ++
      T.tag1StripsAY M legs root d b ++ T.tag1StripsBY M legs root d b) hy₀ hy₁ (by unfold portList; omega)
    have zO := map_mergeRename_single_eq Ot hy₀ hy₁ (by unfold portList; omega)
    simp only [List.map_cons,List.map_nil] at zC
    have hI : tag2HostIn M hostIn legs root stem fringe d b ay = sweepName b 0 4 := by
      unfold tag2HostIn; exact ite_eq_left_iff.mpr fun h => absurd ⟨rfl,hs⟩ h
    rw [hμ',zR,zO,List.cons.inj zC |>.1]
    simp only [hCr,hOt,crB,crR,crO,lab,hI,List.append_assoc]

end ReplayTable

end SymPlGH.Record.Direct
