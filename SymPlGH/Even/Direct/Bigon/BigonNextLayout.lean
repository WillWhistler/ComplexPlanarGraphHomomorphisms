module

public import SymPlGH.Even.Direct.Bigon.BigonNextData

/-!
# The physical nodes after the black bigon move

See Lemma 14.9. Through the preparation, the sweep, the closing and the two merges,
the physical nodes of a written state at a black bigon become (`tag1Write_physOf`) the two bare corners, the physical
rest away from the four darts of the move with the strips moved there by the four clearings of the preparation, renamed
by the sweep, the slid leaves, the two chains moved by the closing and the two COPY nodes on their new legs, all renamed
by the two merges (`tag1PhysPre`).

* `tag1Write_eq`: the writer with the names of its merges written through `tag1Track`.
* `tag1Prepare_restPhys`: the physical other nodes of the state of the sweep after the preparation.
* `tag1PhysPre`, `tag1Write_physOf`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The black bigon writer, its two merges named through the renaming of the sweep. -/
theorem tag1Write_eq (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) :
    T.tag1Write M hostIn legs root stem fringe d b m =
      ((T.closeFace (T.sweep (M.shore (M.face d)) b m.1.length (tag1Interval M hostIn fringe d b).length 8
          (tag1Interval M hostIn fringe d b) (T.tag1Prepare M hostIn legs root stem fringe d b m)
          (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b) (hostIn (M.face d))
          (passIn (fringe d) (hostIn d) (hostName (M.name d))))
        (M.shore (M.face d))
        (sweepEnd (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8 (tag1Interval M hostIn fringe d b)
          (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b) (hostName (M.name (M.face d)))
          (passIn (fringe d) (hostIn d) (hostName (M.name d)))).1
        (sweepEnd (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8 (tag1Interval M hostIn fringe d b)
          (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b) (hostName (M.name (M.face d)))
          (passIn (fringe d) (hostIn d) (hostName (M.name d)))).2.1
        (hostIn (M.face d))
        (sweepEnd (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8 (tag1Interval M hostIn fringe d b)
          (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b) (hostName (M.name (M.face d)))
          (passIn (fringe d) (hostIn d) (hostName (M.name d)))).2.2
        b (8 + 2 * (tag1Interval M hostIn fringe d b).length) m.1.length).mergeRegion
        [copyNode T.L [tag1Track M hostIn legs root stem fringe d b (hostIn (M.rotBefore (M.pair (M.face d)))),
          sweepName b 0 3]] []
        [(tag1Track M hostIn legs root stem fringe d b (hostIn (M.rotBefore (M.pair (M.face d)))),
            sweepName b 0 3)]).mergeRegion
        [copyNode T.L [tag1Track M hostIn legs root stem fringe d b (hostIn (M.rot (M.rot (M.face d)))),
          tag1Track M hostIn legs root stem fringe d b (sweepName b 0 4)]] []
        [(tag1Track M hostIn legs root stem fringe d b (hostIn (M.rot (M.rot (M.face d)))),
          tag1Track M hostIn legs root stem fringe d b (sweepName b 0 4))] := by
  simp only [tag1Write,sweepTrack_eq]
  rfl

/-- **The physical other nodes of the state of the sweep after the preparation** are those of `tag1PrepRest`. -/
theorem tag1Prepare_restPhys (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (oldNP : ∀ v ∈ old, T.physNode v = false) (X : List MacroVertex)
    (St : T.SweepState (T.tag1Prepare M hostIn legs root stem fringe d b m) (M.shore (M.face d))
      (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b) (hostIn (M.face d))
      (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d)))
      (tag1Interval M hostIn fringe d b) b m.1.length 8 X) :
    (T.physOf X).Perm (T.tag1PrepRest M hostIn legs root stem fringe d b) := by
  obtain ⟨-,inB,-⟩ := blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  have dB := inB d (by simp)
  have eB := inB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have decI := T.tag1Interval_decoders M hostIn fringe d b (fun f hf => (W.leaves d dB f hf).1)
    (fun f hf => (W.leaves _ eB f hf).1)
  have ph := T.tag1Prepare_physOf M m hostIn legs physical old root stem fringe W d bb b hrx hry oldNP
  have e := T.physOf_perm St.nodes
  rw [T.physOf_append,T.physOf_append,T.physOf_append,T.physOf_of_phys _ (T.physNode_sideNodes _ _ _ _),
    T.physOf_of_phys _ (T.physNode_sideNodesV _ _ _ _),T.physOf_of_phys _ (T.physNode_path _ decI)] at e
  exact (List.perm_append_left_iff _).mp (e.symm.trans ph)

/-- **The physical nodes written by the black bigon move, before the renaming of its two merges**: the two bare
corners, the physical rest and the strips moved by the four clearings of the preparation renamed by the sweep, the slid
leaves, the chains moved by the closing and the COPY nodes on their new legs. -/
def tag1PhysPre (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d b : ℕ) : List MacroVertex :=
  [cornerNode (T.L.corner (M.shore (M.face d))) (tag1SideY M legs root stem d b).r
      (tag1SideY M legs root stem d b).bin (tag1SideY M legs root stem d b).bout,
    cornerNode (T.L.corner (!M.shore (M.face d))) (tag1SideX M legs root stem fringe d b).r
      (tag1SideX M legs root stem fringe d b).bin (tag1SideX M legs root stem fringe d b).bout] ++
  (blackBigonRest T M hostIn legs [] root stem fringe d ++ T.tag1StripsAX M legs root d b ++
      T.tag1StripsBX M legs root d b ++ T.tag1StripsAY M legs root d b ++ T.tag1StripsBY M legs root d b).map
    (renameNode (tag1Track M hostIn legs root stem fringe d b)) ++
  (tag1SlidU M hostIn legs root stem fringe d b).flatMap (FringeLeaf.nodes T) ++
  (tag1SlidV M hostIn legs root stem fringe d b).flatMap (FringeLeaf.nodes T) ++
  (stripChain (T.strip (!M.shore (M.face d))) (sweepName b (8 + 2 * (tag1Interval M hostIn fringe d b).length) 0)
      (tag1ChainCX M hostIn legs root stem fringe d b) ++
    stripChain (T.strip (M.shore (M.face d))) (sweepName b (8 + 2 * (tag1Interval M hostIn fringe d b).length + 1) 0)
      (tag1ChainCY M hostIn legs root stem fringe d b)) ++
  [copyNode T.L ((clearChain b (8 + 2 * (tag1Interval M hostIn fringe d b).length)
      ((tag1SideX M legs root stem fringe d b).others ++ [(tag1SideX M legs root stem fringe d b).r]) 0).map (·.2.1)),
    copyNode T.L ((clearChain b (8 + 2 * (tag1Interval M hostIn fringe d b).length + 1)
      ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others) 0).map (·.2.1))]

/-- **The physical nodes after the black bigon move** (Lemma 14.9): those of `tag1PhysPre`, renamed
by the two merges. -/
theorem tag1Write_physOf (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (oldNP : ∀ v ∈ old, T.physNode v = false) :
    (T.physOf (T.tag1Write M hostIn legs root stem fringe d b m).2.2).Perm
      ((T.tag1PhysPre M hostIn legs root stem fringe d b).map
          (renameNode (tag1Merge M hostIn legs root stem fringe d b))) := by
  obtain ⟨-,inB,-,-,-,-,-,-,-,-,-⟩ := blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  have bxB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨-,X₈,St⟩ := T.tag1Prepare_state M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  have rest₈ := T.tag1Prepare_restPhys M m hostIn legs physical old root stem fringe W d bb b hrx hry oldNP X₈ St
  obtain ⟨X',Sf,phX'⟩ := T.sweep_physNodes _ b m.1.length mates _ 8 _ _ _ _ _ _ _ X₈ le_rfl St
  rw [T.tag1Write_eq M hostIn legs root stem fringe d b m]
  set se := M.shore (M.face d) with hse
  set U := tag1SideY M legs root stem d b with hU
  set V := tag1SideX M legs root stem fringe d b with hV
  set fs := tag1Interval M hostIn fringe d b with hfs
  set vIn := passIn (fringe d) (hostIn d) (hostName (M.name d)) with hvIn
  set n := fs.length with hn
  set τ := tag1Track M hostIn legs root stem fringe d b with hτ
  set E := sweepEnd se b n 8 fs U V (hostName (M.name (M.face d))) vIn with hE
  set mS := T.sweep se b m.1.length n 8 fs (T.tag1Prepare M hostIn legs root stem fringe d b m) U V (hostIn (M.face d))
    vIn with hmS
  obtain ⟨er,eo,vr,vo⟩ := sweepEnd_sides se b n 8 fs U V (hostName (M.name (M.face d))) vIn
  obtain ⟨-,-,-,ebin,ebout,-,-,-,vbin,vbout⟩ := sweepEnd_fixed se b n 8 fs U V (hostName (M.name (M.face d))) vIn
  -- the physical nodes at the end of the sweep
  have phS : (T.physOf mS.2.2).Perm (T.sideNodes se E.1 (hostIn (M.face d)) E.2.2 ++
      T.sideNodesV (!se) E.2.1 E.2.2 (hostIn (M.face d)) ++ T.physOf X') := by
    have e := Sf.nodes
    rw [List.flatMap_nil,List.append_nil] at e
    have e' := T.physOf_perm e
    rw [T.physOf_append,T.physOf_append,T.physOf_of_phys _ (T.physNode_sideNodes _ _ _ _),
      T.physOf_of_phys _ (T.physNode_sideNodesV _ _ _ _)] at e'
    exact e'
  have phC := T.physOf_closeFace mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b (8 + 2 * n) m.1.length (T.physOf X') phS
  rw [er,eo,vr,vo,ebin,ebout,vbin,vbout] at phC
  -- the physical other nodes at the end of the sweep, written out
  have phX : (T.physOf X').Perm ((T.tag1PrepRest M hostIn legs root stem fringe d b).map (renameNode τ) ++
      (tag1SlidU M hostIn legs root stem fringe d b).flatMap (FringeLeaf.nodes T) ++
      (tag1SlidV M hostIn legs root stem fringe d b).flatMap (FringeLeaf.nodes T)) := by
    refine phX'.trans ((T.sweepPhysX_perm se b n 8 fs U V vIn (T.physOf X₈)).trans ?_)
    exact ((rest₈.map _).append_right _).append_right _
  -- the two identity COPY nodes, renamed by the sweep
  have hbx : hostName (M.name (M.rotBefore (M.pair (M.face d)))) < b :=
    hb _ (W.wf.ports _ (W.nodes.symm.subset (by
      simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map_of_mem bxB))))))
      (hostName (M.name (M.rotBefore (M.pair (M.face d)))),false) (by simp [LiveMap.cornerOf,cornerNode]))
  have τ3 : τ (sweepName b 0 3) = sweepName b 0 3 := by
    refine sweepTrackName_fix se b n 8 fs U V _ (fun k' hk h => ?_) (fun h => ?_) (fun h => ?_)
    · have := (sweepName_injective b h).1; omega
    · have := (sweepName_injective b h).2; simp [hU,tag1SideY] at this
    · have := sweepName_ge b 0 3
      simp only [hV,tag1SideX] at h
      omega
  set hx := τ (hostIn (M.rotBefore (M.pair (M.face d)))) with hhx
  set hy := τ (hostIn (M.rot (M.rot (M.face d)))) with hhy
  set hy' := τ (sweepName b 0 4) with hhy'
  have idx : renameNode τ (copyNode T.L [hostIn (M.rotBefore (M.pair (M.face d))),sweepName b 0 3]) =
      copyNode T.L [hx,sweepName b 0 3] := by rw [renameNode_copyNode_two,τ3]
  have idy : renameNode τ (copyNode T.L [hostIn (M.rot (M.rot (M.face d))),sweepName b 0 4]) =
      copyNode T.L [hy,hy'] := renameNode_copyNode_two _ _ _ _
  -- the data of the two merges
  obtain ⟨-,-,-,-,-,-,-,-,ne₃,ne₄⟩ := T.tag1Merge_data M m hostIn legs physical old root stem fringe W d bb b hb
    mates hrx hry
  have ehy : ((sweepTrack se b n 8 fs U V (copyNode T.L [hostIn (M.rot (M.rot (M.face d))),sweepName b 0 4])).2.headD
      (0,false)).1 = hy := by
    rw [sweepTrack_eq,renameNode_copyNode_two]; rfl
  have ehy' : (((sweepTrack se b n 8 fs U V (copyNode T.L [hostIn (M.rot (M.rot (M.face d))),sweepName b 0 4])).2.drop
      1).headD (0,false)).1 = hy' := by
    rw [sweepTrack_eq,renameNode_copyNode_two]; rfl
  have ne₃' : hy ≠ sweepName b 0 3 := by rw [← ehy]; exact ne₃
  have ne₄' : hy' ≠ sweepName b 0 3 := by rw [← ehy']; exact ne₄
  -- the blocks
  set CU := cornerNode (T.L.corner se) U.r U.bin U.bout with hCU
  set CV := cornerNode (T.L.corner (!se)) V.r V.bin V.bout with hCV
  set R0 := (blackBigonRest T M hostIn legs [] root stem fringe d).map (renameNode τ) with hR0
  set SX := (T.tag1StripsAX M legs root d b ++ T.tag1StripsBX M legs root d b ++ T.tag1StripsAY M legs root d b ++
    T.tag1StripsBY M legs root d b).map (renameNode τ) with hSX
  set SU := (tag1SlidU M hostIn legs root stem fringe d b).flatMap (FringeLeaf.nodes T) with hSU
  set SV := (tag1SlidV M hostIn legs root stem fringe d b).flatMap (FringeLeaf.nodes T) with hSV
  set cV := stripChain (T.strip (!se)) (sweepName b (8 + 2 * n) 0)
    (revChain (clearChain b (8 + 2 * n) (V.others ++ [V.r]) 0)) with hcV
  set cU := stripChain (T.strip se) (sweepName b (8 + 2 * n + 1) 0)
    (revChain (clearChain b (8 + 2 * n + 1) (U.r :: U.others) 0)) with hcU
  set KV := copyNode T.L ((clearChain b (8 + 2 * n) (V.others ++ [V.r]) 0).map (·.2.1)) with hKV
  set KU := copyNode T.L ((clearChain b (8 + 2 * n + 1) (U.r :: U.others) 0).map (·.2.1)) with hKU
  set Q := [CU,CV] ++ (R0 ++ SX) ++ SU ++ SV ++ (cV ++ cU) ++ [KV,KU] with hQ
  have rest : (T.tag1PrepRest M hostIn legs root stem fringe d b).map (renameNode τ) =
      R0 ++ [copyNode T.L [hx,sweepName b 0 3],copyNode T.L [hy,hy']] ++ SX := by
    simp only [tag1PrepRest,List.map_append,List.map_cons,List.map_nil,idx,idy,hR0,hSX,List.append_assoc]
  rw [rest] at phX
  set mC := T.closeFace mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b (8 + 2 * n) m.1.length with hmC
  have p₁ : (T.physOf mC.2.2).Perm ([copyNode T.L [hx,sweepName b 0 3]] ++ (copyNode T.L [hy,hy'] :: Q)) := by
    refine phC.trans (List.perm_iff_count.mpr fun v => ?_)
    have c := phX.count_eq v
    simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append,hQ] at c ⊢
    omega
  have m₁ := T.physOf_mergeStep (m := mC) (R := [copyNode T.L [hx,sweepName b 0 3]]) [] [(hx,sweepName b 0 3)]
    (fun v hv => by rw [List.mem_singleton.mp hv]; exact T.physNode_copy _) p₁
  rw [List.map_cons,renameNode_mergeRename_copy T.L hx (sweepName b 0 3) hy hy' ne₃' ne₄'] at m₁
  have m₂ := T.physOf_mergeStep (R := [copyNode T.L [hy,hy']]) [] [(hy,hy')]
    (fun v hv => by rw [List.mem_singleton.mp hv]; exact T.physNode_copy _) m₁
  refine m₂.trans (List.Perm.of_eq ?_)
  show (Q.map (renameNode (mergeRename [(hx,sweepName b 0 3)]))).map (renameNode (mergeRename [(hy,hy')])) = _
  rw [List.map_map]
  have eQ : Q = T.tag1PhysPre M hostIn legs root stem fringe d b := by
    simp only [hQ,tag1PhysPre,hCU,hCV,hR0,hSX,hSU,hSV,hcV,hcU,hKV,hKU,tag1ChainCX,tag1ChainCY,List.map_append,
      List.append_assoc,List.cons_append,List.singleton_append]
    rfl
  rw [eQ]
  refine List.map_congr_left fun v _ => ?_
  simp only [Function.comp_apply,renameNode_renameNode]
  rfl

end ReplayTable

end SymPlGH.Record.Direct
