module

public import SymPlGH.Even.Direct.Bigon.BigonTag1Close
public import SymPlGH.Even.Direct.Bigon.BigonCloseKeep
public import SymPlGH.Even.Direct.Bigon.BigonPrepareNodes

/-!
# The merges of the black bigon move

See Lemma 14.9. After the closing of the face the two-leg COPY nodes through which
the two bare corners read their fresh host ribbons are merged away (`removeHostCopy_spec`). Each of them was written at
step `0`, is carried along the sweep, renamed as `sweepTrack` computes, and kept by the closing; both of its legs carry
the host word, and the two legs differ (`tag1Merge_data`). So the writer of tag 1 multiplies the value by `q⁻¹`, writes
a well-formed drawing and keeps the route typing (`tag1Write_value`), and the replay state after the move is route typed
(`tag1State_routeTyped`).

* `bigon_hostIn_apart`: the host ribbon read by a bare corner is apart from the ribbons the preparation rewrites.
* `ReplayTable.tag1Close_keep`: the closing keeps the other nodes and the other words.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

variable {M : LiveMap}

/-- **The host ribbon read by a bare corner is apart from the ribbons the preparation rewrites** (Section 14): in
a written state at a black bigon, the host ribbon read by `bx` or by `ay` is none of the internal ribbons of the host
path of `d` and none of the legs of the four stems. -/
theorem bigon_hostIn_apart {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (m : Macro) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (bb : M.BlackBigonAt d) :
    ∀ j ∈ [M.rotBefore (M.pair (M.face d)),M.rot (M.rot (M.face d))],
      hostIn j ∉ hostName (M.name d) :: pathInternal (fringe d) ∧
      hostIn j ∉ linkLegs (root d) (stem d) ++ linkLegs (root (M.rotBefore (M.pair (M.face d))))
        (stem (M.rotBefore (M.pair (M.face d)))) ++ linkLegs (root (M.face d)) (stem (M.face d)) ++
        linkLegs (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d)))) := by
  intro j hj
  have col := W.coloured
  obtain ⟨nd4,inB,vbx,vby,vde,fe,se,sbx,sby,vx,vy⟩ :=
    blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  have dB := inB d (by simp)
  have eB := inB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have bxB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have byB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have jB : j ∈ M.blackDarts := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl <;> assumption
  have jlt := ((M.mem_blackDarts j).mp jB).1
  obtain ⟨p,plt,hp⟩ := col.face_surj j jlt
  have pB : p ∈ M.blackDarts :=
    (M.mem_blackDarts p).mpr ⟨plt,by rw [← col.blackFace p plt,hp]; exact ((M.mem_blackDarts j).mp jB).2⟩
  have pd : p ≠ d := by
    rintro rfl
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with h | h
    · exact nd4.2.1.1 (hp.trans h)
    · exact nd4.2.1.2 (hp.trans h)
  have inProgram : hostIn j ∈ shapePiece M root stem fringe (1,p) := by
    have := hostPath_ins (fringe p) _ _ (W.paths p pB)
    rw [hp] at this
    show hostIn j ∈ hostName (M.name p) :: (fringe p).map FringeLeaf.hostOut
    rw [← this]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  obtain ⟨ndG,-⟩ := shape_separation T M m W.wf hostIn legs physical old root stem fringe col W.nodes W.phys W.ends
    W.copyLegs W.paths
  have apart : ∀ k i, k < 3 → i ∈ M.blackDarts → ((1 : ℕ),p) ≠ (k,i) →
      hostIn j ∈ shapePiece M root stem fringe (k,i) → False := fun k i hk hi ne hx =>
    slot_apart _ _ ndG (mem_shapeSlots M 1 p (by omega) pB) (mem_shapeSlots M k i hk hi) ne inProgram hx
  constructor
  · intro h
    rcases List.mem_cons.mp h with h | h
    · exact apart 1 d (by omega) dB (by simp [pd]) (by rw [h]; exact List.mem_cons_self)
    · rcases pathInternal_mem (fringe d) h with h | h
      · exact apart 1 d (by omega) dB (by simp [pd]) (List.mem_cons_of_mem _ h)
      · exact apart 2 d (by omega) dB (by simp) h
  · intro h
    simp only [List.mem_append] at h
    rcases h with ((h | h) | h) | h
    · exact apart 0 d (by omega) dB (by simp) h
    · exact apart 0 _ (by omega) bxB (by simp) h
    · exact apart 0 _ (by omega) eB (by simp) h
    · exact apart 0 _ (by omega) byB (by simp) h

/-- Renaming a two-port copy node renames its ports. -/
theorem renameNode_copyNode_two (σ : ℕ → ℕ) (L : PhysicalLabels) (a u : ℕ) :
    renameNode σ (copyNode L [a,u]) = copyNode L [σ a,σ u] := by
  simp [renameNode,copyNode]

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The end of the sweep of the black bigon move and the inputs of its closing** (Lemma 14.9): from any state of the
sweep that the preparation reaches, the sweep ends in a state with an empty interval whose other nodes contain the
carried nodes; the other legs of the COPY nodes of the two endpoints are distinct and carry the strand letters of their
shores. -/
theorem tag1Close_inputs (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (X : List MacroVertex)
    (St : T.SweepState (T.tag1Prepare M hostIn legs root stem fringe d b m) (M.shore (M.face d))
      (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b) (hostIn (M.face d))
      (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d)))
      (tag1Interval M hostIn fringe d b) b m.1.length 8 X) :
    let se := M.shore (M.face d)
    let U := tag1SideY M legs root stem d b
    let V := tag1SideX M legs root stem fringe d b
    let fs := tag1Interval M hostIn fringe d b
    let vIn := passIn (fringe d) (hostIn d) (hostName (M.name d))
    let n := fs.length
    let E := sweepEnd se b n 8 fs U V (hostName (M.name (M.face d))) vIn
    let mS := T.sweep se b m.1.length n 8 fs (T.tag1Prepare M hostIn legs root stem fringe d b m) U V
      (hostIn (M.face d)) vIn
    ∃ X', T.SweepState mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 E.2.2 [] b m.1.length (8 + 2 * n) X' ∧
      (∀ v ∈ X, sweepTrack se b n 8 fs U V v ∈ X') ∧
      (E.1.r :: E.1.others).Nodup ∧ (E.2.1.r :: E.2.1.others).Nodup ∧
      (∀ o ∈ E.1.others, macroWord mS o = [(T.L.strand se,false)]) ∧
      (∀ o ∈ E.2.1.others, macroWord mS o = [(T.L.strand (!se),false)]) := by
  intro se U V fs vIn n E mS
  have hU : U = tag1SideY M legs root stem d b := rfl
  have hV : V = tag1SideX M legs root stem fringe d b := rfl
  have Ys := T.tag1_yStage M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  have Xs := T.tag1_xStage M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  dsimp only at Ys Xs
  obtain ⟨-,-,-,keep₈,-,words₈,-,-,-,othJ,othNd,-,-,-⟩ := Ys
  obtain ⟨-,wf₆,⟨Z₆,n₆⟩,-,-,words₆,-,-,-,othxJ,othxNd,-,-,-⟩ := Xs
  obtain ⟨X',Sf,tr⟩ := T.sweep_end se b m.1.length mates n 8 fs _ U V _ _ vIn X le_rfl St
  obtain ⟨er,eo,vr,vo⟩ := sweepEnd_sides se b n 8 fs U V (hostName (M.name (M.face d))) vIn
  have frame := T.sweep_frame se b m.1.length mates n 8 fs _ U V _ _ vIn X le_rfl St
  -- the other legs of the COPY nodes
  have oIn : ∀ o ∈ U.others ++ V.others, o ∈ (T.tag1Prepare M hostIn legs root stem fringe d b m).2.1.map Prod.fst :=
    fun o ho => St.portNames T o (by
      rw [hU,hV] at ho
      rw [portList_append,portList_append,portList_append]
      rcases List.mem_append.mp ho with ho | ho <;> simp [sideNodes,sideNodesV,portList,ports_copyNode,ho])
  have oF : ∀ o ∈ U.others ++ V.others, macroWord mS o =
      macroWord (T.tag1Prepare M hostIn legs root stem fringe d b m) o := fun o ho =>
    (frame o (oIn o ho) (St.others o ho)).2
  have ndOU : (E.1.r :: E.1.others).Nodup := by
    rw [er,eo]
    refine List.nodup_cons.mpr ⟨fun h => St.others _ (List.mem_append_left _ h) (by simp [sideNames,hU]),othNd⟩
  have ndOV : (E.2.1.r :: E.2.1.others).Nodup := by
    rw [vr,vo]
    refine List.nodup_cons.mpr ⟨fun h => St.others _ (List.mem_append_right _ h) (by simp [sideNames,hV]),
      (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp othxNd).2).2).2⟩
  have wOU : ∀ o ∈ E.1.others, macroWord mS o = [(T.L.strand se,false)] := by
    rw [eo]
    intro o ho
    rw [oF o (List.mem_append_left _ ho)]
    exact words₈ o (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ho)))
  have wOV : ∀ o ∈ E.2.1.others, macroWord mS o = [(T.L.strand (!se),false)] := by
    rw [vo]
    intro o ho
    rw [oF o (List.mem_append_right _ ho)]
    obtain ⟨j,e⟩ := othxJ o ho
    have o6 : o ∈ _ := wf₆.ports _ (n₆.symm.subset (List.mem_append_left _ List.mem_cons_self)) (o,false)
      (by
        rw [hV] at ho
        simp only [copyNode,List.mem_map,Prod.mk.injEq,and_true,exists_eq_right]
        exact List.mem_cons_of_mem _ (List.mem_append_left _ (by simpa [tag1SideX] using ho)))
    have k := keep₈ o o6 (fun h => by
      rcases List.mem_append.mp h with h | h
      · have := hb o (W.stemNames ((blackBigon_darts T m hostIn legs physical old root stem fringe W d bb).2.1
          _ (by simp)) o (List.mem_append_left _ h))
        rw [e] at this; have := sweepName_ge b 3 j; omega
      · rcases List.mem_cons.mp h with h | h
        · rw [e] at h; have := (sweepName_injective b h).1; omega
        · have := hb o (W.stemNames ((blackBigon_darts T m hostIn legs physical old root stem fringe W d bb).2.1
            _ (by simp)) o (List.mem_append_left _ h))
          rw [e] at this; have := sweepName_ge b 3 j; omega)
    have se' := (blackBigon_darts T m hostIn legs physical old root stem fringe W d bb).2.2.2.2.2.2.1
    exact k.2.trans ((words₆ o (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ho)))).trans (by
      show [(T.L.strand (M.shore d),false)] = [(T.L.strand (!M.shore (M.face d)),false)]
      rw [se']; simp))
  exact ⟨X',Sf,tr,ndOU,ndOV,wOU,wOV⟩

/-- **The closing after the preparation and the sweep keeps the other nodes and words** (Lemma 14.9): from any state of
the sweep that the preparation reaches, the sweep ends in a state whose other nodes contain the carried nodes, and the
closed drawing holds the two bare corners, those other nodes and the nodes of the clearings; every ribbon other than
the two cleared COPY legs, the two legs of the corners of the face and the two host ribbons of the face keeps its name
and its word through the closing. -/
theorem tag1Close_keep (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (X : List MacroVertex)
    (St : T.SweepState (T.tag1Prepare M hostIn legs root stem fringe d b m) (M.shore (M.face d))
      (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b) (hostIn (M.face d))
      (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d)))
      (tag1Interval M hostIn fringe d b) b m.1.length 8 X) :
    let se := M.shore (M.face d)
    let U := tag1SideY M legs root stem d b
    let V := tag1SideX M legs root stem fringe d b
    let fs := tag1Interval M hostIn fringe d b
    let vIn := passIn (fringe d) (hostIn d) (hostName (M.name d))
    let n := fs.length
    let E := sweepEnd se b n 8 fs U V (hostName (M.name (M.face d))) vIn
    let mS := T.sweep se b m.1.length n 8 fs (T.tag1Prepare M hostIn legs root stem fringe d b m) U V
      (hostIn (M.face d)) vIn
    let mC := T.closeFace mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b (8 + 2 * n) m.1.length
    ∃ X', T.SweepState mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 E.2.2 [] b m.1.length (8 + 2 * n) X' ∧
      (∀ v ∈ X, sweepTrack se b n 8 fs U V v ∈ X') ∧
      (∃ J, mC.2.2.Perm ([cornerNode (T.L.corner se) E.1.r E.1.bin E.1.bout,
        cornerNode (T.L.corner (!se)) E.2.1.r E.2.1.bin E.2.1.bout] ++ X' ++ J ++
        [copyNode T.L ((clearChain b (8 + 2 * n) (E.2.1.others ++ [E.2.1.r]) 0).map (·.2.1)),
          copyNode T.L ((clearChain b (8 + 2 * n + 1) (E.1.r :: E.1.others) 0).map (·.2.1))])) ∧
      (∀ x ∈ mS.2.1.map Prod.fst, x ∉ [E.1.n,E.2.1.n,E.2.1.ℓ,E.1.ℓ,hostIn (M.face d),E.2.2] →
        x ∈ mC.2.1.map Prod.fst ∧ macroWord mC x = macroWord mS x) ∧
      (∀ x ∈ (clearChain b (8 + 2 * n) (E.2.1.others ++ [E.2.1.r]) 0).map (·.2.1),
        x ∈ mC.2.1.map Prod.fst ∧ macroWord mC x = [(T.L.strand (!se),false)]) ∧
      (∀ y ∈ sweepName b (8 + 2 * n) 0 :: (clearChain b (8 + 2 * n) (E.2.1.others ++ [E.2.1.r]) 0).map (·.2.2),
        y ∈ mC.2.1.map Prod.fst ∧
          macroWord mC y = crossWord (macroWord mS) (chainCross [(E.2.1.y₁,E.2.1.y₂,E.2.1.ℓ,false)])) ∧
      (∀ x ∈ (clearChain b (8 + 2 * n + 1) (E.1.r :: E.1.others) 0).map (·.2.1),
        x ∈ mC.2.1.map Prod.fst ∧ macroWord mC x = [(T.L.strand se,false)]) ∧
      (∀ y ∈ sweepName b (8 + 2 * n + 1) 0 :: (clearChain b (8 + 2 * n + 1) (E.1.r :: E.1.others) 0).map (·.2.2),
        y ∈ mC.2.1.map Prod.fst ∧
          macroWord mC y = crossWord (macroWord mS) (chainCross [(E.1.y₁,E.1.y₂,E.1.ℓ,false)])) ∧
      T.OldSteps m.1 m.1.length (fun x => x) mS mC ∧
      (OldOpposite T.oldLetters mS → OldOpposite T.oldLetters mC) ∧
      (∀ L : ℕ → LabelledWord, ReplaysOn T.oldLetters mS L → (∀ k' j, 8 + 2 * n ≤ k' → L (sweepName b k' j) = []) →
        ReplaysOn T.oldLetters mC (replayRecord L
          (clearStepEvents mS b (8 + 2 * n) (E.2.1.others ++ [E.2.1.r]) [(E.2.1.y₁,E.2.1.y₂,E.2.1.ℓ,false)] ++
            clearStepEvents (T.clearOpt mS (!se) E.2.1.n [(E.2.1.y₁,E.2.1.y₂,E.2.1.ℓ,false)]
              (clearChain b (8 + 2 * n) (E.2.1.others ++ [E.2.1.r]) 0) (sweepName b (8 + 2 * n) 0)
              (chainOut (sweepName b (8 + 2 * n) 0) (clearChain b (8 + 2 * n) (E.2.1.others ++ [E.2.1.r]) 0))
              m.1.length) b (8 + 2 * n + 1) (E.1.r :: E.1.others) [(E.1.y₁,E.1.y₂,E.1.ℓ,false)]))) ∧
      (mS.toMap.IsPlanar → mC.toMap.IsPlanar) ∧ (T.OldBased mS → T.OldBased mC) := by
  intro se U V fs vIn n E mS mC
  obtain ⟨X',Sf,tr,ndOU,ndOV,wOU,wOV⟩ :=
    T.tag1Close_inputs M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry X St
  obtain ⟨perm,keep,lV,wV,lU,wU,osC,opC,rpC,plC,bdC⟩ := T.closeFace_keep mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b
    m.1.length (8 + 2 * n) X' Sf mates ndOU ndOV wOU wOV
  have preS : ∃ more, mS.1 = m.1 ++ more := (T.tag1Sweep_typed M m hostIn legs physical old root stem fringe W d bb b
    hb mates hrx hry allOneRoute T.allOneRoute_physicalOne).1
  exact ⟨X',Sf,tr,perm,keep,lV,wV,lU,wU,osC m.1 preS,opC,rpC,plC,bdC⟩

/-- **The data of the two merges of the black bigon move** (for Lemma 14.13): in the closed drawing the two
identity COPY nodes, carried along the sweep, are nodes on `hx` and `sweepName b 0 3` and on `hy` and `hy'`; their
four legs carry the host word; the two legs of each differ, and neither leg at `y` is the fresh host ribbon of `bx`. -/
theorem tag1Merge_data (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d) :
    let bx := M.rotBefore (M.pair (M.face d))
    let ay := M.rot (M.rot (M.face d))
    let se := M.shore (M.face d)
    let U := tag1SideY M legs root stem d b
    let V := tag1SideX M legs root stem fringe d b
    let fs := tag1Interval M hostIn fringe d b
    let vIn := passIn (fringe d) (hostIn d) (hostName (M.name d))
    let n := fs.length
    let E := sweepEnd se b n 8 fs U V (hostName (M.name (M.face d))) vIn
    let mS := T.sweep se b m.1.length n 8 fs (T.tag1Prepare M hostIn legs root stem fringe d b m) U V
      (hostIn (M.face d)) vIn
    let mC := T.closeFace mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b (8 + 2 * n) m.1.length
    let hx := ((sweepTrack se b n 8 fs U V (copyNode T.L [hostIn bx,sweepName b 0 3])).2.headD (0,false)).1
    let cy := sweepTrack se b n 8 fs U V (copyNode T.L [hostIn ay,sweepName b 0 4])
    let hy := (cy.2.headD (0,false)).1
    let hy' := ((cy.2.drop 1).headD (0,false)).1
    copyNode T.L [hx,sweepName b 0 3] ∈ mC.2.2 ∧ copyNode T.L [hy,hy'] ∈ mC.2.2 ∧
      macroWord mC hx = [(T.L.host,false)] ∧ macroWord mC (sweepName b 0 3) = [(T.L.host,false)] ∧
      macroWord mC hy = [(T.L.host,false)] ∧ macroWord mC hy' = [(T.L.host,false)] ∧
      hx ≠ sweepName b 0 3 ∧ hy ≠ hy' ∧ hy ≠ sweepName b 0 3 ∧ hy' ≠ sweepName b 0 3 := by
  intro bx ay se U V fs vIn n E mS mC hx cy hy hy'
  have hU : U = tag1SideY M legs root stem d b := rfl
  have hV : V = tag1SideX M legs root stem fringe d b := rfl
  obtain ⟨nd4,inB,vbx,vby,vde,fe,se',sbx,sby,vx,vy⟩ :=
    blackBigon_darts T m hostIn legs physical old root stem fringe W d bb
  have dB := inB d (by simp)
  have bxB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have byB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have col := W.coloured
  have hostNameIn : ∀ i ∈ M.blackDarts, hostName (M.name i) ∈ m.2.1.map Prod.fst := fun i hi =>
    W.wf.ports _ (W.nodes.symm.subset (by
      simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map_of_mem hi))))))
      (hostName (M.name i),false) (by simp [LiveMap.cornerOf,cornerNode])
  have hostInIn : ∀ i ∈ M.blackDarts, hostIn i ∈ m.2.1.map Prod.fst := fun i hi =>
    W.wf.ports _ (W.nodes.symm.subset (by
      simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map_of_mem hi))))))
      (hostIn i,false) (by simp [LiveMap.cornerOf,cornerNode])
  have hostIn' := hostInWord_of T M m hostIn fringe col W.paths W.hostWord W.hostOutWord
  -- the words of the host ribbons of the bare corners in the prepared drawing
  have P := T.tag1_passStage M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  have Kf := T.tag1Prepare_keep M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  dsimp only at P Kf
  obtain ⟨-,-,-,keep₄,-,-,-,-,-,-,-,-,-⟩ := P
  have notS : ∀ x, x < b → ∀ k j, x ≠ sweepName b k j := fun x hx k j h => by
    have := sweepName_ge b k j; omega
  have w₈ : ∀ j ∈ [bx,ay], macroWord (T.tag1Prepare M hostIn legs root stem fringe d b m) (hostIn j) =
      [(T.L.host,false)] := by
    intro j hj
    have jB : j ∈ M.blackDarts := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl <;> assumption
    obtain ⟨ap₁,ap₂⟩ := bigon_hostIn_apart T m hostIn legs physical old root stem fringe W d bb j hj
    have lt := hb _ (hostInIn j jB)
    have k₄ := keep₄ _ (hostInIn j jB) ap₁
    have k₈ := Kf _ k₄.1 (fun h => by
      rcases List.mem_append.mp h with h | h
      · exact ap₂ (by simp only [List.mem_append]; tauto)
      · rcases List.mem_cons.mp h with h | h
        · exact notS _ lt 2 1 h
        · exact ap₂ (by simp only [List.mem_append]; tauto)) (fun h => by
      rcases List.mem_append.mp h with h | h
      · exact ap₂ (by simp only [List.mem_append]; tauto)
      · rcases List.mem_cons.mp h with h | h
        · exact notS _ lt 5 _ h
        · exact ap₂ (by simp only [List.mem_append]; tauto))
    rw [k₈.2,k₄.2]; exact hostIn' j jB
  -- the state of the sweep, the carried nodes and the closing
  obtain ⟨-,X,St⟩ := T.tag1Prepare_state M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  obtain ⟨hX₁,hX₂⟩ := T.tag1Prepare_identityX M m hostIn legs physical old root stem fringe W d bb b hb X St
  have K := T.tag1Close_keep M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry X St
  obtain ⟨X',Sf₀,tr₀,⟨J,perm₀⟩,keepC₀,-⟩ := K
  have Sf : T.SweepState mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 E.2.2 [] b m.1.length (8 + 2 * n) X' := Sf₀
  have tr : ∀ v ∈ X, sweepTrack se b n 8 fs U V v ∈ X' := tr₀
  have perm : mC.2.2.Perm ([cornerNode (T.L.corner se) E.1.r E.1.bin E.1.bout,
      cornerNode (T.L.corner (!se)) E.2.1.r E.2.1.bin E.2.1.bout] ++ X' ++ J ++
      [copyNode T.L ((clearChain b (8 + 2 * n) (E.2.1.others ++ [E.2.1.r]) 0).map (·.2.1)),
        copyNode T.L ((clearChain b (8 + 2 * n + 1) (E.1.r :: E.1.others) 0).map (·.2.1))]) := perm₀
  have keepC : ∀ x ∈ mS.2.1.map Prod.fst, x ∉ [E.1.n,E.2.1.n,E.2.1.ℓ,E.1.ℓ,hostIn (M.face d),E.2.2] →
      x ∈ mC.2.1.map Prod.fst ∧ macroWord mC x = macroWord mS x := keepC₀
  have trW : ∀ v ∈ X, ∀ p ∈ v.2, macroWord mS (sweepTrackName se b n 8 fs U V p.1) =
      macroWord (T.tag1Prepare M hostIn legs root stem fringe d b m) p.1 :=
    T.sweep_trackWord se b m.1.length mates n 8 fs _ U V _ _ vIn X le_rfl St
  have Ubin : U.bin = sweepName b 0 4 := rfl
  have Vbout : V.bout = hostName (M.name bx) := rfl
  have boutLt : ∀ i ∈ M.blackDarts, hostName (M.name i) < b := fun i hi => hb _ (hostNameIn i hi)
  have bxLt : hostName (M.name bx) < b := boutLt bx bxB
  set τ := sweepTrackName se b n 8 fs U V with hτ
  have τinj : Function.Injective τ := sweepTrackName_injective se b n 8 fs U V
  have u₁₂ : sweepName b 0 4 ≠ sweepName b 0 3 := fun h => by
    have := (sweepName_injective b h).2; omega
  have fix₁ : τ (sweepName b 0 3) = sweepName b 0 3 :=
    sweepTrackName_fix se b n 8 fs U V _ (fun k' hk e => by have := (sweepName_injective b e).1; omega)
      (by rw [Ubin]; exact u₁₂.symm) (by rw [Vbout]; have := sweepName_ge b 0 3; omega)
  have hhx : hx = τ (hostIn bx) := by
    show ((sweepTrack se b n 8 fs U V (copyNode T.L [hostIn bx,sweepName b 0 3])).2.headD (0,false)).1 = _
    rw [sweepTrack_eq,renameNode_copyNode_two]; rfl
  have ecy : cy = copyNode T.L [τ (hostIn ay),τ (sweepName b 0 4)] := by
    show sweepTrack se b n 8 fs U V (copyNode T.L [hostIn ay,sweepName b 0 4]) = _
    rw [sweepTrack_eq,renameNode_copyNode_two]
  have hhy : hy = τ (hostIn ay) := by
    show (cy.2.headD (0,false)).1 = _
    rw [ecy]; rfl
  have hhy' : hy' = τ (sweepName b 0 4) := by
    show ((cy.2.drop 1).headD (0,false)).1 = _
    rw [ecy]; rfl
  have e₁ : sweepTrack se b n 8 fs U V (copyNode T.L [hostIn bx,sweepName b 0 3]) =
      copyNode T.L [hx,sweepName b 0 3] := by
    rw [sweepTrack_eq,renameNode_copyNode_two,← hτ,fix₁,← hhx]
  have e₂ : cy = copyNode T.L [hy,hy'] := by rw [hhy,hhy']; exact ecy
  have c₁ : copyNode T.L [hx,sweepName b 0 3] ∈ X' := e₁ ▸ tr _ hX₁
  have c₂ : copyNode T.L [hy,hy'] ∈ X' := e₂ ▸ tr _ hX₂
  have inC : ∀ v ∈ X', v ∈ mC.2.2 := fun v hv => perm.symm.subset (by
    simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inr hv)))
  -- the words in the swept drawing
  have wSx : macroWord mS hx = [(T.L.host,false)] := by
    rw [hhx,trW _ hX₁ (hostIn bx,false) List.mem_cons_self]; exact w₈ bx (by simp)
  have wSy : macroWord mS hy = [(T.L.host,false)] := by
    rw [hhy,trW _ hX₂ (hostIn ay,false) List.mem_cons_self]; exact w₈ ay (by simp)
  have wSy' : macroWord mS hy' = [(T.L.host,false)] := by
    rw [hhy',trW _ hX₂ (sweepName b 0 4,false) (List.mem_cons_of_mem _ List.mem_cons_self)]
    exact St.wordsU.2.2.2.2.2.2.1
  have wSu : macroWord mS (sweepName b 0 3) = [(T.L.host,false)] := by
    rw [← fix₁,trW _ hX₁ (sweepName b 0 3,false) (List.mem_cons_of_mem _ List.mem_cons_self)]
    exact St.wordsV.2.2.2.2.2.2.1
  -- the kept words in the closed drawing
  have outX : ∀ v ∈ X', ∀ p ∈ v.2, p.1 ∉ [E.1.n,E.2.1.n,E.2.1.ℓ,E.1.ℓ,hostIn (M.face d),E.2.2] := by
    intro v hv p hp h
    refine Sf.xPorts T v hv p hp ?_
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h | h | h | h | h | h <;> rw [h] <;>
      simp only [List.mem_append,List.mem_cons,eq_self_iff_true,true_or,or_true]
  have keepX : ∀ v ∈ X', ∀ p ∈ v.2, macroWord mC p.1 = macroWord mS p.1 := fun v hv p hp =>
    (keepC p.1 (Sf.xName T v hv p hp) (outX v hv p hp)).2
  -- the legs apart
  have oldNe : ∀ i ∈ M.blackDarts, ∀ j, hostIn i ≠ sweepName b 0 j := fun i hi j h => by
    have := hb _ (hostInIn i hi); have := sweepName_ge b 0 j; omega
  refine ⟨inC _ c₁,inC _ c₂,(keepX _ c₁ (hx,false) List.mem_cons_self).trans wSx,
    (keepX _ c₁ (sweepName b 0 3,false) (List.mem_cons_of_mem _ List.mem_cons_self)).trans wSu,
    (keepX _ c₂ (hy,false) List.mem_cons_self).trans wSy,
    (keepX _ c₂ (hy',false) (List.mem_cons_of_mem _ List.mem_cons_self)).trans wSy',?_,?_,?_,?_⟩
  · rw [hhx,← fix₁]; exact fun h => oldNe bx bxB _ (τinj h)
  · rw [hhy,hhy']; exact fun h => oldNe ay byB _ (τinj h)
  · rw [hhy,← fix₁]; exact fun h => oldNe ay byB _ (τinj h)
  · rw [hhy',← fix₁]; exact fun h => u₁₂ (τinj h)

end ReplayTable

end SymPlGH.Record.Direct
