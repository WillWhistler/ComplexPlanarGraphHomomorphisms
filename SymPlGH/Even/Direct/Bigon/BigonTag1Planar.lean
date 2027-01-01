module

public import SymPlGH.Even.Direct.Bigon.BigonTag1State
public import SymPlGH.Even.Direct.Bigon.BigonSweepPlanar

/-!
# The black bigon move keeps the drawing plane

See Lemmas 14.9 and 14.23. On a written state at a black bigon the
writer of tag 1 writes a plane drawing when the written drawing is plane (`tag1Write_isPlanar`): the preparation
(`tag1Prepare_isPlanar`: the pass and the preparations of both endpoints), the sweep (`sweep_isPlanar`), the closing of
the face (`tag1Close_keep`) and the two merges of the identity COPY nodes (`removeHostCopy_isPlanar`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The preparation of the black bigon move keeps the drawing plane** (Lemmas 14.9 and 14.23): the pass and the
preparations of both endpoints. -/
theorem tag1Prepare_isPlanar (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (planar : m.toMap.IsPlanar) :
    (T.tag1Prepare M hostIn legs root stem fringe d b m).toMap.IsPlanar := by
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,p₄,-⟩ :=
    T.tag1_passStage M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,p₆,-⟩ :=
    T.tag1_xStage M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,p₈,-⟩ :=
    T.tag1_yStage M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  exact p₈ (p₆ (p₄ planar))

/-- **The black bigon move keeps the drawing plane** (Lemmas 14.9 and 14.23). -/
theorem tag1Write_isPlanar (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (planar : m.toMap.IsPlanar) :
    (T.tag1Write M hostIn legs root stem fringe d b m).toMap.IsPlanar := by
  have p₈ := T.tag1Prepare_isPlanar M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry planar
  obtain ⟨-,X,St⟩ := T.tag1Prepare_state M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  have pS := T.sweep_isPlanar (M.shore (M.face d)) b m.1.length mates (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) _ (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b)
    (hostIn (M.face d)) (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d))) X le_rfl
    St p₈
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,hC,-⟩ :=
    T.tag1Close_keep M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry X St
  have pC := hC pS
  obtain ⟨-,wfC,-⟩ := T.tag1Close_value M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  obtain ⟨c₁,c₂,wx,w₁,-,-,a₁,a₂,a₃,a₄⟩ :=
    T.tag1Merge_data M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  set mC := T.closeFace (T.sweep (M.shore (M.face d)) b m.1.length (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (T.tag1Prepare M hostIn legs root stem fringe d b m)
    (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b) (hostIn (M.face d))
    (passIn (fringe d) (hostIn d) (hostName (M.name d)))) (M.shore (M.face d))
    (sweepEnd (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8 (tag1Interval M hostIn fringe d b)
      (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b) (hostName (M.name (M.face d)))
      (passIn (fringe d) (hostIn d) (hostName (M.name d)))).1
    (sweepEnd (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8 (tag1Interval M hostIn fringe d b)
      (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b) (hostName (M.name (M.face d)))
      (passIn (fringe d) (hostIn d) (hostName (M.name d)))).2.1 (hostIn (M.face d))
    (sweepEnd (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8 (tag1Interval M hostIn fringe d b)
      (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b) (hostName (M.name (M.face d)))
      (passIn (fringe d) (hostIn d) (hostName (M.name d)))).2.2 b (8 + 2 * (tag1Interval M hostIn fringe d b).length)
    m.1.length with hmC
  set ax := ((sweepTrack (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b)
    (copyNode T.L [hostIn (M.rotBefore (M.pair (M.face d))),sweepName b 0 3])).2.headD (0,false)).1 with hax
  set cy := sweepTrack (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b)
    (copyNode T.L [hostIn (M.rot (M.rot (M.face d))),sweepName b 0 4]) with hcy
  set ay := (cy.2.headD (0,false)).1 with hay
  set ay' := ((cy.2.drop 1).headD (0,false)).1 with hay'
  have hw : T.tag1Write M hostIn legs root stem fringe d b m =
      (mC.mergeRegion [copyNode T.L [ax,sweepName b 0 3]] [] [(ax,sweepName b 0 3)]).mergeRegion
        [copyNode T.L [ay,ay']] [] [(ay,ay')] := rfl
  rw [hw]
  -- the first merge
  obtain ⟨-,wf₁,n₁,-⟩ := T.removeHostCopy_spec mC wfC ax (sweepName b 0 3) _ (List.perm_cons_erase c₁) wx w₁ a₁
  have p₁ := T.removeHostCopy_isPlanar mC wfC ax (sweepName b 0 3) _ (List.perm_cons_erase c₁) a₁ pC
  set m₁ := mC.mergeRegion [copyNode T.L [ax,sweepName b 0 3]] [] [(ax,sweepName b 0 3)] with hm₁
  have ne : copyNode T.L [ay,ay'] ≠ copyNode T.L [ax,sweepName b 0 3] :=
    copyNode_two_ne T.L ay _ ax _ [] a₄.symm
  have c₂' : copyNode T.L [ay,ay'] ∈ m₁.2.2 := by
    refine n₁.symm.subset (List.mem_map.mpr ⟨copyNode T.L [ay,ay'],(List.mem_erase_of_ne ne).mpr c₂,?_⟩)
    exact renameNode_mergeRename_copy T.L ax _ ay _ a₃ a₄
  -- the second merge
  exact T.removeHostCopy_isPlanar m₁ wf₁ ay ay' _ (List.perm_cons_erase c₂') a₂ p₁

end ReplayTable

end SymPlGH.Record.Direct
