module

public import SymPlGH.Even.Direct.Bigon.BigonTag1Write

/-!
# The writer of the black bigon move: value, well-formedness and route typing

See Lemma 14.9. On a written state at a black bigon the writer of tag 1 multiplies
the
value by `q⁻¹`, writes a well-formed drawing and keeps the route typing (`tag1Write_value`): after the closing of the
face (`tag1Close_value`) the two identity COPY nodes are merged away (`removeHostCopy_spec`, `typedStep_mergeRegion`) on
the data of `tag1Merge_data`. The replay state after the move is route typed (`tag1State_routeTyped`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- The single merge renaming fixes every name other than `u`. -/
theorem mergeRename_single_ne (a u e : ℕ) (h : e ≠ u) : mergeRename [(a,u)] e = e := by
  have h' : (u = e) = False := propext ⟨fun x => h x.symm,False.elim⟩
  simp [mergeRename,List.find?,h']

/-- The single merge renaming fixes a two-port copy node whose ports avoid `u`. -/
theorem renameNode_mergeRename_copy (L : PhysicalLabels) (a u a' u' : ℕ) (h₁ : a' ≠ u) (h₂ : u' ≠ u) :
    renameNode (mergeRename [(a,u)]) (copyNode L [a',u']) = copyNode L [a',u'] := by
  rw [renameNode_copyNode_two,mergeRename_single_ne a u a' h₁,mergeRename_single_ne a u u' h₂]

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The writer of the black bigon move** (tag 1, Lemma 14.9): on a written state at a black bigon, with a base above
every name of the drawing, the value of the state is `q⁻¹` times the value of the written drawing, which is well
formed, and every typing of the route with physical labels of list `1` is kept. -/
theorem tag1Write_value (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d) :
    macroDenote T.alphabet m = (T.q : K)⁻¹ * macroDenote T.alphabet (T.tag1Write M hostIn legs root stem fringe d b m) ∧
      (T.tag1Write M hostIn legs root stem fringe d b m).WellFormed ∧
      ∀ (R : RouteTyping), T.PhysicalOne R → TypedStep T R m (T.tag1Write M hostIn legs root stem fringe d b m) := by
  have C := T.tag1Close_value M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  have D := T.tag1Merge_data M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  obtain ⟨val,wfC,typC⟩ := C
  obtain ⟨c₁,c₂,wx,w₁,wy,w₂,a₁,a₂,a₃,a₄⟩ := D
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
  obtain ⟨v₁,wf₁,n₁,keep₁⟩ := T.removeHostCopy_spec mC wfC ax (sweepName b 0 3) _ (List.perm_cons_erase c₁)
    wx w₁ a₁
  set m₁ := mC.mergeRegion [copyNode T.L [ax,sweepName b 0 3]] [] [(ax,sweepName b 0 3)] with hm₁
  have ne : copyNode T.L [ay,ay'] ≠ copyNode T.L [ax,sweepName b 0 3] :=
    copyNode_two_ne T.L ay _ ax _ [] a₄.symm
  have c₂' : copyNode T.L [ay,ay'] ∈ m₁.2.2 := by
    refine n₁.symm.subset (List.mem_map.mpr ⟨copyNode T.L [ay,ay'],(List.mem_erase_of_ne ne).mpr c₂,?_⟩)
    exact renameNode_mergeRename_copy T.L ax _ ay _ a₃ a₄
  have ayIn : ay ∈ mC.2.1.map Prod.fst := wfC.ports _ c₂ (ay,false) List.mem_cons_self
  have ay'In : ay' ∈ mC.2.1.map Prod.fst := wfC.ports _ c₂ (ay',false) (List.mem_cons_of_mem _ List.mem_cons_self)
  have wy₁ : macroWord m₁ ay = [(T.L.host,false)] := by rw [(keep₁ ay ayIn a₃).2]; exact wy
  have w₂₁ : macroWord m₁ ay' = [(T.L.host,false)] := by rw [(keep₁ _ ay'In a₄).2]; exact w₂
  -- the second merge
  obtain ⟨v₂,wf₂,-,-⟩ := T.removeHostCopy_spec m₁ wf₁ ay ay' _ (List.perm_cons_erase c₂') wy₁ w₂₁ a₂
  refine ⟨val.trans (by rw [v₁,v₂]),wf₂,fun R P => ?_⟩
  have t₁ : TypedStep T R mC m₁ := typedStep_mergeRegion T R mC wfC _ [] _
    (List.singleton_sublist.mpr c₁).subperm (fun e he => absurd he List.not_mem_nil)
    (fun p hp => by rw [List.mem_singleton.mp hp]; exact w₁.trans wx.symm)
    (fun p hp => by
      rw [List.mem_singleton.mp hp]
      exact ⟨List.not_mem_nil,by simpa using a₁⟩)
    (by simpa using a₁)
  have t₂ : TypedStep T R m₁ _ := typedStep_mergeRegion T R m₁ wf₁ [copyNode T.L [ay,ay']] [] [(ay,ay')]
    (List.singleton_sublist.mpr c₂').subperm (fun e he => absurd he List.not_mem_nil)
    (fun p hp => by rw [List.mem_singleton.mp hp]; exact w₂₁.trans wy₁.symm)
    (fun p hp => by
      rw [List.mem_singleton.mp hp]
      exact ⟨List.not_mem_nil,by simpa using a₂⟩)
    (by simpa using a₂)
  exact (typC R P).trans T (t₁.trans T t₂)

/-- **The replay state after the black bigon move is route typed** (for Lemma 14.13): from a route-typed
written state, for every typing of the route whose physical labels are of list `1`. -/
theorem tag1State_routeTyped (R : RouteTyping) (P : T.PhysicalOne R) (M : LiveMap) (s : MacroState)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d) (h : s.RouteTyped T R) :
    (T.tag1State M hostIn legs root stem fringe d s).RouteTyped T R :=
  routeTyped_of_typedStep T R s _ h W.wf ((T.tag1Write_value M s.1 hostIn legs physical old root stem fringe W d bb
    s.freshBase (fun _ hx => s.drawingName_lt_freshBase hx) mates hrx hry).2.2 R P)

end ReplayTable

end SymPlGH.Record.Direct
