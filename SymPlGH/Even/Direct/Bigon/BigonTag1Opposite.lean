module

public import SymPlGH.Even.Direct.Bigon.BigonJunctionWords
public import SymPlGH.Even.Direct.OppositeSweep

/-!
# The two ends of the old ribbons after the black bigon move

See Section 14. The black bigon move keeps every ribbon of
old letters with a port of each flag (`tag1Write_opposite`): the preparation (`tag1Prepare_opposite`), the sweep
(`sweep_opposite`), the closing of the face (`tag1Close_keep`) and the two merges of the identity COPY nodes, whose two
legs carry the host letter (`OldOpposite.merge_host_copy`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

/-- **The merge of the two legs of a two-leg COPY node keeps the two ends of the old ribbons**: its legs carry letters
that are not old. -/
theorem OldOpposite.merge_host_copy {oldLetters : List ℕ} {m : Macro} (opp : OldOpposite oldLetters m)
    (L : PhysicalLabels) (a u : ℕ) (sub : [copyNode L [a,u]].Subperm m.2.2)
    (wa : ∃ x ∈ macroWord m a, x.1 ∉ oldLetters) (wu : ∃ x ∈ macroWord m u, x.1 ∉ oldLetters) :
    OldOpposite oldLetters (m.mergeRegion [copyNode L [a,u]] [] [(a,u)]) := by
  refine opp.mergeRegion _ [] _ sub fun e _ old => ?_
  have ea : e ≠ a := by
    rintro rfl
    obtain ⟨x,hx,hn⟩ := wa
    exact hn (old x hx)
  have eu : e ≠ u := by
    rintro rfl
    obtain ⟨x,hx,hn⟩ := wu
    exact hn (old x hx)
  refine ⟨fun q hq => ?_,mergeRename_single_ne a u e eu⟩
  simp only [copyNode,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_cons,List.map_nil,List.mem_cons,
    List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact Ne.symm ea
  · exact Ne.symm eu

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The black bigon move keeps the two ends of the old ribbons** (Section 14). -/
theorem tag1Write_opposite (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bb : M.BlackBigonAt d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hrx : rotateAt (root d) (legs (M.vertex d)) =
      root d :: (tag1OthersX M legs root d ++ [root (M.rotBefore (M.pair (M.face d)))]))
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (opp : OldOpposite T.oldLetters m) :
    OldOpposite T.oldLetters (T.tag1Write M hostIn legs root stem fringe d b m) := by
  have o₈ := T.tag1Prepare_opposite M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry opp
  obtain ⟨-,X,St⟩ := T.tag1Prepare_state M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  have oS := T.sweep_opposite (M.shore (M.face d)) b m.1.length mates (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) _ (tag1SideY M legs root stem d b) (tag1SideX M legs root stem fringe d b)
    (hostIn (M.face d)) (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d))) X le_rfl
    St o₈
  obtain ⟨-,-,-,-,-,-,-,-,-,-,hC,-⟩ :=
    T.tag1Close_keep M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry X St
  have oC := hC oS
  have C := T.tag1Close_value M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  have D := T.tag1Merge_data M m hostIn legs physical old root stem fringe W d bb b hb mates hrx hry
  obtain ⟨-,wfC,-⟩ := C
  obtain ⟨c₁,c₂,wx,w₁,wy,w₂,a₁,-,a₃,a₄⟩ := D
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
  have hostNot : ∀ (mm : Macro) (x : ℕ), macroWord mm x = [(T.L.host,false)] →
      ∃ a ∈ macroWord mm x, a.1 ∉ T.oldLetters := fun mm x h =>
    ⟨_,by rw [h]; exact List.mem_singleton_self _,T.physicalLetters.2.2⟩
  -- the first merge
  obtain ⟨-,-,n₁,keep₁⟩ := T.removeHostCopy_spec mC wfC ax (sweepName b 0 3) _ (List.perm_cons_erase c₁) wx w₁ a₁
  have o₁ := oC.merge_host_copy T.L ax (sweepName b 0 3) (List.singleton_sublist.mpr c₁).subperm (hostNot _ _ wx)
    (hostNot _ _ w₁)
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
  exact o₁.merge_host_copy T.L ay ay' (List.singleton_sublist.mpr c₂').subperm (hostNot _ _ wy₁) (hostNot _ _ w₂₁)

end ReplayTable

end SymPlGH.Record.Direct
