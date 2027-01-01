module

public import SymPlGH.Even.Direct.Tag1Names
public import SymPlGH.Even.Direct.Degree.DegreeTwoStateMove

/-!
# The white legs after the black bigon move

Lemmas 14.9 and 14.23. After the black bigon move every
ribbon is a ribbon of the state or a slot of the move (`ReplayTable.tag1Write_ribbons`): the names of the written data
the move reads are ribbons of the state, and the slots `sweepName base k j` sit at `2 (mod 3)` above the base of the
state, so being a ribbon of the state or at `2 (mod 3)` passes every step of the writer (`names_tag1Write_in`).
The white darts of the live map after a cut are white darts of the live map with their names (`LiveMap.CutStep`), and
a leg name is `0 (mod 3)`, so after a move whose ribbons are ribbons before or `2 (mod 3)` the leg name of a white dart
names no ribbon when it named none before (`LiveMap.CutStep.whiteLegs`); so after the black bigon move
(`ReplayTable.tag1State_whiteLegs`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Source

/-- **The white legs pass a cut** (for Lemma 14.13): when every ribbon after a move is a ribbon
before or `2 (mod 3)`, the leg
name of a white dart of the live map after the cut, a white dart of the live map with its name, `0 (mod 3)`, names no
ribbon after the move when it named none before. -/
theorem LiveMap.CutStep.whiteLegs {M M' : LiveMap} {E : List ℕ} {rot pair : ℕ → ℕ}
    (cut : M.CutStep M' (dartCrosswalk M.count E) rot pair) {before after : List ℕ}
    (white : ∀ i < M.count, M.black i = false → legName (M.name i) ∉ before)
    (hr : ∀ e ∈ after, e ∈ before ∨ e % 3 = 2) :
    ∀ i < M'.count, M'.black i = false → legName (M'.name i) ∉ after := by
  intro i hi hw hmem
  have hlen : i < (dartCrosswalk M.count E).length := cut.count ▸ hi
  have hjm : (dartCrosswalk M.count E).getD i 0 ∈ dartCrosswalk M.count E := by
    rw [List.getD_eq_getElem _ _ hlen]
    exact List.getElem_mem hlen
  have hjlt := (mem_dartCrosswalk.mp hjm).1
  rw [cut.name i hi] at hmem
  have hwj : M.black ((dartCrosswalk M.count E).getD i 0) = false := by
    rw [← cut.black i hi]
    exact hw
  rcases hr _ hmem with ho | h3
  · exact white _ hjlt hwj ho
  · unfold legName at h3
    omega

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **After the black bigon move every ribbon is a ribbon of the state or a slot of the move**
(Lemmas 14.9 and 14.23): the
names of the written data are ribbons of the state, and the slots of the move are `2 (mod 3)`. -/
theorem tag1Write_ribbons (M : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) {d : ℕ} (bb : M.BlackBigonAt d) :
    ∀ e ∈ (T.tag1Write M hostIn legs root stem fringe d s.freshBase s.1).2.1.map Prod.fst,
      e ∈ s.1.2.1.map Prod.fst ∨ e % 3 = 2 := by
  obtain ⟨-, inB, -⟩ := blackBigon_darts T s.1 hostIn legs physical old root stem fringe W d bb
  have hd := inB d (by simp)
  have hbx := inB (M.rotBefore (M.pair (M.face d))) (by simp)
  -- the leaves of a black dart have their names among the ribbons
  have leafIn : ∀ i ∈ M.blackDarts, ∀ f ∈ fringe i,
      LeafNamesIn (fun e => e ∈ s.1.2.1.map Prod.fst ∨ e % 3 = 2) f := by
    intro i hi f hf
    have rib : ∀ x ∈ leafRibbons f, x ∈ s.1.2.1.map Prod.fst :=
      fun x hx => W.fringe_names hi x (List.mem_flatMap.mpr ⟨f, hf, hx⟩)
    have node : cornerNode (T.L.corner f.shore) (linkEnd f.leg f.links) f.hostIn f.hostOut ∈ s.1.2.2 :=
      W.nodeIn hi _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨f, hf, by simp [FringeLeaf.nodes]⟩))
    refine ⟨Or.inl (rib _ (by simp [leafRibbons])), Or.inl (rib _ (by simp [leafRibbons, head_mem_linkLegs])),
      Or.inl (W.wf.ports _ node (f.hostIn, false) (by simp [cornerNode])), Or.inl (rib _ (by simp [leafRibbons])),
      fun l hl => ⟨Or.inl (rib _ ?_), Or.inl (rib _ ?_), Or.inl (rib _ ?_)⟩⟩
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨l, hl, by simp⟩)))
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨l, hl, by simp⟩)))
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
        (mem_linkLegs_of_mem _ _ l hl)))
  have hcorner : M.cornerOf T.L hostIn d ∈ s.1.2.2 := W.nodes.symm.subset (by
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map_of_mem hd)))))
  refine T.names_tag1Write_in M hostIn legs root stem fringe d s.freshBase s.1
    (P := fun e => e ∈ s.1.2.1.map Prod.fst ∨ e % 3 = 2)
    (fun _ he => Or.inl he) (Or.inl (W.wf.ports _ hcorner (hostIn d, false) (by simp [LiveMap.cornerOf, cornerNode])))
    (Or.inl (W.names_of_black T hd).2) (Or.inl (W.names_of_black T hbx).2) (leafIn d hd)
    (leafIn (M.face d) (inB (M.face d) (by simp))) (fun o ho => ?_) (fun k _ j _ => Or.inr ?_) le_rfl le_rfl
  · have hob := inB o ho
    exact ⟨Or.inl (W.stemNames hob _ (List.mem_append_left _ (head_mem_linkLegs _ _))),
      fun l hl => Or.inl (W.stemNames hob _ (List.mem_append_left _ (mem_linkLegs_of_mem _ _ l hl)))⟩
  · have := s.freshBase_mod
    unfold sweepName
    omega

/-- **The leg name of a white dart names no ribbon after the black bigon move** (for Lemma 14.13): a white dart of
the live map after the cut is a white dart of the live map with its name; its leg name, `0 (mod 3)`, is neither a
ribbon of the state nor a slot of the move. -/
theorem tag1State_whiteLegs (M M' : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) {d : ℕ} (bb : M.BlackBigonAt d)
    (cut : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair)
    (white : ∀ i < M.count, M.black i = false → legName (M.name i) ∉ s.1.ribbonNames) :
    ∀ i < M'.count, M'.black i = false →
      legName (M'.name i) ∉ (T.tag1State M hostIn legs root stem fringe d s).1.ribbonNames :=
  cut.whiteLegs white (T.tag1Write_ribbons M s hostIn legs W bb)

end ReplayTable

end SymPlGH.Record.Direct
