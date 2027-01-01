module

public import SymPlGH.Paper.Section14RecordNodesShadedBigonItems
public import SymPlGH.Paper.Section14RecordWiringShadedPost

/-!
# The shaded bigon writes every node for consecutive items (Lemma 14.39 (b))

The program of the shaded bigon is written in stages (`Record.sbParts`, `Record.sbPipe`):

* the string of `I`: each node reads an interval of the contour of `I`, consecutive in the round of `Q_y` before the
  move (`Record.sb_strings_nodes`);
* the strings of the trees of the left side: each node reads an interval of the contour of one tree, consecutive in the
  round of `Q_y` or of `P_x`;
* the string of the trees of the left side, read through their strings: each node reads an interval of the contour of
  the trees of the left side, consecutive in the first round of the record before the juxtaposition;
* the pipeline of the merged content: duals of the nodes of items of the rounds of `Q_y` and `P_x`, of the strings of
  `I` and of the trees of the left side, and of the removed crossings, which stand in the rounds before the
  juxtaposition (`Record.sb_pipe_nodes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

theorem stretchContour_eq_flatten (fs : List (Bool × RTree)) :
    stretchContour fs = (fs.map fun f => f.2.contour).flatten := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [stretchContour, List.flatMap_cons, List.map_cons, List.flatten_cons] at ih ⊢
    rw [ih]

theorem mem_faceReading_of_flatten {f : List ℕ × List (List RItem) × ℕ} {x : RItem} (h : x ∈ f.2.1.flatten) :
    x ∈ Record.faceReading f := by
  obtain ⟨l, hl, hx⟩ := List.mem_flatten.mp h
  exact List.mem_flatten.mpr ⟨l, List.mem_reverse.mpr hl, hx⟩

theorem mem_flatten_of_dropRev {E : List (List RItem)} {k : ℕ} {x : RItem} (h : x ∈ (E.drop k).reverse.flatten) :
    x ∈ E.flatten := by
  obtain ⟨l, hl, hx⟩ := List.mem_flatten.mp h
  exact List.mem_flatten.mpr ⟨l, List.mem_of_mem_drop (List.mem_reverse.mp hl), hx⟩

theorem mem_flatten_of_getDNil {E : List (List RItem)} {i : ℕ} {x : RItem} (h : x ∈ E.getD i []) : x ∈ E.flatten := by
  by_cases hlt : i < E.length
  · rw [List.getD_eq_getElem _ _ hlt] at h
    exact List.mem_flatten.mpr ⟨_, List.getElem_mem hlt, h⟩
  · rw [List.getD_eq_default _ _ (by omega)] at h; simp at h

namespace Record

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) {r : Record} {d : ℕ}

/-- **The strings of the shaded bigon are written for consecutive items** (Lemma 14.39 (b)): the string of `I`, the
strings of the trees of the left side and their string; the node of the string of `I` reads its contour, the node of
the string of the trees of the left side reads their contour. -/
theorem sb_strings_nodes (hI : RunInv K r) (h : SBShape r d) (hFS : SBFaceShape r d)
    (hR : r.graph.R (r.graph.sbQ d) = r.graph.sbE₁ d ∧ r.graph.R (r.graph.sbP d) = r.graph.sbE₂ d)
    {F : WordProgram} (hF : (r.sbParts d).sLL.2 <+: F) :
    NodesFrom F r.program.length r.program.length (r.sbParts d).sLL.2.length
        (fun L => r.ItemsConsecutive L ∨ (r.sbPreMerge d ops).ItemsConsecutive L) ∧
      (∀ a, (r.sbParts d).sI.1 = some a → WReads F r.program.length a (stretchContour (r.sbParts d).I)) ∧
      (∀ a, (r.sbParts d).sLL.1 = some a →
        WReads F r.program.length a (stretchContour ((r.sbJI d).filter fun f => !f.1))) := by
  obtain ⟨-, -, ⟨m₁, e₁⟩, ⟨m₂, e₂⟩⟩ := Record.sb_sLL_spec hI d
  have hpI : (r.sbParts d).sI.2 <+: F := List.IsPrefix.trans ⟨m₁, e₁.symm⟩ hF
  have hpL : (r.sbParts d).sL.2 <+: F := List.IsPrefix.trans ⟨m₂, e₂.symm⟩ hF
  obtain ⟨⟨k₁, f₁⟩, -, -⟩ := Record.sb_sI_spec hI d
  obtain ⟨⟨k₂, f₂⟩, -, -⟩ := Record.sb_sL_spec hI d
  have l₁ : r.program.length ≤ (r.sbParts d).sI.2.length := by rw [f₁]; simp
  have l₂ : (r.sbParts d).sI.2.length ≤ (r.sbParts d).sL.2.length := by rw [f₂]; simp
  have l₃ : r.program.length ≤ (r.sbParts d).sL.2.length := le_trans l₁ l₂
  -- the string of `I`
  have eI : (r.sbParts d).sI = pushAll r.program (stretchContour (r.sbParts d).I) := rfl
  obtain ⟨hR₁, hW₁⟩ := pushAll_nodes (N := r.program.length) r.program le_rfl (stretchContour (r.sbParts d).I)
  rw [← eI] at hR₁ hW₁
  have hW₁' := (hW₁.of_prefix hpI le_rfl).mono (P' := fun L => r.ItemsConsecutive L ∨
    (r.sbPreMerge d ops).ItemsConsecutive L) fun L hL =>
      .inl ((sb_itemsConsecutive_I hI hFS hR.1 (List.infix_refl _)).infix hL)
  -- the strings of the trees of the left side
  have eL : (r.sbParts d).sL = leftNodes (r.sbParts d).sI.2 ((r.sbParts d).J ++ (r.sbParts d).I) := rfl
  obtain ⟨hFa, hW₂⟩ := leftNodes_nodes (F := F) (N := r.program.length) (r.sbParts d).sI.2
    ((r.sbParts d).J ++ (r.sbParts d).I) l₁ (by rw [← eL]; exact hpL)
  rw [← eL] at hFa hW₂
  have hW₂' := hW₂.mono (P' := fun L => r.ItemsConsecutive L ∨ (r.sbPreMerge d ops).ItemsConsecutive L)
    fun L ⟨f, hf, _, hL⟩ => .inl ((sb_itemsConsecutive_tree hI hFS hR hf).infix hL)
  -- their string
  obtain ⟨Rs', hFa', he⟩ := forall₂_filterMap_reads hFa
  have eLL : (r.sbParts d).sLL =
      pushAll (r.sbParts d).sL.2 (((r.sbParts d).sL.1.filterMap id).map fun p => (p, false)) := rfl
  obtain ⟨hR₃, hW₃⟩ := pushAll_nodesL (r.sbParts d).sL.2 l₃ hFa' (by rw [← eLL]; exact hF)
  rw [← eLL, he, ← stretchContour_eq_flatten] at hR₃ hW₃
  have hW₃' := hW₃.mono (P' := fun L => r.ItemsConsecutive L ∨ (r.sbPreMerge d ops).ItemsConsecutive L)
    fun L hL => .inr (sbPreMerge_itemsConsecutive_left ops hI h hFS hL)
  exact ⟨hW₁'.append (hW₂'.append hW₃'), fun a ha => (hR₁ a ha).of_prefix hpI, hR₃⟩

/-- **The pipeline of the merged content writes every dual for consecutive items** (Lemma 14.39 (b)): the duals of
the nodes of the items of the rounds of `Q_y` and `P_x` before the move, of the strings of `I` and of the trees of the
left side, and of the removed crossings, which stand in the rounds before the juxtaposition. -/
theorem sb_pipe_nodes (hI : RunInv K r) (h : SBShape r d) (hFS : SBFaceShape r d)
    (hR : r.graph.R (r.graph.sbQ d) = r.graph.sbE₁ d ∧ r.graph.R (r.graph.sbP d) = r.graph.sbE₂ d)
    (hblk : ∀ i (hi : i < (NormStep.stubs (r.sbParts d).steps).length),
      CloseBlock (NormStep.stubs (r.sbParts d).steps)[i]
        (((NormStep.stubs (r.sbParts d).steps).take i).map Prod.fst) (r.sbReading₀ d))
    (hsLL : (r.sbParts d).sLL.2 <+: (r.sbF d ops).program) :
    NodesFrom (r.sbF d ops).program r.program.length (r.sb d).program.length (r.sbF d ops).program.length
      (fun L => r.ItemsConsecutive L ∨ (r.sbPreMerge d ops).ItemsConsecutive L) := by
  obtain ⟨-, hRI, hRL⟩ := sb_strings_nodes ops hI h hFS hR hsLL
  refine ProgAdds.nodesFrom (Record.sbF_progAdds ops r d) (List.prefix_refl _) fun a ha => ?_
  have hr₁ : ∀ x ∈ (r.sbF₁ d).2.1.flatten, r.ItemsConsecutive [(x.node, true)] := fun x hx =>
    itemsConsecutive_single_of_mem (sbF₁_mem hFS) (mem_faceReading_of_flatten hx) true
  have hr₂ : ∀ x ∈ (r.sbF₂ d).2.1.flatten, r.ItemsConsecutive [(x.node, true)] := fun x hx =>
    itemsConsecutive_single_of_mem (sbF₂_mem hFS) (mem_faceReading_of_flatten hx) true
  have atom : ∀ (P : Prop), P → ∃ La, WReads (r.sbF d ops).program r.program.length a La ∧
      (P ∧ wlpDualPairs La = [(a, true)]) := fun P hP => ⟨_, .atom a, hP, by simp [wlpDualPairs]⟩
  rcases ha with ⟨it, hit, rfl⟩ | ⟨it, hit, rfl⟩ | ha | ha | ⟨it, hit, rfl⟩ | ⟨e, he, rfl⟩
  · have hm : it ∈ (r.sbF₁ d).2.1.flatten := by
      unfold Record.sbRot₁ at hit
      rcases List.mem_append.mp hit with hit | hit
      · exact mem_flatten_of_dropRev hit
      · exact mem_flatten_of_getDNil (List.mem_of_mem_take hit)
    obtain ⟨La, hLa, hP, hd⟩ := atom _ (hr₁ it hm)
    exact ⟨La, hLa, by rw [hd]; exact .inl hP⟩
  · have hm : it ∈ (r.sbF₂ d).2.1.flatten := by
      unfold Record.sbRot₂ at hit
      rcases List.mem_append.mp hit with hit | hit
      · exact mem_flatten_of_dropRev hit
      · exact mem_flatten_of_getDNil (List.mem_of_mem_take hit)
    obtain ⟨La, hLa, hP, hd⟩ := atom _ (hr₂ it hm)
    exact ⟨La, hLa, by rw [hd]; exact .inl hP⟩
  · exact ⟨_, hRL a ha, .inr (sbPreMerge_itemsConsecutive_left ops hI h hFS (List.infix_refl _)).dual⟩
  · exact ⟨_, hRI a ha, .inl (sb_itemsConsecutive_I hI hFS hR.1 (List.infix_refl _)).dual⟩
  · have hm : it ∈ (r.sbF₂ d).2.1.flatten := by
      unfold Record.sbRest₂ at hit
      exact mem_flatten_of_getDNil (List.mem_of_mem_drop hit)
    obtain ⟨La, hLa, hP, hd⟩ := atom _ (hr₂ it hm)
    exact ⟨La, hLa, by rw [hd]; exact .inl hP⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    obtain ⟨A, B, C, hABC, -, -⟩ := hblk i hi
    have hm : nearI (NormStep.stubs (r.sbParts d).steps)[i] ∈ r.sbReading₀ d := by
      rw [hABC]; simp
    obtain ⟨La, hLa, hP, hd⟩ := atom _ (sbPreMerge_itemsConsecutive_merged ops h hI hFS hm true)
    exact ⟨La, hLa, by rw [hd]; exact .inr hP⟩

end Record

/-! ## The records of the crossings and readout leaves of a state -/

theorem NState.tree_keys (σ : NState) : σ.tree.keys = σ.cross.map Prod.fst ++ σ.reads.map Prod.fst := by
  unfold NState.tree
  simp only [RTree.keys]
  rw [RForest.keys_ofTrees, List.flatMap_append]
  have hfm : ∀ {α : Type} (l : List α) (g : α → ℕ), l.flatMap (fun a => [g a]) = l.map g := by
    intro α l g; induction l <;> simp_all
  simp [List.flatMap_map, RTree.keys]
  rw [hfm, hfm]

theorem RForest.ofTrees_nodesBelow (b : ℕ) : ∀ ts : List RTree, (∀ t ∈ ts, t.NodesBelow b) →
    (RForest.ofTrees ts).NodesBelow b
  | [], _ => trivial
  | t :: ts, h => ⟨h t List.mem_cons_self, RForest.ofTrees_nodesBelow b ts fun u hu => h u (List.mem_cons_of_mem _ hu)⟩

theorem NState.tree_nodesBelow (σ : NState) {b : ℕ} (hc : ∀ c ∈ σ.cross, c.2.1 < b) (hr : ∀ c ∈ σ.reads, c.2.1 < b) :
    σ.tree.NodesBelow b := by
  unfold NState.tree
  refine RForest.ofTrees_nodesBelow b _ fun t ht => ?_
  rcases List.mem_append.mp ht with ht | ht
  · obtain ⟨c, hc', rfl⟩ := List.mem_map.mp ht
    exact ⟨hc c hc', trivial⟩
  · obtain ⟨c, hc', rfl⟩ := List.mem_map.mp ht
    exact hr c hc'

/-- **The record of the crossings and readout leaves of a state places its letters**, when their keys are distinct
and their nodes lie on its program. -/
theorem Record.withState_occLetters {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} (R : Record)
    (σ : NState) (L : List (List ℕ × List (List RItem) × ℕ))
    (hnd : (σ.cross.map Prod.fst ++ σ.reads.map Prod.fst).Nodup) (hc : ∀ c ∈ σ.cross, c.2.1 < R.program.length)
    (hr : ∀ c ∈ σ.reads, c.2.1 < R.program.length) : Record.OccLetters Cat K (R.withState σ L) := by
  have e : (R.withState σ L).rtrees = [σ.tree] := by
    simp [Record.withState, Record.rtrees]
  refine Record.occLetters_of (by rw [e]; simpa [NState.tree_keys] using hnd) fun t ht => ?_
  rw [Record.withState_trees] at ht
  simp only [List.mem_singleton] at ht
  subst ht
  exact NState.tree_nodesBelow σ hc hr

end SymPlGH.Paper.Section14Record
