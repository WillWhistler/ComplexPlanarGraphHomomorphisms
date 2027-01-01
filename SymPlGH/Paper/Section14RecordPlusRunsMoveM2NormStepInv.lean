module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2NormMerge
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivStub
public import SymPlGH.Paper.Section14RecordPlusRunsMoveProgramPrefix
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormRecInv
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2Covered
public import SymPlGH.Paper.Section14RecordMoveM2InvRunKeysNodup
public import SymPlGH.Paper.Section14RecordMoveM2RunStageGeometry

/-!
# What the steps of the normal form keep after the contraction (Lemma 14.8, Lemma 14.23)

The steps of the normal form after the contraction run on the record before the normal form (`m2Subdiv`) with the
crossings and readout leaves of its trees, the program with the string of the pieces and the fresh key `2B + 1`
(`Record.m2NormState`). That state keeps what the steps need (`m2Norm_stepInv`). The program after all steps
extends the one of the state and refers backwards. The keys of the trees are distinct (`m2Subdiv_keysNodup`). The
crossings, readout leaves and items lie below the fresh key, their nodes on the program of the state. The nodes
written later occur nowhere, since the record over the program of the state grows to the record before the normal
form (`Record.ExtOK`): it is typed and covered over that prefix of its program.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

/-! ## The trees before the normal form -/

section Trees

variable {v rs : Record} {d : ℕ}

/-- **The trees before the normal form**: the merged tree, a tree of the record, or a leg that ends nowhere. -/
theorem m2Subdiv_trees_cases (hs : m2Subdiv v d = some rs) :
    ∀ t ∈ rs.trees, t = v.m2Mg d ∨ t ∈ v.trees ∨ t = .equality .nil := by
  intro t ht
  rw [trees_eq_rtrees] at ht
  simp only [Record.rtrees, List.mem_append, List.mem_map, List.mem_flatMap] at ht
  rcases ht with ⟨w, hw, hwt⟩ | ⟨s, hs', u, hu, hut⟩
  · rw [m2Subdiv_vertexTrees hs] at hw
    simp only [List.mem_cons, List.mem_map] at hw
    rcases hw with hw | ⟨w', hw', hwv⟩
    · left; rw [← hwt, hw]; rfl
    · right; left
      rw [← hwt, ← hwv]
      simp only [Record.trees, List.mem_append, List.mem_map]
      exact Or.inl ⟨w', List.mem_of_mem_filter hw', rfl⟩
  · rw [m2Subdiv_stretches hs] at hs'
    simp only [List.mem_map] at hs'
    obtain ⟨i, -, his⟩ := hs'
    rw [← his] at hu
    simp only [List.mem_append] at hu
    rw [← hut]
    rcases hu with hu | hu
    · exact Or.inr (Or.inl (stretchOf_trees i u hu))
    · split at hu
      · rcases m2Fz_trees u hu with h' | h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr h')
      · simp at hu

/-- **The keys before the normal form**: of the merged tree, of the other vertex trees, of the stretches. -/
theorem m2Subdiv_keys (hs : m2Subdiv v d = some rs) :
    rs.rtrees.flatMap RTree.keys = (v.m2Mg d).keys ++ ((v.m2Rest d).flatMap fun w => w.2.keys) ++
      ((List.range v.graph.count).filter fun i => v.graph.m2Keep (v.m2z d) i && v.graph.shadedAt i).flatMap fun i =>
        kf (v.stretchOf i ++ if i = v.graph.R (v.m2Ra d) then v.m2Fz d else []) := by
  unfold Record.rtrees
  rw [m2Subdiv_vertexTrees hs, m2Subdiv_stretches hs]
  simp [List.flatMap_map, List.flatMap_assoc, kf, Record.m2Rest, Record.m2Mg, List.map_map, Function.comp_def,
    List.flatMap_append, List.append_assoc]

/-- The keys of the merged tree do not depend on the node of the string of the pieces. -/
theorem m2Merge_keys_node (ps : List (ℕ × Bool)) (K₀ Y Y' : ℕ) (tx tx' : RTree) :
    (m2Merge ps K₀ Y tx tx').keys = (m2Merge ps K₀ Y' tx tx').keys := by
  unfold m2Merge
  split <;> simp [m2Raw, RTree.keys, RForest.keys]

theorem M2SameShape.m2Rest {r : Record} (h : M2SameShape r v) : v.m2Rest d = r.m2Rest d := by
  unfold Record.m2Rest
  rw [h.vertexTrees, h.atVertex, h.graph, h.m2z]

theorem M2SameShape.m2Mg_keys {r : Record} (h : M2SameShape r v) : (v.m2Mg d).keys = (r.m2Mg d).keys := by
  unfold Record.m2Mg
  rw [h.m2Fz, h.keyBound, h.m2Tx, h.m2Tx']
  exact m2Merge_keys_node _ _ _ _ _ _

end Trees

/-! ## The view of the rotated record -/

section View

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) {r : Record} {d : ℕ}

/-- **The expressions of the view lie below its program.** -/
theorem m2RotView_exprsBelow (hI : RunInv K r) :
    ∀ e ∈ (r.m2RotView ops d).exprs, e.NodesBelow (r.m2RotView ops d).program.length := by
  cases hw : r.m2Wrap d
  · rw [m2RotView_of_not ops hw]; exact hI.exprsBelow
  · rw [m2RotView_of_wrap ops hw]
    have hitems_lt : ∀ x ∈ r.m2RotItems d, x.1 < r.program.length := by
      intro x hx
      rw [m2RotItems_eq, List.mem_map] at hx
      obtain ⟨it, hit, rfl⟩ := hx
      have hm := m2White_mem hw
      have hit' : it ∈ r.allItems := by
        have : it ∈ Record.faceReading (r.m2White d) := by rw [m2White_reading]; exact List.mem_append_left _ hit
        unfold Record.faceReading at this
        exact List.mem_flatMap.mpr ⟨_, hm, (List.reverse_perm _).flatten.subset this⟩
      obtain ⟨t, ht, hit''⟩ := List.mem_flatMap.mp (hI.itemsOfTrees it hit')
      exact RTree.node_lt_of_ritems_m2r t (hI.treesBelow t ht) it hit''
    obtain ⟨-, ⟨more, hmore⟩, hp, -⟩ := m2RotDual_spec (d := d) hI.backward (m2RotItems_ne hw) hitems_lt
    show ∀ e ∈ (m2RotStage ops r d).exprs, e.NodesBelow (m2RotStage ops r d).program.length
    unfold m2RotStage
    simp only [hw, ↓reduceIte, rotFace_program]
    have hlen : r.program.length ≤ (r.m2RotDual d).2.length := by rw [hmore, List.length_append]; omega
    intro e he
    unfold Record.rotFace at he
    split at he
    · exact ENode.nodesBelow_le hlen e (hI.exprsBelow e he)
    · next fm _ =>
      simp only [Record.setForm_exprs, Record.setContent_exprs, Record.pushExprs_exprs, List.mem_append] at he
      rcases he with he | he
      · exact ENode.nodesBelow_le hlen e (hI.exprsBelow e he)
      · exact rotateNodes_below ops _ fm hp e he

/-- **The pieces of the moved interval lie on the program of the view.** -/
theorem m2RotView_pieces (hI : RunInv K r) :
    ∀ x ∈ intervalPieces ((r.m2RotView ops d).m2Fz d), x.1 < (r.m2RotView ops d).program.length := by
  have hsh := m2RotView_sameShape ops r d
  obtain ⟨more, hm⟩ := hsh.program
  intro x hx
  rw [hsh.m2Fz] at hx
  have := m2Pieces_below hI.toCore x hx
  rw [hm, List.length_append]; omega

/-- **The program written for the pieces** on the program of the view. -/
theorem m2RotView_wy (hI : RunInv K r) :
    (∃ more, ((r.m2RotView ops d).m2Wy d).1 = (r.m2RotView ops d).program ++ more) ∧
      Backward ((r.m2RotView ops d).m2Wy d).1 ∧
      (intervalPieces ((r.m2RotView ops d).m2Fz d) ≠ [] →
        ((r.m2RotView ops d).m2Wy d).2 < ((r.m2RotView ops d).m2Wy d).1.length) := by
  have hB := m2RotView_backward ops hI (d := d)
  unfold Record.m2Wy m2Write
  split
  · exact ⟨⟨[], by simp⟩, hB, fun h => absurd ‹_› h⟩
  · rename_i hne
    obtain ⟨h₁, h₂, h₃, -, -⟩ := writePieces_spec hB _ hne (m2RotView_pieces ops hI)
    exact ⟨h₁, h₂, fun _ => h₃⟩

end View

/-! ## The state keeps what the steps need -/

section Main

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {Kt : OpenKit} {K : RecordKit} {letters : List ℕ}
  {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {bank : Bool → ℕ → Prop}
  {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen) {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {st : OState Dt} {r : Record} {nm : Naming} {d : ℕ}

/-- **The keys of the trees before the normal form are distinct.** -/
theorem m2Subdiv_keysNodup (facts : M2Facts Kt K letters decs PM r nm d st) {rs : Record}
    (hs : m2Subdiv (r.m2RotView ops d) d = some rs) : (rs.rtrees.flatMap RTree.keys).Nodup := by
  obtain ⟨-, hu, -, hI, -, -, ⟨R⟩⟩ := facts
  have hC := hI.toCore
  have hsh := m2RotView_sameShape ops r d
  obtain ⟨-, -, -, hz, hdist, hxx, hrest, hbc, -⟩ := R.geometry hu
  rw [m2Subdiv_keys hs, hsh.m2Mg_keys, hsh.m2Rest, hsh.graph, hsh.m2z, hsh.stretchOf, hsh.m2Ra, hsh.m2Fz,
    List.append_assoc]
  obtain ⟨n₁, n₂⟩ := m2Mg_keys (d := d) hC hxx
  have hold := hC.keysNodup
  refine List.nodup_append.mpr ⟨n₁, ?_, fun a ha b hb e => ?_⟩
  · refine List.nodup_iff_count_le_one.mpr fun κ => ?_
    have := m2_others_count hC hz hrest hbc κ
    have := List.nodup_iff_count_le_one.mp hold κ
    omega
  · subst e
    obtain ⟨l1, n1, n2⟩ := m2_others_apart hC hdist hrest hb
    rcases n₂ a ha with h | ⟨hx | hx, -⟩ | ⟨h, -⟩
    · omega
    · exact n1 hx
    · exact n2 hx
    · omega

/-- The items of an entry before the normal form: re-labelled old items, moved items, or sides of `K₀`. -/
theorem mem_m2SubdivE {v : Record} {f : List ℕ × List (List RItem) × ℕ} {i : ℕ} {it : RItem}
    (h : it ∈ v.m2SubdivE d f i) :
    (∃ j, it ∈ v.m2Old d f j) ∨ it ∈ intervalItems (v.m2Fz d) ∨ it.key = 2 * v.keyBound := by
  unfold Record.m2SubdivE at h
  split at h
  · unfold m2EntryBare at h
    dsimp only at h
    have hb : ∀ {x}, x ∈ (if i = v.graph.L (v.graph.R (v.m2z d)) then v.m2Old d f (v.graph.L (v.graph.R (v.m2z d))) ++
        (v.m2Old d f (v.graph.R (v.graph.L (v.m2z d)))).drop (v.stretchItems (v.graph.L (v.m2z d))).length
        else v.m2Old d f i) → ∃ j, x ∈ v.m2Old d f j := by
      intro x hx
      split at hx
      · rcases List.mem_append.mp hx with hx | hx
        · exact ⟨_, hx⟩
        · exact ⟨_, List.mem_of_mem_drop hx⟩
      · exact ⟨_, hx⟩
    split at h
    · simp only [List.mem_append] at h
      rcases h with (h | h) | h
      · exact Or.inl (hb (List.mem_of_mem_take h))
      · exact Or.inr (Or.inl h)
      · exact Or.inl (hb (List.mem_of_mem_drop h))
    · exact Or.inl (hb h)
  · rcases mem_m2Entry h with h | ⟨-, h | h⟩ | ⟨-, h | h⟩
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr (Or.inr (by rw [h]))
    · exact Or.inl ⟨_, List.mem_of_mem_drop h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (by rw [h]))

/-- **The items before the normal form have keys below the fresh key `2B + 1`.** -/
theorem m2Subdiv_itemsLt {v rs : Record} (hs : m2Subdiv v d = some rs) :
    ∀ f ∈ rs.faces, ∀ its ∈ f.2.1, ∀ it ∈ its, it.key < 2 * v.keyBound + 1 := by
  intro f hf its hits it hit
  rw [m2Subdiv_faces hs] at hf
  obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.mp hf
  simp only [Record.m2SubdivFace, List.mem_map] at hits
  obtain ⟨i, -, rfl⟩ := hits
  rcases mem_m2SubdivE hit with ⟨j, hj⟩ | h | h
  · unfold Record.m2Old at hj
    obtain ⟨it₀, hit₀, rfl⟩ := List.mem_map.mp hj
    have hlt : it₀.key < v.keyBound := by
      unfold faceItems at hit₀
      rw [List.getD_eq_getElem?_getD] at hit₀
      cases hg : f₀.2.1[f₀.1.idxOf j]? with
      | none => rw [hg] at hit₀; simp at hit₀
      | some l =>
        rw [hg, Option.getD_some] at hit₀
        exact itemKey_lt_keyBound hf₀ (List.mem_of_getElem? hg) hit₀
    unfold relabel
    split
    · show v.keyBound + it₀.key < _; omega
    · omega
  · have hκ := intervalItems_key h
    obtain ⟨g, hg, hκg⟩ := List.mem_flatMap.mp hκ
    have := m2IK_lt (moved_keys hg _ hκg)
    omega
  · omega

/-- **What the steps of the normal form keep, at the start of the steps after the contraction** (Lemma 14.8,
Lemma 14.23): on the record before the normal form with the crossings and readout leaves of its trees, the program
with the string of the pieces and the fresh key `2B + 1`. -/
theorem m2Norm_stepInv (facts : M2Facts Kt K letters decs PM r nm d st) (hF : Cat.FlatCat) (hCat : Cat.FlatRename)
    (hNew : Cat.FlatNew) (hK : K.DetachedLocal) {rs r₁ : Record} (hs : m2Subdiv (r.m2RotView ops d) d = some rs)
    (h₁ : m2Core (r.m2RotView ops d) d = some r₁) (hP : PlusInv Cat K rs) (hC₁ : RunInvCore K r₁) :
    Record.StepInv Cat K rs (Record.m2NormState (r.m2RotView ops d) rs d) rs.faces := by
  have hI : RunInv K r := facts.2.2.2.1
  have hC := hI.toCore
  obtain ⟨-, hu, -, -, -, -, ⟨R⟩⟩ := id facts
  obtain ⟨-, hx, hx', -⟩ := R.geometry hu
  have hsh : M2SameShape r (r.m2RotView ops d) := m2RotView_sameShape ops r d
  obtain ⟨mV, hmV⟩ := hsh.program
  obtain ⟨⟨mW, hmW⟩, hBW, hY⟩ := m2RotView_wy ops hI (d := d)
  have hBV : Backward (r.m2RotView ops d).program := m2RotView_backward ops hI
  set V := r.m2RotView ops d with hV
  -- the program after all steps
  obtain ⟨more, hmore⟩ := RTree.norm_grow (V.m2Mg d) ((V.m2Wy d).1, 2 * V.keyBound + 1)
  have hpre : rs.program = (V.m2Wy d).1 ++ more := by rw [m2Subdiv_program hs]; exact hmore
  obtain ⟨-, -, hp₁, he₁, -⟩ := m2Subdiv_fields hs h₁
  have hRB : Backward rs.program := hp₁ ▸ hC₁.backward
  -- lengths
  have hl₁ : r.program.length ≤ V.program.length := by rw [hmV, List.length_append]; omega
  have hl₂ : V.program.length ≤ (V.m2Wy d).1.length := by rw [hmW, List.length_append]; omega
  have hkb : V.keyBound = r.keyBound := hsh.keyBound
  -- the trees: keys below the fresh key, nodes on the program of the state
  have htree : ∀ t ∈ rs.trees, (∀ κ ∈ t.keys, κ < 2 * V.keyBound + 1) ∧ t.NodesBelow (V.m2Wy d).1.length := by
    intro t ht
    rcases m2Subdiv_trees_cases hs t ht with rfl | ht | rfl
    · refine ⟨fun κ hκ => ?_, ?_⟩
      · rw [hsh.m2Mg_keys] at hκ
        have := (m2Merge_facts hC hx hx').2.1 κ hκ
        omega
      · obtain ⟨b₁, -, -⟩ := rerootAt_facts (r := r) (ws := r.program) r.keyBound (r.m2Ra d)
          (hC.treesBelow _ (treeAt_trees hx)) (hC.fit _ (treeAt_trees hx))
        obtain ⟨b₂, -, -⟩ := rerootAt_facts (r := r) (ws := r.program) r.keyBound (r.graph.R (r.graph.L (r.m2z d)))
          (hC.treesBelow _ (treeAt_trees hx')) (hC.fit _ (treeAt_trees hx'))
        have b₁' : (V.m2Tx d).NodesBelow (V.m2Wy d).1.length := by
          rw [hsh.m2Tx]; exact RTree.nodesBelow_le (by omega) _ b₁
        have b₂' : (V.m2Tx' d).NodesBelow (V.m2Wy d).1.length := by
          rw [hsh.m2Tx']; exact RTree.nodesBelow_le (by omega) _ b₂
        unfold Record.m2Mg m2Merge
        split
        · exact ⟨b₁', b₂', trivial⟩
        · rename_i hne
          exact ⟨⟨hY hne, b₁'⟩, b₂', trivial⟩
    · rw [hsh.trees] at ht
      refine ⟨fun κ hκ => ?_, RTree.nodesBelow_le (by omega) _ (hC.treesBelow t ht)⟩
      have := lt_keyBound_d r ht hκ
      omega
    · exact ⟨fun κ hκ => by simp [RTree.keys, RForest.keys] at hκ, trivial⟩
  have hcl : ∀ c ∈ rs.trees.flatMap RTree.crossT, c.1 < 2 * V.keyBound + 1 ∧ c.2.1 < (V.m2Wy d).1.length := by
    intro c hc
    obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hc
    obtain ⟨hk, hb⟩ := htree t ht
    exact ⟨hk _ (RTree.crossT_keys t c hct),
      RTree.crossKN_below t hb (c.1, c.2.1) (by rw [← RTree.crossT_kn]; exact List.mem_map_of_mem hct)⟩
  have hrl : ∀ c ∈ rs.trees.flatMap RTree.readoutsKND, c.1 < 2 * V.keyBound + 1 ∧ c.2.1 < (V.m2Wy d).1.length := by
    intro c hc
    obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hc
    obtain ⟨hk, hb⟩ := htree t ht
    exact ⟨hk _ (RTree.readouts_keys t c hct), RTree.readKND_below t hb c hct⟩
  -- the expressions lie on the program of the state
  have hbelow : ∀ e ∈ rs.exprs, e.NodesBelow (V.m2Wy d).1.length := by
    intro e he
    rw [m2Subdiv_exprs hs, List.mem_append, List.mem_append] at he
    rcases he with (he | he) | he
    · exact ENode.nodesBelow_le hl₂ e (m2RotView_exprsBelow ops hI e he)
    · obtain ⟨p, hp, a', i', rfl⟩ := mem_cupChain_pieces _ _ _ _ _ e he
      exact pieceNodes_lt hBV _ (m2RotView_pieces ops hI) p hp
    · obtain ⟨p, hp, a', i', rfl⟩ := mem_cupChain_pieces _ _ _ _ _ e he
      exact pieceNodes_lt hBV _ (m2RotView_pieces ops hI) p hp
  -- the record over the program of the state grows to the record before the normal form
  set R₀ : Record := { rs with vertexTrees := [], stretches := [], faces := [] } with hR₀
  set Y₀ : Record := { R₀ with program := (V.m2Wy d).1 } with hY₀
  have hext : Cat.ProgExt (V.m2Wy d).1 rs.program := by
    rw [hpre]; exact ⟨hCat _ more hBW, ⟨more, rfl⟩, hBW⟩
  have hginv : Record.GrowInv K Y₀ :=
    { backward := hBW
      typed := wellTyped_of_prefix K hK (X := r₁) (Y := Y₀) (more := more) (hp₁.trans hpre) he₁ hBW hbelow
        hC₁.typed
      exprsBelow := hbelow
      exprBackward := by
        show ∀ (i : ℕ) (h : i < rs.exprs.length), ∀ c ∈ (rs.exprs[i]).refs, c < i
        rw [← he₁]; exact hC₁.exprBackward
      treesBelow := fun t ht => by simp [Record.trees, Y₀, R₀] at ht
      itemsOfTrees := fun it hit => by simp [Record.allItems, Y₀, R₀] at hit
      contentItems := fun f hf => by simp [Y₀, R₀] at hf }
  have hcov : Record.Covered Cat K Y₀ := fun e he =>
    PlusCatalogue.nodeCovered_prefix Cat hext K hK e (hbelow e he) (hP.covered e he)
  have E : Record.ExtOK Cat K Y₀ R₀ := ⟨hCat, hNew, hK, hginv, hcov, ⟨⟨more, hpre⟩, rfl, rfl, rfl, rfl, rfl⟩⟩
  refine
    { pre := ⟨more, hpre⟩
      backward := hRB
      keysNd := (keys_perm_flat rs.trees).nodup_iff.mp (m2Subdiv_keysNodup ops facts hs)
      crossLt := hcl
      readLt := hrl
      itemsLt := m2Subdiv_itemsLt hs
      absentNew := E.absent_withState hF hRB (fun c h => (hcl c h).2) (fun c h => (hrl c h).2) (le_refl _) }

end Main

end SymPlGH.Paper.Section14Record
