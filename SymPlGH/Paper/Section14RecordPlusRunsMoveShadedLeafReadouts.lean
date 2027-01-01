module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeaf
public import SymPlGH.Paper.Section14RecordMoveShadedLeafExtends
public import SymPlGH.Paper.Section14RecordMoveShadedTreesReadout
public import SymPlGH.Paper.Section14RecordMoveShadedLeafFields

/-!
# The shaded doubled leaf keeps the readout leaves split (Lemma 14.23, Lemma 14.40)

The readout leaves of the trees of the ends of the bigon before their normal forms are readout leaves of the trees of
the record (`Record.slTx_readouts_mem`, `Record.slTy_readouts_mem`); the normal forms keep them split
(`RTree.readoutsSplit_norm`), so the tree of the hub after the move has split readout leaves
(`Record.slHubTree_readoutsSplit`). The other trees after the move are trees of the record, over a grown program; in
the final digon no tree is left (`sl_moveSpecReadouts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## The readout leaves of the trees of the ends before their normal forms -/

mutual
theorem RTree.readoutLeaves_sbSubstCorner_sub_slr (k : ℕ) (s : RTree) : ∀ (t : RTree),
    ∀ o ∈ (RTree.sbSubstCorner k s t).readoutLeaves, o ∈ t.readoutLeaves ∨ o ∈ s.readoutLeaves
  | .equality cs, o, h => RForest.readoutLeaves_sbSubstCorner_sub_slr k s cs o h
  | .crossing _ _ _ t, o, h => RTree.readoutLeaves_sbSubstCorner_sub_slr k s t o h
  | .readout _ _ _ _, o, h => .inl h
  | .corner c, o, h => by
    simp only [RTree.sbSubstCorner] at h
    split at h
    · exact .inr h
    · simp [RTree.readoutLeaves] at h

theorem RForest.readoutLeaves_sbSubstCorner_sub_slr (k : ℕ) (s : RTree) : ∀ (cs : RForest),
    ∀ o ∈ (cs.sbSubstCorner k s).readoutLeaves, o ∈ cs.readoutLeaves ∨ o ∈ s.readoutLeaves
  | .nil, o, h => by simp [RForest.sbSubstCorner, RForest.readoutLeaves] at h
  | .cons t rest, o, h => by
    simp only [RForest.sbSubstCorner, RForest.readoutLeaves, List.mem_append] at h ⊢
    rcases h with h | h
    · rcases RTree.readoutLeaves_sbSubstCorner_sub_slr k s t o h with h | h
      · exact .inl (.inl h)
      · exact .inr h
    · rcases RForest.readoutLeaves_sbSubstCorner_sub_slr k s rest o h with h | h
      · exact .inl (.inr h)
      · exact .inr h
end

theorem readoutLeaves_ofListS_slr : ∀ ts : List RTree, (RForest.ofListS ts).readoutLeaves = ts.flatMap RTree.readoutLeaves
  | [] => rfl
  | t :: ts => by simp [RForest.ofListS, RForest.readoutLeaves, readoutLeaves_ofListS_slr ts]

/-- The readout leaves of the graft at `P_x` are those of the hanging trees of the left side. -/
theorem readoutLeaves_xgR_sub_slr (key : ℕ) (p : Option ℕ) (fs : List (Bool × RTree)) :
    ∀ o ∈ (xgR key p fs).readoutLeaves, ∃ f ∈ fs, f.1 = false ∧ o ∈ f.2.readoutLeaves := by
  intro o ho
  have h : o ∈ (RForest.ofListS ((fs.filter fun f => !f.1).map Prod.snd)).readoutLeaves := by
    cases p <;> simpa [xgR, RTree.readoutLeaves] using ho
  rw [readoutLeaves_ofListS_slr] at h
  obtain ⟨t, ht, hot⟩ := List.mem_flatMap.mp h
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ht
  obtain ⟨hf₁, hf₂⟩ := List.mem_filter.mp hf
  exact ⟨f, hf₁, by simpa using hf₂, hot⟩

/-- The readout leaves of the graft at `Q_y` are those of the hanging trees of the right side. -/
theorem readoutLeaves_ygR_sub_slr : ∀ (fs : List (Bool × RTree)) (keys : List ℕ) (nodes : List (Option ℕ)),
    ∀ o ∈ (ygR fs keys nodes).readoutLeaves, ∃ f ∈ fs, f.1 = true ∧ o ∈ f.2.readoutLeaves
  | [], _, _, o, ho => by simp [ygR, RTree.readoutLeaves, RForest.readoutLeaves] at ho
  | f :: fs, keys, nodes, o, ho => by
    unfold ygR at ho
    split at ho
    · rename_i hf
      simp only [RTree.readoutLeaves, RForest.readoutLeaves, List.append_nil, List.mem_append] at ho
      rcases ho with ho | ho
      · exact ⟨f, List.mem_cons_self, hf, ho⟩
      · obtain ⟨g, hg, h₁, h₂⟩ := readoutLeaves_ygR_sub_slr fs keys nodes o ho
        exact ⟨g, List.mem_cons_of_mem _ hg, h₁, h₂⟩
    · split at ho
      · obtain ⟨g, hg, h₁, h₂⟩ := readoutLeaves_ygR_sub_slr fs keys.tail nodes.tail o ho
        exact ⟨g, List.mem_cons_of_mem _ hg, h₁, h₂⟩
      · obtain ⟨g, hg, h₁, h₂⟩ := readoutLeaves_ygR_sub_slr fs keys.tail nodes.tail o ho
        exact ⟨g, List.mem_cons_of_mem _ hg, h₁, h₂⟩

theorem readoutLeaves_sbRerootAt_sub_slr (c : DartCode) (b : ℕ) (v : ℕ × RTree) (r' : ℕ) :
    ∀ o ∈ (sbRerootAt c b v r').1.2.readoutLeaves, o ∈ v.2.readoutLeaves := by
  intro o ho
  unfold sbRerootAt at ho
  split at ho
  · exact ho
  · rcases RTree.readoutLeaves_rerootIn_sub _ _ v.2 _ o ho with h | h
    · exact h
    · simp [RTree.readoutLeaves] at h

/-- **The readout leaves of the tree of `x` before its normal form**: those of the old tree of `x` and of the hanging
trees of the left side. -/
theorem Record.slTx_readouts_slr (r : Record) (d : ℕ) : ∀ o ∈ (r.slTx d).readoutLeaves,
    o ∈ (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2.readoutLeaves ∨
      ∃ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, f.1 = false ∧ o ∈ f.2.readoutLeaves := by
  intro o ho
  have hv := readoutLeaves_sbRerootAt_sub_slr r.graph r.sbKeyBound
    (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)) (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d)))
  have hg := readoutLeaves_xgR_sub_slr (2 * r.sbKeyBound) (r.sbParts d).sI.1 ((r.sbParts d).J ++ (r.sbParts d).I)
  unfold Record.slTx at ho
  split at ho
  · simp only [closedWith, RTree.readoutLeaves, RForest.readoutLeaves, List.append_nil, List.mem_append] at ho
    rcases ho with ho | ho
    · exact .inl (hv o ho)
    · exact .inr (hg o ho)
  · rcases RTree.readoutLeaves_sbSubstCorner_sub_slr _ _ _ o ho with ho | ho
    · exact .inl (hv o ho)
    · exact .inr (hg o ho)

/-- **The readout leaves of the tree of `y` before its normal form**: those of the old tree of `y` and of the hanging
trees of the right side. -/
theorem Record.slTy_readouts_slr (r : Record) (d : ℕ) : ∀ o ∈ (r.slTy d).readoutLeaves,
    o ∈ (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2.readoutLeaves ∨
      ∃ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, f.1 = true ∧ o ∈ f.2.readoutLeaves := by
  intro o ho
  have hv := readoutLeaves_sbRerootAt_sub_slr r.graph r.sbKeyBound
    (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)) (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d)))
  have hg := readoutLeaves_ygR_sub_slr ((r.sbParts d).J ++ (r.sbParts d).I)
    ((List.range (r.sbParts d).sL.1.length).map fun i => 2 * r.sbKeyBound + 1 + i) (r.sbParts d).sL.1
  unfold Record.slTy at ho
  split at ho
  · simp only [closedWith, RTree.readoutLeaves, RForest.readoutLeaves, List.append_nil, List.mem_append] at ho
    rcases ho with ho | ho
    · exact .inl (hv o ho)
    · exact .inr (hg o ho)
  · rcases RTree.readoutLeaves_sbSubstCorner_sub_slr _ _ _ o ho with ho | ho
    · exact .inl (hv o ho)
    · exact .inr (hg o ho)

theorem lookup_mem_rs {α β : Type} [BEq α] [LawfulBEq α] : ∀ (l : List (α × β)) (a : α) (b : β),
    l.lookup a = some b → (a, b) ∈ l
  | [], _, _, h => by simp at h
  | (a', b') :: l, a, b, h => by
    by_cases e : a = a'
    · subst e; simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h; subst h; exact List.mem_cons_self
    · have : (a == a') = false := by simpa using e
      simp only [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (lookup_mem_rs l a b h)

theorem vertex_mem_trees_sl (r : Record) {w : ℕ × RTree} (hw : w ∈ r.vertexTrees) : w.2 ∈ r.trees :=
  List.mem_append_left _ (List.mem_map_of_mem hw)

theorem getD_mem_vertexTrees_sl {r : Record} {i : ℕ} (hi : i < r.vertexTrees.length) :
    r.vertexTrees.getD i (0, .equality .nil) ∈ r.vertexTrees := by
  rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi

/-- A hanging tree of a stretch is a tree of the record. -/
theorem Record.mem_trees_of_stretch_sl (r : Record) {e : ℕ} {f : Bool × RTree}
    (hf : f ∈ (r.stretches.lookup e).getD []) : f.2 ∈ r.trees := by
  cases hl : r.stretches.lookup e with
  | none => rw [hl] at hf; simp at hf
  | some l =>
    rw [hl] at hf
    have hm := lookup_mem_rs r.stretches e l hl
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨(e, l), hm, List.mem_map_of_mem hf⟩)

theorem Record.vertex_getD_readouts {r : Record} {i : ℕ} {o : ℕ × ℕ × ℕ × ℕ}
    (ho : o ∈ (r.vertexTrees.getD i (0, .equality .nil)).2.readoutLeaves) : ∃ u ∈ r.trees, o ∈ u.readoutLeaves := by
  by_cases hi : i < r.vertexTrees.length
  · exact ⟨_, vertex_mem_trees_sl r (getD_mem_vertexTrees_sl hi), ho⟩
  · rw [List.getD_eq_default _ _ (by omega)] at ho
    simp [RTree.readoutLeaves, RForest.readoutLeaves] at ho

theorem Record.sb_JI_trees (r : Record) (d : ℕ) {f : Bool × RTree} (hf : f ∈ (r.sbParts d).J ++ (r.sbParts d).I) :
    f.2 ∈ r.trees := by
  rcases List.mem_append.mp hf with hf | hf
  · exact r.mem_trees_of_stretch_sl (e := r.graph.sbE₂ d) hf
  · exact r.mem_trees_of_stretch_sl (e := r.graph.sbE₁ d) hf

/-- **The readout leaves of the tree of the end `x` before its normal form are readout leaves of the trees of the
record.** -/
theorem Record.slTx_readouts_mem (r : Record) (d : ℕ) :
    ∀ o ∈ (r.slTx d).readoutLeaves, ∃ u ∈ r.trees, o ∈ u.readoutLeaves := by
  intro o ho
  rcases r.slTx_readouts_slr d o ho with h | ⟨f, hf, -, ho'⟩
  · exact Record.vertex_getD_readouts h
  · exact ⟨f.2, r.sb_JI_trees d hf, ho'⟩

/-- **The readout leaves of the tree of the end `y` before its normal form are readout leaves of the trees of the
record.** -/
theorem Record.slTy_readouts_mem (r : Record) (d : ℕ) :
    ∀ o ∈ (r.slTy d).readoutLeaves, ∃ u ∈ r.trees, o ∈ u.readoutLeaves := by
  intro o ho
  rcases r.slTy_readouts_slr d o ho with h | ⟨f, hf, -, ho'⟩
  · exact Record.vertex_getD_readouts h
  · exact ⟨f.2, r.sb_JI_trees d hf, ho'⟩

section Hub

variable {K : RecordKit} {r : Record} (hI : RunInv K r) (hR : r.ReadoutsSplit) (d : ℕ)
include hI hR

/-- The normal form at `x` has split readout leaves over its program. -/
theorem Record.sl_nx_readoutsSplit : (r.slParts d).nx.1.ReadoutsSplit (r.slParts d).nx.2.1.1 := by
  obtain ⟨⟨m, hm⟩, -, -, -⟩ := Record.sb_sLL_spec hI d
  have hx := Record.sl_pre_x hI d
  rw [Record.slParts_nx]
  refine RTree.readoutsSplit_norm _ _ hx.1 ?_
  show (r.slTx d).ReadoutsSplit (r.sbParts d).sLL.2
  rw [hm]
  exact RTree.readoutsSplit_of_sub (T := r.trees) (fun u hu => RTree.readoutsSplit_append m (hR u hu))
    (r.slTx_readouts_mem d)

/-- The normal form at `y` has split readout leaves over its program. -/
theorem Record.sl_ny_readoutsSplit : (r.slParts d).ny.1.ReadoutsSplit (r.slParts d).ny.2.1.1 := by
  obtain ⟨⟨m, hm⟩, -, -, -⟩ := Record.sb_sLL_spec hI d
  obtain ⟨m', hm'⟩ := (Record.sl_norm_x hI d shadedKit₀ false).grow
  have hy := Record.sl_pre_y hI d
  rw [Record.slParts_ny]
  refine RTree.readoutsSplit_norm _ _ hy.1 ?_
  show (r.slTy d).ReadoutsSplit (r.slParts d).nx.2.1.1
  rw [hm', hm, List.append_assoc]
  exact RTree.readoutsSplit_of_sub (T := r.trees) (fun u hu => RTree.readoutsSplit_append (m ++ m') (hR u hu))
    (r.slTy_readouts_mem d)

/-- **The tree of the hub after the move has split readout leaves**, over every program extending the program of
the normal forms. -/
theorem Record.slHubTree_readoutsSplit {ws : WordProgram} (hws : ∃ more, ws = r.slProgram d ++ more) :
    (r.slHubTree d).ReadoutsSplit ws := by
  obtain ⟨more, rfl⟩ := hws
  obtain ⟨m, hm⟩ := (Record.sl_norm_y hI d shadedKit₀ false).grow
  have hy : r.slProgram d = (r.slParts d).ny.2.1.1 := rfl
  unfold Record.slHubTree
  split
  · rw [hy, hm, List.append_assoc]
    exact RTree.readoutsSplit_append _ (Record.sl_nx_readoutsSplit hI hR d)
  · rw [hy]
    exact RTree.readoutsSplit_append _ (Record.sl_ny_readoutsSplit hI hR d)

/-- **The leaf tree, in normal form, has split readout leaves** over every program extending the program of the
normal forms. -/
theorem Record.slLeafTree_readoutsSplit {ws : WordProgram} (hws : ∃ more, ws = r.slProgram d ++ more) :
    (r.slLeafTree d).ReadoutsSplit ws := by
  obtain ⟨more, rfl⟩ := hws
  obtain ⟨m, hm⟩ := (Record.sl_norm_y hI d shadedKit₀ false).grow
  have hy : r.slProgram d = (r.slParts d).ny.2.1.1 := rfl
  unfold Record.slLeafTree
  split
  · rw [hy]
    exact RTree.readoutsSplit_append _ (Record.sl_ny_readoutsSplit hI hR d)
  · rw [hy, hm, List.append_assoc]
    exact RTree.readoutsSplit_append _ (Record.sl_nx_readoutsSplit hI hR d)

end Hub

section Move

variable {n : ℕ} {P : Presentation n n} {Rp : ResiduePalette P} (D : FramedProductData P Rp)
  {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The shaded doubled leaf keeps the readout leaves split.** -/
theorem sl_moveSpecReadouts (ops : KitFormOps K Kt letters bank Gen) (test : Bool × RTree × WordProgram → Option ℕ)
    (scale : ℕ → ℕ) : MoveSpecReadouts Cat K D Kt letters decs PM .shadedLeaf (shadedLeafOp ops test scale) := by
  intro x r d hH _ _ _ hR r' hop
  have hI := hH.1
  obtain ⟨-, -, -, ⟨more, hm⟩, hcase⟩ := shadedLeafOp_some ops test scale hop
  rcases hcase with ⟨-, -, hvt, hst, -⟩ | ⟨-, hvt, hst⟩
  · intro t ht
    simp [Record.trees, hvt, hst] at ht
  · intro t ht
    rw [hm]
    rcases List.mem_append.mp ht with ht | ht
    · rw [hvt] at ht
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      have hw' := List.mem_of_mem_eraseIdx hw
      rcases List.mem_or_eq_of_mem_set hw' with hw' | rfl
      · obtain ⟨m', hm'⟩ := Record.slProgram_extends hI (r.graph.slDart d)
        rw [hm', List.append_assoc]
        exact RTree.readoutsSplit_append _ (hR w.2 (vertex_mem_trees_sl (w := w) r hw'))
      · exact Record.slHubTree_readoutsSplit hI hR (r.graph.slDart d) ⟨more, rfl⟩
    · rw [hst] at ht
      obtain ⟨s, hs, ht⟩ := List.mem_flatMap.mp ht
      obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs
      have hs'' := (List.mem_filter.mp hs').1
      obtain ⟨m', hm'⟩ := Record.slProgram_extends hI (r.graph.slDart d)
      rw [hm', List.append_assoc]
      exact RTree.readoutsSplit_append _
        (hR t (List.mem_append_right _ (List.mem_flatMap.mpr ⟨s', hs'', ht⟩)))

end Move

end SymPlGH.Paper.Section14Record
