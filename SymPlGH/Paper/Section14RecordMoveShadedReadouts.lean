module

public import SymPlGH.Paper.Section14RecordNormReadouts
public import SymPlGH.Paper.Section14RecordMoveShadedLeafExtends
public import SymPlGH.Paper.Section14RecordMoveShadedTreesReadout

/-!
# The readout leaves of the new trees of a shaded bigon or doubled leaf (Lemma 14.9, proof of Lemma 14.23)

Every readout leaf of a new tree of an end of the bigon, before its normal form, is a readout leaf of the old tree of
that end or of a hanging tree of the bigon (`RTree.readoutLeaves_sbSubstCorner_sub`, `readoutLeaves_xgR_sub`,
`readoutLeaves_ygR_sub`). So when these read the strings of their nodes, so do the readout leaves of the normal forms
of both ends, on the program after them (`Record.sl_readoutOk_x`, `Record.sl_readoutOk_y`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

mutual
theorem RTree.readoutLeaves_sbSubstCorner_sub (k : ℕ) (s : RTree) : ∀ (t : RTree),
    ∀ o ∈ (RTree.sbSubstCorner k s t).readoutLeaves, o ∈ t.readoutLeaves ∨ o ∈ s.readoutLeaves
  | .equality cs, o, h => RForest.readoutLeaves_sbSubstCorner_sub k s cs o h
  | .crossing _ _ _ t, o, h => RTree.readoutLeaves_sbSubstCorner_sub k s t o h
  | .readout _ _ _ _, o, h => .inl h
  | .corner c, o, h => by
    simp only [RTree.sbSubstCorner] at h
    split at h
    · exact .inr h
    · simp [RTree.readoutLeaves] at h

theorem RForest.readoutLeaves_sbSubstCorner_sub (k : ℕ) (s : RTree) : ∀ (cs : RForest),
    ∀ o ∈ (cs.sbSubstCorner k s).readoutLeaves, o ∈ cs.readoutLeaves ∨ o ∈ s.readoutLeaves
  | .nil, o, h => by simp [RForest.sbSubstCorner, RForest.readoutLeaves] at h
  | .cons t rest, o, h => by
    simp only [RForest.sbSubstCorner, RForest.readoutLeaves, List.mem_append] at h ⊢
    rcases h with h | h
    · rcases RTree.readoutLeaves_sbSubstCorner_sub k s t o h with h | h
      · exact .inl (.inl h)
      · exact .inr h
    · rcases RForest.readoutLeaves_sbSubstCorner_sub k s rest o h with h | h
      · exact .inl (.inr h)
      · exact .inr h
end

theorem readoutLeaves_ofListS : ∀ ts : List RTree, (RForest.ofListS ts).readoutLeaves = ts.flatMap RTree.readoutLeaves
  | [] => rfl
  | t :: ts => by simp [RForest.ofListS, RForest.readoutLeaves, readoutLeaves_ofListS ts]

/-- The readout leaves of the graft at `P_x` are those of the hanging trees of the left side. -/
theorem readoutLeaves_xgR_sub (key : ℕ) (p : Option ℕ) (fs : List (Bool × RTree)) :
    ∀ o ∈ (xgR key p fs).readoutLeaves, ∃ f ∈ fs, f.1 = false ∧ o ∈ f.2.readoutLeaves := by
  intro o ho
  have h : o ∈ (RForest.ofListS ((fs.filter fun f => !f.1).map Prod.snd)).readoutLeaves := by
    cases p <;> simpa [xgR, RTree.readoutLeaves] using ho
  rw [readoutLeaves_ofListS] at h
  obtain ⟨t, ht, hot⟩ := List.mem_flatMap.mp h
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ht
  obtain ⟨hf₁, hf₂⟩ := List.mem_filter.mp hf
  exact ⟨f, hf₁, by simpa using hf₂, hot⟩

/-- The readout leaves of the graft at `Q_y` are those of the hanging trees of the right side. -/
theorem readoutLeaves_ygR_sub : ∀ (fs : List (Bool × RTree)) (keys : List ℕ) (nodes : List (Option ℕ)),
    ∀ o ∈ (ygR fs keys nodes).readoutLeaves, ∃ f ∈ fs, f.1 = true ∧ o ∈ f.2.readoutLeaves
  | [], _, _, o, ho => by simp [ygR, RTree.readoutLeaves, RForest.readoutLeaves] at ho
  | f :: fs, keys, nodes, o, ho => by
    unfold ygR at ho
    split at ho
    · rename_i hf
      simp only [RTree.readoutLeaves, RForest.readoutLeaves, List.append_nil, List.mem_append] at ho
      rcases ho with ho | ho
      · exact ⟨f, List.mem_cons_self, hf, ho⟩
      · obtain ⟨g, hg, h₁, h₂⟩ := readoutLeaves_ygR_sub fs keys nodes o ho
        exact ⟨g, List.mem_cons_of_mem _ hg, h₁, h₂⟩
    · split at ho
      · obtain ⟨g, hg, h₁, h₂⟩ := readoutLeaves_ygR_sub fs keys.tail nodes.tail o ho
        exact ⟨g, List.mem_cons_of_mem _ hg, h₁, h₂⟩
      · obtain ⟨g, hg, h₁, h₂⟩ := readoutLeaves_ygR_sub fs keys.tail nodes.tail o ho
        exact ⟨g, List.mem_cons_of_mem _ hg, h₁, h₂⟩

theorem readoutLeaves_sbRerootAt_sub (c : DartCode) (b : ℕ) (v : ℕ × RTree) (r' : ℕ) :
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
theorem Record.slTx_readouts (r : Record) (d : ℕ) : ∀ o ∈ (r.slTx d).readoutLeaves,
    o ∈ (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2.readoutLeaves ∨
      ∃ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, f.1 = false ∧ o ∈ f.2.readoutLeaves := by
  intro o ho
  have hv := readoutLeaves_sbRerootAt_sub r.graph r.sbKeyBound
    (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)) (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d)))
  have hg := readoutLeaves_xgR_sub (2 * r.sbKeyBound) (r.sbParts d).sI.1 ((r.sbParts d).J ++ (r.sbParts d).I)
  unfold Record.slTx at ho
  split at ho
  · simp only [closedWith, RTree.readoutLeaves, RForest.readoutLeaves, List.append_nil, List.mem_append] at ho
    rcases ho with ho | ho
    · exact .inl (hv o ho)
    · exact .inr (hg o ho)
  · rcases RTree.readoutLeaves_sbSubstCorner_sub _ _ _ o ho with ho | ho
    · exact .inl (hv o ho)
    · exact .inr (hg o ho)

/-- **The readout leaves of the tree of `y` before its normal form**: those of the old tree of `y` and of the hanging
trees of the right side. -/
theorem Record.slTy_readouts (r : Record) (d : ℕ) : ∀ o ∈ (r.slTy d).readoutLeaves,
    o ∈ (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2.readoutLeaves ∨
      ∃ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, f.1 = true ∧ o ∈ f.2.readoutLeaves := by
  intro o ho
  have hv := readoutLeaves_sbRerootAt_sub r.graph r.sbKeyBound
    (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)) (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d)))
  have hg := readoutLeaves_ygR_sub ((r.sbParts d).J ++ (r.sbParts d).I)
    ((List.range (r.sbParts d).sL.1.length).map fun i => 2 * r.sbKeyBound + 1 + i) (r.sbParts d).sL.1
  unfold Record.slTy at ho
  split at ho
  · simp only [closedWith, RTree.readoutLeaves, RForest.readoutLeaves, List.append_nil, List.mem_append] at ho
    rcases ho with ho | ho
    · exact .inl (hv o ho)
    · exact .inr (hg o ho)
  · rcases RTree.readoutLeaves_sbSubstCorner_sub _ _ _ o ho with ho | ho
    · exact .inl (hv o ho)
    · exact .inr (hg o ho)

/-- **The readout leaves of a tree read the strings of their nodes**, when its tree of the diagram matches a
well-formed tree whose word is read on its legs and its readout leaves read the strings of their nodes on their
legs. -/
theorem readoutOk_of_matches {Kt : OpenKit} {letters : List ℕ} {ws : WordProgram} {nm : Naming}
    {ltr : ℕ → Letter} {sd : Bool} {T : CTree} {t : RTree} (hm : CTree.Matches Kt sd T (t.toCTree ws nm))
    (hwf : T.WF (Kt.strand sd) letters) (hw : T.word (Kt.strand sd) = T.legs.map ltr) (hf : t.ReadoutsFit ws)
    (hr : ∀ o ∈ t.readoutLeaves, (names nm o.1 readSide 0 (ws.word o.2.2.1).length).map ltr = ws.word o.2.2.1) :
    ∀ o ∈ t.readoutLeaves, ReadoutOk (Kt.strand sd) ws o := by
  have ha : LegsOneEach (Kt.strand sd) (t.toCTree ws nm) :=
    hm.2.legsOneEach (Kt.strand sd) (LegsOneEach.of_WF _ letters _ (CTree.WF_clean (Kt.strand sd) letters T hwf))
  have hw' : (t.toCTree ws nm).word (Kt.strand sd) = (t.toCTree ws nm).legs.map ltr := by
    rw [← hm.1.2.1, ← hm.1.legs_eq, hw]
  intro o ho
  have h₁ := RTree.names_of_letters _ ws nm ltr t ha hw' hf o ho
  unfold ReadoutOk
  rw [← readout_word _ ws nm o, ← h₁, hr o ho]

/-- **The readout leaves of a tree read the strings of their nodes on their legs**, when its tree of the diagram
matches a well-formed tree whose word is read on its legs and they read the strings of their nodes. -/
theorem names_of_matches {Kt : OpenKit} {letters : List ℕ} {ws : WordProgram} {nm : Naming}
    {ltr : ℕ → Letter} {sd : Bool} {T : CTree} {t : RTree} (hm : CTree.Matches Kt sd T (t.toCTree ws nm))
    (hwf : T.WF (Kt.strand sd) letters) (hw : T.word (Kt.strand sd) = T.legs.map ltr) (hf : t.ReadoutsFit ws)
    (hok : ∀ o ∈ t.readoutLeaves, ReadoutOk (Kt.strand sd) ws o) :
    ∀ o ∈ t.readoutLeaves, (names nm o.1 readSide 0 (ws.word o.2.2.1).length).map ltr = ws.word o.2.2.1 := by
  have ha : LegsOneEach (Kt.strand sd) (t.toCTree ws nm) :=
    hm.2.legsOneEach (Kt.strand sd) (LegsOneEach.of_WF _ letters _ (CTree.WF_clean (Kt.strand sd) letters T hwf))
  have hw' : (t.toCTree ws nm).word (Kt.strand sd) = (t.toCTree ws nm).legs.map ltr := by
    rw [← hm.1.2.1, ← hm.1.legs_eq, hw]
  intro o ho
  rw [RTree.names_of_letters _ ws nm ltr t ha hw' hf o ho, readout_word]
  exact hok o ho

/-- **A tree that a move keeps reads the strings of its readout leaves on their legs after the move**: its tree of the
diagram after the move, which is its old one, matches a well-formed tree whose word is read on its legs. -/
theorem names_of_kept {Kt : OpenKit} {letters : List ℕ} {ws ws' : WordProgram} {nm nm' : Naming}
    {ltr : ℕ → Letter} {sd : Bool} {T : CTree} {t : RTree} (hm : CTree.Matches Kt sd T (t.toCTree ws' nm'))
    (hwf : T.WF (Kt.strand sd) letters) (hw : T.word (Kt.strand sd) = T.legs.map ltr)
    (hkeep : t.toCTree ws' nm' = t.toCTree ws nm) (hext : ∃ m, ws' = ws ++ m) (hB : Backward ws)
    (hbelow : t.NodesBelow ws.length) (hf : t.ReadoutsFit ws)
    (hr : ∀ o ∈ t.readoutLeaves, (names nm o.1 readSide 0 (ws.word o.2.2.1).length).map ltr = ws.word o.2.2.1) :
    ∀ o ∈ t.readoutLeaves, (names nm' o.1 readSide 0 (ws'.word o.2.2.1).length).map ltr = ws'.word o.2.2.1 := by
  obtain ⟨m, rfl⟩ := hext
  have hm₀ : CTree.Matches Kt sd T (t.toCTree ws nm) := hkeep ▸ hm
  have ok := readoutOk_of_matches hm₀ hwf hw hf hr
  have hf' := RTree.readoutsFit_of_append ws m hB t hbelow hf
  refine names_of_matches hm hwf hw hf' fun o ho => ?_
  exact (ok o ho).append m hB (RTree.readoutLeaves_spec_m2d t hbelow o ho).2

section Parts

variable {K : RecordKit} {r : Record} (hI : RunInv K r) (d : ℕ) (Ks : StrandKit)
include hI

/-- **The readout leaves of the new tree of `x` read the strings of their nodes** on the program of the normal forms,
when those of its tree before the normal form are on nodes of the program of the record and read their strings
there. -/
theorem Record.sl_readoutOk_x
    (h : ∀ o ∈ (r.slTx d).readoutLeaves, o.2.2.1 < r.program.length ∧ ReadoutOk Ks r.program o) :
    ∀ o ∈ (r.slParts d).nx.1.readoutLeaves, ReadoutOk Ks (r.slProgram d) o := by
  have hpx := Record.sl_pre_x hI d
  obtain ⟨⟨c, ec⟩, hB, -, -⟩ := Record.sb_sLL_spec hI d
  have h₀ : ∀ o ∈ (r.slTx d).readoutLeaves, ReadoutOk Ks (r.sbParts d).sLL.2 o := by
    intro o ho
    rw [ec]
    exact (h o ho).2.append c hI.backward (h o ho).1
  have sx := RTree.norm_spec shadedKit₀ false (r.slTx d)
    ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length) hB hpx.1 hpx.2.1 hpx.2.2
  have hn := RTree.norm_readoutOk Ks (r.slTx d)
    ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length) hB hpx.1 hpx.2.1 hpx.2.2 h₀
  rw [← Record.slParts_nx] at sx hn
  obtain ⟨m, hm⟩ := (Record.sl_norm_y hI d shadedKit₀ false).grow
  intro o ho
  show ReadoutOk Ks (r.slParts d).ny.2.1.1 o
  rw [hm]
  exact (hn o ho).append m sx.1.backward (RTree.readoutLeaves_spec_m2d _ sx.2.1 o ho).2

/-- **The readout leaves of the new tree of `y` read the strings of their nodes** on the program of the normal forms,
when those of its tree before the normal form are on nodes of the program of the record and read their strings
there. -/
theorem Record.sl_readoutOk_y
    (h : ∀ o ∈ (r.slTy d).readoutLeaves, o.2.2.1 < r.program.length ∧ ReadoutOk Ks r.program o) :
    ∀ o ∈ (r.slParts d).ny.1.readoutLeaves, ReadoutOk Ks (r.slProgram d) o := by
  have hpy := Record.sl_pre_y hI d
  have hox := Record.sl_norm_x hI d shadedKit₀ false
  obtain ⟨⟨c, ec⟩, -, -, -⟩ := Record.sb_sLL_spec hI d
  obtain ⟨a, ea⟩ := hox.grow
  have h₀ : ∀ o ∈ (r.slTy d).readoutLeaves, ReadoutOk Ks (r.slParts d).nx.2.1.1 o := by
    intro o ho
    rw [ea, ec, List.append_assoc]
    exact (h o ho).2.append (c ++ a) hI.backward (h o ho).1
  have hn := RTree.norm_readoutOk Ks (r.slTy d) (r.slParts d).nx.2.1 hox.backward hpy.1 hpy.2.1 hpy.2.2 h₀
  rw [← Record.slParts_ny] at hn
  exact hn

end Parts

end SymPlGH.Paper.Section14Record
