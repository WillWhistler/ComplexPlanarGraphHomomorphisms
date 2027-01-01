module

public import SymPlGH.Paper.Section14RecordPlusReadoutsSplit
public import SymPlGH.Paper.Section14RecordMoveM2DenotesReadouts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexKeys

/-!
# The clearing of a vertex keeps the readout leaves split (Theorem 14.10, Lemma 14.11, Lemma 14.23)

Clearing a tree below a stack (`RTree.bare`) keeps a readout leaf, or lets it absorb the stack on the node of the
absorption, which is split (`readoutShape_absorb`); so the chains of a split tree are split in the program of the
clearing (`RTree.bare_readoutsSplit`). Re-rooting keeps the readout leaves, the other trees stay in a grown program,
and so the clearing of a vertex keeps the readout leaves of the record split (`Record.readoutsSplit_clearVertex`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

mutual
/-- **The chains of a split tree are split** in the program of its clearing. -/
theorem RTree.bare_readoutsSplit : ∀ (t : RTree) (acc : Option ℕ) (s : BState), Backward s.1 →
    t.NodesBelow s.1.length → (∀ P, acc = some P → P < s.1.length) → t.ReadoutsSplit s.1 →
    ∀ c ∈ (t.bare acc s).1, c.ReadoutsSplit (t.bare acc s).2.1
  | .equality .nil, none, s, _, _, _, _ => by
    intro c hc; simp only [RTree.bare, List.mem_singleton] at hc; subst hc
    exact readoutsSplit_of_nil rfl
  | .equality .nil, some P, s, _, _, _, _ => by
    intro c hc; simp only [RTree.bare, List.mem_singleton] at hc; subst hc
    exact readoutsSplit_of_nil rfl
  | .equality (.cons t rest), acc, s, hB, hn, hacc, hsp => by
    rw [RTree.bare_equality_cons]
    exact RForest.bare_readoutsSplit (.cons t rest) acc s hB hn hacc hsp
  | .crossing _ p inv c, acc, s, hB, hn, hacc, hsp => by
    obtain ⟨⟨more, hmore⟩, hB₁, hlt, -, -⟩ := pushNode_spec hB acc inv hn.1 hacc
    have hl : s.1.length ≤ (pushNode s.1 acc p inv).2.length := by rw [hmore]; simp
    rw [RTree.bare_crossing]
    refine RTree.bare_readoutsSplit c _ _ hB₁ (RTree.nodesBelow_mono hl c hn.2) (fun P hP => by cases hP; exact hlt) ?_
    show RTree.ReadoutsSplit (pushNode s.1 acc p inv).2 c
    rw [hmore]
    exact RTree.readoutsSplit_append more hsp
  | .readout key k z d, none, s, _, _, _, hsp => by
    intro c hc; simp only [RTree.bare, List.mem_singleton] at hc; subst hc
    exact hsp
  | .readout key k z d, some P, s, hB, hn, hacc, hsp => by
    have hP := hacc P rfl
    have hz : z < s.1.length := hn
    intro c hc
    simp only [RTree.bare, List.mem_singleton] at hc
    subst hc
    intro o ho
    simp only [RTree.readoutLeaves, List.mem_singleton] at ho
    subst ho
    have hs := (hsp (key, k, z, d) (by simp [RTree.readoutLeaves])).2
    show s.1.length + 2 < (s.1 ++ absorbNodes s.1 P z false).length ∧
      ReadoutShape (s.1 ++ absorbNodes s.1 P z false) (d + 1) (s.1.length + 2)
    exact ⟨by simp [absorbNodes], readoutShape_absorb s.1 hP hz false hs⟩
  | .corner _, none, s, _, _, _, _ => by
    intro c hc; simp only [RTree.bare, List.mem_singleton] at hc; subst hc
    exact readoutsSplit_of_nil rfl
  | .corner _, some P, s, _, _, _, _ => by
    intro c hc; simp only [RTree.bare, List.mem_singleton] at hc; subst hc
    exact readoutsSplit_of_nil rfl

/-- The chains of a split forest are split. -/
theorem RForest.bare_readoutsSplit : ∀ (cs : RForest) (acc : Option ℕ) (s : BState), Backward s.1 →
    cs.NodesBelow s.1.length → (∀ P, acc = some P → P < s.1.length) → (RTree.equality cs).ReadoutsSplit s.1 →
    ∀ c ∈ (cs.bare acc s).1, c.ReadoutsSplit (cs.bare acc s).2.1
  | .nil, _, _, _, _, _, _ => by simp [RForest.bare]
  | .cons t rest, acc, s, hB, hn, hacc, hsp => by
    obtain ⟨hB₁, ⟨m₁, hm₁⟩, -⟩ := RTree.bare_ext t acc s hB hn.1 hacc
    have hl₁ : s.1.length ≤ (t.bare acc s).2.1.length := by rw [hm₁]; simp
    obtain ⟨-, ⟨m₂, hm₂⟩, -⟩ := RForest.bare_ext rest acc (t.bare acc s).2 hB₁
      (RForest.nodesBelow_mono hl₁ rest hn.2) (fun P hP => by have := hacc P hP; omega)
    have hst : t.ReadoutsSplit s.1 := fun o ho => hsp o (by simp [RTree.readoutLeaves, RForest.readoutLeaves, ho])
    have hsr : (RTree.equality rest).ReadoutsSplit (t.bare acc s).2.1 := by
      rw [hm₁]
      exact RTree.readoutsSplit_append m₁ (fun o ho => hsp o (by
        simp only [RTree.readoutLeaves] at ho ⊢; simp [RForest.readoutLeaves, ho]))
    rw [RForest.bare_cons]
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · rw [hm₂]
      exact RTree.readoutsSplit_append m₂ (RTree.bare_readoutsSplit t acc s hB hn.1 hacc hst c hc)
    · exact RForest.bare_readoutsSplit rest acc _ hB₁ (RForest.nodesBelow_mono hl₁ rest hn.2)
        (fun P hP => by have := hacc P hP; omega) hsr c hc
end

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- **The clearing of a vertex keeps the readout leaves of the record split.** -/
theorem Record.readoutsSplit_clearVertex {K : RecordKit} {letters : List ℕ} {r : Record} (x : ℕ)
    (hS : StageInv K letters r) (h : r.ReadoutsSplit) : (r.clearVertex x).ReadoutsSplit := by
  by_cases hi : r.hubIndex x < r.vertexTrees.length
  swap
  · unfold Record.clearVertex Record.clearData
    rw [dif_neg hi]
    exact h
  have hd := Record.clearData_eq hi
  set ch := ((r.cvTree x).bare none r.cvState).1
  set gp := (r.cvTree x).bareGaps none r.cvState
  set ws := ((r.cvTree x).bare none r.cvState).2.1
  have hmem : r.hubTree x ∈ r.rtrees := by
    unfold Record.rtrees Record.hubTree
    rw [Record.hubRec_eq hi]
    exact List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem _))
  have hk : ∀ κ ∈ (r.hubTree x).keys, κ < r.freshKey := fun κ hκ => Record.key_lt_freshKey hmem hκ
  have hn : (r.cvTree x).NodesBelow r.program.length := by
    unfold Record.cvTree Section14Record.rerootAt
    split_ifs with hc
    · exact (RTree.rerootIn_facts r.program r.freshKey (r.graph.cname x) (r.hubTree x) (.corner _) hk
        (hS.treesBelow _ hmem) (hS.fit _ hmem) (by simp [RTree.keys]) trivial trivial).2.1
    · exact hS.treesBelow _ hmem
  obtain ⟨-, ⟨more, hmore⟩, -⟩ := RTree.bare_ext (r.cvTree x) none r.cvState hS.backward hn (fun _ h => by cases h)
  have hT : (r.cvTree x).ReadoutsSplit r.program := by
    unfold Record.cvTree Section14Record.rerootAt
    split_ifs with hc
    · refine RTree.readoutsSplit_of_sub (T := [r.hubTree x]) (fun u hu => ?_) (fun o ho => ?_)
      · simp only [List.mem_singleton] at hu; subst hu; exact h _ hmem
      · rcases RTree.readoutLeaves_rerootIn_sub _ _ _ _ o ho with h' | h'
        · exact ⟨_, List.mem_singleton_self _, h'⟩
        · simp [RTree.readoutLeaves] at h'
    · exact h _ hmem
  have hch : ∀ c ∈ ch, c.ReadoutsSplit ws :=
    RTree.bare_readoutsSplit (r.cvTree x) none r.cvState hS.backward hn (fun _ h => by cases h) hT
  have hprog : (r.clearVertex x).program = ws := Record.clearVertex_program hd
  intro t ht
  change t ∈ (r.clearVertex x).rtrees at ht
  rw [Record.clearVertex_rtrees hd, ((clearBase_rtrees_perm (ch := ch) (gp := gp) (ws := ws) hi).mem_iff)] at ht
  rw [hprog]
  simp only [List.mem_append, List.mem_cons] at ht
  rcases ht with ht | rfl | ht
  · have := ((rtrees_perm_hub hi).mem_iff).mpr (List.mem_cons_of_mem _ ht)
    rw [show ws = r.program ++ more from hmore]
    exact RTree.readoutsSplit_append more (h t this)
  · refine RTree.readoutsSplit_of_sub (T := ch) hch (fun o ho => ?_)
    rw [RTree.readoutLeaves_collapse_m2d] at ho
    obtain ⟨c, hc, ho⟩ := List.mem_flatMap.mp ho
    exact ⟨c, (List.dropWhile_sublist _).subset hc, ho⟩
  · exact hch t ((List.takeWhile_sublist _).subset ht)

end SymPlGH.Paper.Section14Record
