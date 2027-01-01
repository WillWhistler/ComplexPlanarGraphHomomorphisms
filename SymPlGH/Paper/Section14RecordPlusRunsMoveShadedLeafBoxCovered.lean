module

public import SymPlGH.Paper.Section14RecordPlusTreeCovered
public import SymPlGH.Paper.Section14RecordMoveShadedLeafBoxTree

/-!
# The box of a closed tree of the shaded doubled leaf is covered (Lemma 14.22, proof of Lemma 14.23)

A closed tree of the record in normal form on the program, whose tree of the diagram has no leaves, is well formed
with the listed decoders of its side, and whose readout leaves are split and read the strings of their nodes, is
boxed by the test of Lemma 14.22 on a bank wire of its side (`DetachedBoxForm`), and the catalogue covers its box
(`sl_box_covered`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## The decoders and the words of the readout leaves -/

theorem readoutC_decsIn_box (ds : List ℕ) (nm : Naming) (key k : ℕ) :
    ∀ (Xs : List Word) (start len : ℕ), (readoutC nm key k Xs start len).DecsIn ds → k ∈ ds
  | [], _, _, h => h
  | _ :: Xs, _, _, h => readoutC_decsIn_box ds nm key k Xs _ _ h

mutual
/-- **The decoders of the readout leaves of a tree are listed** when those of its tree of the diagram are. -/
theorem RTree.readout_decsIn (ds : List ℕ) (ws : WordProgram) (nm : Naming) :
    ∀ t : RTree, (t.toCTree ws nm).DecsIn ds → ∀ o ∈ t.readoutLeaves, o.2.1 ∈ ds
  | .equality cs, h, o, ho => RForest.readout_decsIn ds ws nm cs h o ho
  | .crossing _ _ _ c, h, o, ho => RTree.readout_decsIn ds ws nm c h o ho
  | .readout key k p d, h, o, ho => by
    simp only [RTree.readoutLeaves, List.mem_singleton] at ho
    subst ho
    exact readoutC_decsIn_box ds nm key k _ _ _ h
  | .corner _, _, o, ho => by simp [RTree.readoutLeaves] at ho

theorem RForest.readout_decsIn (ds : List ℕ) (ws : WordProgram) (nm : Naming) :
    ∀ cs : RForest, (cs.toCForest ws nm).DecsIn ds → ∀ o ∈ cs.readoutLeaves, o.2.1 ∈ ds
  | .nil, _, o, ho => by simp [RForest.readoutLeaves] at ho
  | .cons t rest, h, o, ho => by
    simp only [RForest.readoutLeaves, List.mem_append] at ho
    rcases ho with ho | ho
    · exact RTree.readout_decsIn ds ws nm t h.1 o ho
    · exact RForest.readout_decsIn ds ws nm rest h.2 o ho
end

mutual
/-- **Every readout leaf of a tree reads the string of its node**, leaf by leaf. -/
theorem RTree.readoutWords_leaves (K : StrandKit) (ws : WordProgram) (nm : Naming) :
    ∀ t : RTree, t.ReadoutWords K ws nm → ∀ o ∈ t.readoutLeaves,
      (readoutC nm o.1 o.2.1 (peel ws o.2.2.1 o.2.2.2).1 0 (ws.word o.2.2.1).length).word K = ws.word o.2.2.1
  | .equality cs, h, o, ho => RForest.readoutWords_leaves K ws nm cs h o ho
  | .crossing _ _ _ c, h, o, ho => RTree.readoutWords_leaves K ws nm c h o ho
  | .readout key k p d, h, o, ho => by
    simp only [RTree.readoutLeaves, List.mem_singleton] at ho
    subst ho
    exact h
  | .corner _, _, o, ho => by simp [RTree.readoutLeaves] at ho

theorem RForest.readoutWords_leaves (K : StrandKit) (ws : WordProgram) (nm : Naming) :
    ∀ cs : RForest, cs.ReadoutWords K ws nm → ∀ o ∈ cs.readoutLeaves,
      (readoutC nm o.1 o.2.1 (peel ws o.2.2.1 o.2.2.2).1 0 (ws.word o.2.2.1).length).word K = ws.word o.2.2.1
  | .nil, _, o, ho => by simp [RForest.readoutLeaves] at ho
  | .cons t rest, h, o, ho => by
    simp only [RForest.readoutLeaves, List.mem_append] at ho
    rcases ho with ho | ho
    · exact RTree.readoutWords_leaves K ws nm t h.1 o ho
    · exact RForest.readoutWords_leaves K ws nm rest h.2 o ho
end

/-! ## The box -/

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  {decs : Bool → List ℕ}

/-- **The box of a closed tree is covered** (Lemma 14.22): a tree in normal form on a program that refers backwards
with nonempty words, with distinct keys, fitting and split readout leaves that read the strings of their nodes,
whose tree of the diagram has no leaves and is well formed with the listed decoders of the side `s`, is boxed by the
test on a bank wire `N` of the side, and the catalogue covers the box on `N`. -/
theorem sl_box_covered (hBC : Cat.BoxCovered K Kt decs) {test : Bool × RTree × WordProgram → Option ℕ}
    {scale : ℕ → ℕ} (hBF : DetachedBoxForm K Kt letters decs test scale) (g : DartCode) (s : Bool) (t : RTree)
    {ws : WordProgram} (nm : Naming) (hB : Backward ws) (hw : ∀ p < ws.length, ws.word p ≠ []) (hn : t.Normal)
    (hb : t.NodesBelow ws.length) (hf : t.ReadoutsFit ws) (hk : t.keys.Nodup) (hR : t.ReadoutsSplit ws)
    (hrw : t.ReadoutWords (Kt.strand s) ws nm) (hl : (t.toCTree ws nm).leaves = [])
    (hwf : (t.toCTree ws nm).WF (Kt.strand s) letters) (hd : (t.toCTree ws nm).DecsIn (decs s)) {N : ℕ}
    (hN : test (s, t, ws) = some N) :
    K.bank s (K.wire N) ∧ Cat.NodeCovered ws K (.detached t N) := by
  obtain ⟨hbank, hsrc, -⟩ := sl_box_form hBF g s t nm hB hw (Or.inl hn) hb hf hk hl hwf hd hN
  have hc : t.cornerNames = [] := by rw [← RTree.leaves_toCTree ws nm t]; exact hl
  exact ⟨hbank, nodeCovered_detached hBC nm hbank hsrc hn hc hb hR
    (RTree.readoutWords_leaves (Kt.strand s) ws nm t hrw) (RTree.readout_decsIn (decs s) ws nm t hd)⟩

end SymPlGH.Paper.Section14Record
