module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafBoxEnds
public import SymPlGH.Paper.Section14RecordMoveShadedFacesRemoved
public import SymPlGH.Paper.Section14OpenUnmarkedStripInv
public import SymPlGH.Paper.Section14RecordNormReroot
public import SymPlGH.Paper.Section14RecordNormRecItems
public import SymPlGH.Paper.Section14RecordMoveShadedLeafReadouts
public import SymPlGH.Paper.Section14RecordMoveClearVertexCoreReadouts

/-!
# The box test applies to the closed tree of the leaf (Lemma 14.22, proof of Lemma 14.23)

A tree with the structure of a well-formed tree is well formed, with its decoders among the listed ones
(`CTree.Merged.wf`, `CTree.Merged.decsIn`); removing the dead strips keeps both, and keeps the legs distinct and the
tree without leaves. So the normal form of the closed tree of the leaf, which has the structure of the state's closed
tree with its dead strips removed and cleaned, has no leaves, is well formed of the side of the leaf with the listed
readouts and has distinct legs: the box test of Lemma 14.22 applies to it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## Structure, well-formedness and decoders -/

section Merged

variable {K : StrandKit} {letters : List ℕ}

theorem onWord_stackWord : ∀ (ps : StripStack) (C : CTree), (stackOn ps C).WF K letters →
    MagicBlocks.OnWord letters (stackWord ps)
  | [], _, _ => fun a ha => by simp [stackWord] at ha
  | (W, a, b) :: ps, C, h => by
    intro x hx
    simp only [stackWord, List.mem_append] at hx
    rcases hx with hx | hx
    · exact onWord_stackWord ps C h.2.2.2 x hx
    · exact h.2.2.1 x hx

theorem decsIn_stackOn {ds : List ℕ} : ∀ (ps : StripStack) (C : CTree), (stackOn ps C).DecsIn ds → C.DecsIn ds
  | [], _, h => h
  | (_, _, _) :: ps, C, h => decsIn_stackOn ps C h

theorem decsIn_forestApp {ds : List ℕ} : ∀ a b : CForest, a.DecsIn ds → b.DecsIn ds → (forestApp a b).DecsIn ds
  | .nil, _, _, hb => hb
  | .cons _ rest, b, ha, hb => ⟨ha.1, decsIn_forestApp rest b ha.2 hb⟩

mutual
theorem CTree.Merged.wf : ∀ {x Y : CTree}, CTree.Merged x Y → Y.WF K letters → x.WF K letters
  | _, _, .leaf _, _ => trivial
  | _, _, .decoder _ _, h => h
  | _, _, .strip ps c C _ hs hm, h => by
    obtain ⟨h₁, h₂⟩ := sidesOK_lengths ps hs
    exact ⟨h₁, h₂, onWord_stackWord ps C h, CTree.Merged.wf hm (wf_stackOn ps C h)⟩
  | _, _, .copy _ _ hF, h => CForest.MergedF.wf hF h

theorem CForest.MergedF.wf : ∀ {cs CS : CForest}, CForest.MergedF cs CS → CS.WF K letters → cs.WF K letters
  | _, _, .nil, _ => trivial
  | _, _, .cons _ _ _ _ hm hr, h => ⟨CTree.Merged.wf hm h.1, CForest.MergedF.wf hr h.2⟩
  | _, _, .splice _ inner rest _ hr, h => CForest.MergedF.wf hr (wf_forestApp inner rest h.1 h.2)
end

section Decs

variable {ds : List ℕ}

mutual
theorem CTree.Merged.decsIn : ∀ {x Y : CTree}, CTree.Merged x Y → Y.DecsIn ds → x.DecsIn ds
  | _, _, .leaf _, _ => trivial
  | _, _, .decoder _ _, h => h
  | _, _, .strip ps c C _ _ hm, h => by
    show c.DecsIn ds
    exact CTree.Merged.decsIn hm (decsIn_stackOn ps C h)
  | _, _, .copy _ _ hF, h => CForest.MergedF.decsIn hF h

theorem CForest.MergedF.decsIn : ∀ {cs CS : CForest}, CForest.MergedF cs CS → CS.DecsIn ds →
    cs.DecsIn ds
  | _, _, .nil, _ => trivial
  | _, _, .cons _ _ _ _ hm hr, h => ⟨CTree.Merged.decsIn hm h.1, CForest.MergedF.decsIn hr h.2⟩
  | _, _, .splice _ inner rest _ hr, h => CForest.MergedF.decsIn hr (decsIn_forestApp inner rest h.1 h.2)
end

end Decs

mutual
theorem CTree.wf_clearDead : ∀ T : CTree, T.WF K letters → (CTree.clearDead T).WF K letters
  | .copy cs, h => CForest.wf_clearDead cs h
  | .strip _ _ _ c, h => by
    simp only [CTree.clearDead]
    split
    · exact ⟨h.1, h.2.1, h.2.2.1, CTree.wf_clearDead c h.2.2.2⟩
    · exact trivial
  | .decoder _ _, h => h
  | .leaf _, h => h

theorem CForest.wf_clearDead : ∀ cs : CForest, cs.WF K letters → (CForest.clearDead cs).WF K letters
  | .nil, h => h
  | .cons t rest, h => ⟨CTree.wf_clearDead t h.1, CForest.wf_clearDead rest h.2⟩
end

mutual
theorem CTree.decsIn_clearDead {ds : List ℕ} : ∀ T : CTree, T.DecsIn ds → (CTree.clearDead T).DecsIn ds
  | .copy cs, h => CForest.decsIn_clearDead cs h
  | .strip _ _ _ c, h => by
    simp only [CTree.clearDead]
    split
    · exact CTree.decsIn_clearDead c h
    · exact trivial
  | .decoder _ _, h => h
  | .leaf _, h => h

theorem CForest.decsIn_clearDead {ds : List ℕ} : ∀ cs : CForest, cs.DecsIn ds → (CForest.clearDead cs).DecsIn ds
  | .nil, h => h
  | .cons t rest, h => ⟨CTree.decsIn_clearDead t h.1, CForest.decsIn_clearDead rest h.2⟩
end

mutual
theorem CTree.leaves_clearDead_nil : ∀ T : CTree, T.leaves = [] → (CTree.clearDead T).leaves = []
  | .copy cs, h => CForest.leaves_clearDead_nil cs h
  | .strip _ _ _ c, h => by
    simp only [CTree.clearDead]
    split
    · exact CTree.leaves_clearDead_nil c h
    · rfl
  | .decoder _ _, h => h
  | .leaf _, h => h

theorem CForest.leaves_clearDead_nil : ∀ cs : CForest, cs.leaves = [] → (CForest.clearDead cs).leaves = []
  | .nil, h => h
  | .cons t rest, h => by
    simp only [CForest.leaves, List.append_eq_nil_iff] at h
    simp only [CForest.clearDead, CForest.leaves, CTree.leaves_clearDead_nil t h.1,
      CForest.leaves_clearDead_nil rest h.2, List.append_nil]
end

end Merged

theorem clean_copy_two_congr {A A' S S' : CTree} (hA : A.clean = A'.clean) (hS : S.clean = S'.clean) :
    (CTree.copy (.cons A (.cons S .nil))).clean = (CTree.copy (.cons A' (.cons S' .nil))).clean := by
  simp only [CTree.clean, CForest.clean, hA, hS]

/-- **The tree after a normal form with the structure of a closed state tree with its dead strips removed and
cleaned** has no leaves, is well formed with the listed decoders, and has distinct legs, when the state tree is such
a closed tree with distinct legs. -/
theorem merged_closed_ok {K : StrandKit} {letters ds : List ℕ} {x A S T G : CTree}
    (h : CTree.Merged x (CTree.clearDead (.copy (.cons A (.cons S .nil)))).clean)
    (hA : A.clean = T.stripMarks.clean) (hS : S.clean = G.clean) (hTl : T.leaves = []) (hGl : G.leaves = [])
    (hTw : T.WF K letters) (hGw : G.WF K letters) (hTd : T.DecsIn ds) (hGd : G.DecsIn ds)
    (hnd : (T.legs ++ G.legs).Nodup) :
    x.leaves = [] ∧ x.WF K letters ∧ x.DecsIn ds ∧ x.legs.Nodup := by
  have hsm : T.stripMarks = T := by
    unfold CTree.stripMarks
    rw [CTree.substAt_of_not_mem _ _ T (by simp [hTl]), CTree.substAt_of_not_mem _ _ T (by simp [hTl])]
  rw [hsm] at hA
  have hc : (CTree.clearDead (.copy (.cons A (.cons S .nil)))).clean =
      (CTree.clearDead (.copy (.cons T (.cons G .nil)))).clean :=
    CTree.clean_clearDead_congr (clean_copy_two_congr hA hS)
  rw [hc] at h
  set Y := CTree.clearDead (.copy (.cons T (.cons G .nil))) with hY
  have hYl : Y.leaves = [] :=
    CTree.leaves_clearDead_nil _ (by simp [CTree.leaves, CForest.leaves, hTl, hGl])
  have hYw : Y.WF K letters := CTree.wf_clearDead _ ⟨hTw, hGw, trivial⟩
  have hYd : Y.DecsIn ds := CTree.decsIn_clearDead _ ⟨hTd, hGd, trivial⟩
  refine ⟨?_, h.wf (CTree.WF_clean K letters Y hYw), h.decsIn (CTree.DecsIn_clean ds Y hYd), ?_⟩
  · rw [h.leaves_eq, CTree.leaves_clean, hYl]
  · have hag := h.agrees ⟨0, fun _ => 0, fun _ _ _ _ _ _ => 0, fun _ _ => [], fun _ _ _ _ => 0, 0⟩ false
    have hl : x.legs = Y.legs := by
      rw [CTree.legs_eq_items, ← hag.1, CTree.items_clean, ← CTree.legs_eq_items]
    rw [hl]
    have hp := CTree.legs_perm_clearDead (.copy (.cons T (.cons G .nil)))
    have hnd' : (CTree.copy (.cons T (.cons G .nil))).legs.Nodup := by
      simpa [CTree.legs, CForest.legs] using hnd
    exact (List.nodup_append.mp (hp.nodup_iff.mp hnd')).1

/-! ## Readout leaves that read the strings of their nodes -/

mutual
theorem RTree.readoutWords_of_ok {K : StrandKit} {ws : WordProgram} (nm : Naming) :
    ∀ t : RTree, (∀ o ∈ t.readoutLeaves, ReadoutOk K ws o) → t.ReadoutWords K ws nm
  | .equality cs, h => RForest.readoutWords_of_ok nm cs h
  | .crossing _ _ _ c, h => RTree.readoutWords_of_ok nm c h
  | .readout key k p dd, h => by
    have := h (key, k, p, dd) (by simp [RTree.readoutLeaves])
    show ((RTree.readout key k p dd).toCTree ws nm).word K = ws.word p
    rw [readout_word K ws nm (key, k, p, dd)]
    exact this
  | .corner _, _ => trivial

theorem RForest.readoutWords_of_ok {K : StrandKit} {ws : WordProgram} (nm : Naming) :
    ∀ cs : RForest, (∀ o ∈ RTree.readoutLeaves (.equality cs), ReadoutOk K ws o) →
      RTree.ReadoutWords K ws nm (.equality cs)
  | .nil, _ => trivial
  | .cons t rest, h => by
    refine ⟨RTree.readoutWords_of_ok nm t fun o ho => h o ?_, RForest.readoutWords_of_ok nm rest fun o ho => h o ?_⟩
    · simp [RTree.readoutLeaves, RForest.readoutLeaves, ho]
    · simp only [RTree.readoutLeaves, RForest.readoutLeaves] at ho ⊢
      exact List.mem_append_right _ ho
end

end SymPlGH.Paper.Section14Record
