module

public import SymPlGH.Paper.Section14RecordMoveClearVertexTrees
public import SymPlGH.Paper.Section14RecordMoveWBGlue
public import SymPlGH.Paper.Section14RecordNormReroot
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitTrees

/-!
# The chains of the cleared tree of a vertex against the state (proof of Theorem 14.10, `Clearing`)

The clearing of a tree of a record (`RTree.bare`) extends the program, keeps it referring backwards, and gives chains
that refer to the program and whose readout leaves fit their strings (`RTree.bare_ext`). For a tree of a record with
the structure of the cleaned tree of a state, re-rooted at a corner and made bare, the chains match, under one naming,
the chains of the normal form of the state's re-rooted tree (`bare_matches`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

/-! ## The program of the clearing -/

mutual
/-- **The clearing extends the program**: it refers backwards, and the chains refer to it and fit their strings. -/
theorem RTree.bare_ext : ∀ (t : RTree) (acc : Option ℕ) (s : BState), Backward s.1 →
    t.NodesBelow s.1.length → (∀ P, acc = some P → P < s.1.length) →
    Backward (t.bare acc s).2.1 ∧ (∃ more, (t.bare acc s).2.1 = s.1 ++ more) ∧
      ∀ c ∈ (t.bare acc s).1, c.NodesBelow (t.bare acc s).2.1.length ∧
        (t.ReadoutsFit s.1 → c.ReadoutsFit (t.bare acc s).2.1)
  | .equality .nil, none, s, hB, _, _ => ⟨hB, ⟨[], by simp [RTree.bare]⟩, by
      intro c hc
      simp only [RTree.bare, List.mem_singleton] at hc
      subst hc
      exact ⟨trivial, fun _ => trivial⟩⟩
  | .equality .nil, some P, s, hB, _, hacc => ⟨hB, ⟨[], by simp [RTree.bare]⟩, by
      intro c hc
      simp only [RTree.bare, List.mem_singleton] at hc
      subst hc
      exact ⟨⟨hacc P rfl, trivial⟩, fun _ => trivial⟩⟩
  | .equality (.cons t rest), acc, s, hB, hn, hacc => by
    have := RForest.bare_ext (.cons t rest) acc s hB hn hacc
    simpa only [RTree.bare_equality_cons] using this
  | .crossing _ p inv c, acc, s, hB, hn, hacc => by
    obtain ⟨⟨more, hmore⟩, hB₁, hlt, -, -⟩ := pushNode_spec hB acc inv hn.1 hacc
    have hl : s.1.length ≤ (pushNode s.1 acc p inv).2.length := by rw [hmore]; simp
    have ih := RTree.bare_ext c (some (pushNode s.1 acc p inv).1) ((pushNode s.1 acc p inv).2, s.2) hB₁
      (RTree.nodesBelow_mono hl c hn.2) (fun P hP => by cases hP; exact hlt)
    rw [RTree.bare_crossing]
    obtain ⟨h₁, ⟨more', hm'⟩, h₃⟩ := ih
    refine ⟨h₁, ⟨more ++ more', by rw [hm']; simp only at hmore ⊢; rw [hmore, List.append_assoc]⟩, ?_⟩
    intro c' hc'
    refine ⟨(h₃ c' hc').1, fun hf => (h₃ c' hc').2 ?_⟩
    show RTree.ReadoutsFit (pushNode s.1 acc p inv).2 c
    rw [hmore]
    exact RTree.readoutsFit_append s.1 more hB c hn.2 hf
  | .readout key k z d, none, s, hB, hn, _ => ⟨hB, ⟨[], by simp [RTree.bare]⟩, by
      intro c hc
      simp only [RTree.bare, List.mem_singleton] at hc
      subst hc
      exact ⟨hn, id⟩⟩
  | .readout key k z d, some P, s, hB, hn, hacc => by
    have hP := hacc P rfl
    have hz : z < s.1.length := hn
    refine ⟨by simpa [RTree.bare] using backward_absorbNodes hB hP hz false, ⟨absorbNodes s.1 P z false, rfl⟩, ?_⟩
    intro c hc
    have e : (RTree.bare (some P) (.readout key k z d) s).2.1 = s.1 ++ absorbNodes s.1 P z false := rfl
    rw [e]
    simp only [RTree.bare, List.mem_singleton] at hc
    subst hc
    refine ⟨by simp [RTree.NodesBelow, absorbNodes], fun hf => ?_⟩
    simp only [RTree.ReadoutsFit] at hf ⊢
    rw [peel_absorbNodes s.1 hB P z d false hP hz]
    have hw : (s.1 ++ absorbNodes s.1 P z false).word (s.1.length + 2) =
        WordNode.dualWord (s.1.word P) ++ s.1.word z ++ s.1.word P := by
      have h₀ := word_absorbNodes s.1 P z false hP hz
      simpa [crossWord] using h₀
    rw [hw]
    refine ⟨?_, ?_⟩
    · simp [crossWord, Decision.Even.Open.length_dualWord]; omega
    · simp only [crossWord, Bool.false_eq_true, ↓reduceIte, List.length_append,
        Decision.Even.Open.length_dualWord]
      have e : (s.1.word P).length + (s.1.word z).length + (s.1.word P).length - 2 * (s.1.word P).length =
          (s.1.word z).length := by omega
      rw [e]
      exact hf
  | .corner _, none, s, hB, _, _ => ⟨hB, ⟨[], by simp [RTree.bare]⟩, by
      intro c hc
      simp only [RTree.bare, List.mem_singleton] at hc
      subst hc
      exact ⟨trivial, fun _ => trivial⟩⟩
  | .corner _, some P, s, hB, _, hacc => ⟨hB, ⟨[], by simp [RTree.bare]⟩, by
      intro c hc
      simp only [RTree.bare, List.mem_singleton] at hc
      subst hc
      exact ⟨⟨hacc P rfl, trivial⟩, fun _ => trivial⟩⟩

/-- The clearing of a forest extends the program. -/
theorem RForest.bare_ext : ∀ (cs : RForest) (acc : Option ℕ) (s : BState), Backward s.1 →
    cs.NodesBelow s.1.length → (∀ P, acc = some P → P < s.1.length) →
    Backward (cs.bare acc s).2.1 ∧ (∃ more, (cs.bare acc s).2.1 = s.1 ++ more) ∧
      ∀ c ∈ (cs.bare acc s).1, c.NodesBelow (cs.bare acc s).2.1.length ∧
        (RTree.ReadoutsFit s.1 (.equality cs) → c.ReadoutsFit (cs.bare acc s).2.1)
  | .nil, acc, s, hB, _, _ => ⟨hB, ⟨[], by simp [RForest.bare]⟩, by simp [RForest.bare]⟩
  | .cons t rest, acc, s, hB, hn, hacc => by
    obtain ⟨hB₁, ⟨m₁, hm₁⟩, hc₁⟩ := RTree.bare_ext t acc s hB hn.1 hacc
    have hl₁ : s.1.length ≤ (t.bare acc s).2.1.length := by rw [hm₁]; simp
    obtain ⟨hB₂, ⟨m₂, hm₂⟩, hc₂⟩ := RForest.bare_ext rest acc (t.bare acc s).2 hB₁
      (RForest.nodesBelow_mono hl₁ rest hn.2) (fun P hP => by have := hacc P hP; omega)
    rw [RForest.bare_cons]
    refine ⟨hB₂, ⟨m₁ ++ m₂, by rw [hm₂, hm₁, List.append_assoc]⟩, ?_⟩
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨hcn, hcf⟩ := hc₁ c hc
      have hl₂ : (t.bare acc s).2.1.length ≤ (rest.bare acc (t.bare acc s).2).2.1.length := by rw [hm₂]; simp
      refine ⟨RTree.nodesBelow_mono hl₂ c hcn, fun hf => ?_⟩
      rw [hm₂]
      exact RTree.readoutsFit_append _ m₂ hB₁ c hcn (hcf hf.1)
    · obtain ⟨hcn, hcf⟩ := hc₂ c hc
      refine ⟨hcn, fun hf => hcf ?_⟩
      rw [hm₁]
      exact RForest.readoutsFit_append s.1 m₁ hB rest hn.2 hf.2
end


/-! ## Re-rooting -/

theorem RForest.ofTrees_facts (ws : WordProgram) (b : ℕ) : ∀ L : List RTree,
    (∀ t ∈ L, (∀ κ ∈ t.keys, κ < b) ∧ t.NodesBelow ws.length ∧ t.ReadoutsFit ws) →
    (∀ κ ∈ (RForest.ofTrees L).keys, κ < b) ∧ (RForest.ofTrees L).NodesBelow ws.length ∧
      RTree.ReadoutsFit ws (.equality (RForest.ofTrees L))
  | [], _ => ⟨by simp [RForest.ofTrees, RForest.keys], trivial, trivial⟩
  | t :: L, h => by
    obtain ⟨h₁, h₂, h₃⟩ := RForest.ofTrees_facts ws b L fun u hu => h u (List.mem_cons_of_mem _ hu)
    obtain ⟨k₁, n₁, f₁⟩ := h t List.mem_cons_self
    refine ⟨fun κ hκ => ?_, ⟨n₁, h₂⟩, ⟨f₁, h₃⟩⟩
    simp only [RForest.ofTrees, RForest.keys, List.mem_append] at hκ
    rcases hκ with hκ | hκ
    · exact k₁ κ hκ
    · exact h₁ κ hκ

theorem RForest.trees_facts (ws : WordProgram) (b : ℕ) : ∀ cs : RForest,
    (∀ κ ∈ cs.keys, κ < b) → cs.NodesBelow ws.length → RTree.ReadoutsFit ws (.equality cs) →
    ∀ t ∈ cs.trees, (∀ κ ∈ t.keys, κ < b) ∧ t.NodesBelow ws.length ∧ t.ReadoutsFit ws
  | .nil, _, _, _, t, ht => by simp [RForest.trees] at ht
  | .cons u rest, hk, hn, hf, t, ht => by
    simp only [RForest.trees, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact ⟨fun κ hκ => hk κ (by simp [RForest.keys, hκ]), hn.1, hf.1⟩
    · exact RForest.trees_facts ws b rest (fun κ hκ => hk κ (by simp [RForest.keys, hκ])) hn.2 hf.2 t ht

mutual
/-- **A re-rooted tree of a record** has its keys below `2b` (those of the path moved above `b`), refers to the
program and fits, when the tree and the attached tree do. -/
theorem RTree.rerootIn_facts (ws : WordProgram) (b k : ℕ) : ∀ (t H : RTree), (∀ κ ∈ t.keys, κ < b) →
    t.NodesBelow ws.length → t.ReadoutsFit ws → (∀ κ ∈ H.keys, κ < b + b) → H.NodesBelow ws.length →
    H.ReadoutsFit ws →
    (∀ κ ∈ (t.rerootIn b k H).keys, κ < b + b) ∧ (t.rerootIn b k H).NodesBelow ws.length ∧
      (t.rerootIn b k H).ReadoutsFit ws
  | .equality cs, H, hk, hn, hf, hkH, hnH, hfH =>
    RForest.rerootIn_facts ws b k cs H [] hk hn hf hkH hnH hfH (by simp)
  | .crossing key p inv c, H, hk, hn, hf, hkH, hnH, hfH => by
    have hkey : key < b := hk key (by simp [RTree.keys])
    refine RTree.rerootIn_facts ws b k c _ (fun κ hκ => hk κ (by simp [RTree.keys, hκ])) hn.2 hf ?_ ⟨hn.1, hnH⟩ hfH
    intro κ hκ
    simp only [RTree.keys, List.mem_cons] at hκ
    rcases hκ with rfl | hκ
    · omega
    · exact hkH κ hκ
  | .readout _ _ _ _, H, _, _, _, hkH, hnH, hfH => ⟨hkH, hnH, hfH⟩
  | .corner _, H, _, _, _, hkH, hnH, hfH => ⟨hkH, hnH, hfH⟩

theorem RForest.rerootIn_facts (ws : WordProgram) (b k : ℕ) : ∀ (cs : RForest) (H : RTree) (pre : List RTree),
    (∀ κ ∈ cs.keys, κ < b) → cs.NodesBelow ws.length → RTree.ReadoutsFit ws (.equality cs) →
    (∀ κ ∈ H.keys, κ < b + b) → H.NodesBelow ws.length → H.ReadoutsFit ws →
    (∀ t ∈ pre, (∀ κ ∈ t.keys, κ < b + b) ∧ t.NodesBelow ws.length ∧ t.ReadoutsFit ws) →
    (∀ κ ∈ (RForest.rerootIn b k cs H pre).keys, κ < b + b) ∧ (RForest.rerootIn b k cs H pre).NodesBelow ws.length ∧
      (RForest.rerootIn b k cs H pre).ReadoutsFit ws
  | .nil, H, _, _, _, _, hkH, hnH, hfH, _ => ⟨hkH, hnH, hfH⟩
  | .cons t rest, H, pre, hk, hn, hf, hkH, hnH, hfH, hpre => by
    have hkt : ∀ κ ∈ t.keys, κ < b := fun κ hκ => hk κ (by simp [RForest.keys, hκ])
    have hkr : ∀ κ ∈ rest.keys, κ < b := fun κ hκ => hk κ (by simp [RForest.keys, hκ])
    simp only [RForest.rerootIn]
    split_ifs
    · refine RTree.rerootIn_facts ws b k t _ hkt hn.1 hf.1 ?_ ?_ ?_ <;>
        have hL := RForest.ofTrees_facts ws (b + b) (rest.trees ++ H :: pre.reverse) (by
          intro u hu
          simp only [List.mem_append, List.mem_cons, List.mem_reverse] at hu
          rcases hu with hu | rfl | hu
          · obtain ⟨h₁, h₂, h₃⟩ := RForest.trees_facts ws b rest hkr hn.2 hf.2 u hu
            exact ⟨fun κ hκ => by have := h₁ κ hκ; omega, h₂, h₃⟩
          · exact ⟨hkH, hnH, hfH⟩
          · exact hpre u hu)
      · exact fun κ hκ => hL.1 κ (by simpa [RTree.keys] using hκ)
      · exact hL.2.1
      · exact hL.2.2
    · refine RForest.rerootIn_facts ws b k rest H (t :: pre) hkr hn.2 hf.2 hkH hnH hfH ?_
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨fun κ hκ => by have := hkt κ hκ; omega, hn.1, hf.1⟩
      · exact hpre u hu
end

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

theorem CForest.Good_ofList : ∀ L : List CTree, (∀ t ∈ L, t.Good) → (CForest.ofList L).Good
  | [], _ => trivial
  | t :: L, h => ⟨h t List.mem_cons_self, CForest.Good_ofList L fun u hu => h u (List.mem_cons_of_mem _ hu)⟩

theorem CForest.Good_toList : ∀ cs : CForest, cs.Good → ∀ t ∈ cs.toList, t.Good
  | .nil, _, t, ht => by simp [CForest.toList] at ht
  | .cons u rest, h, t, ht => by
    simp only [CForest.toList, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact h.1
    · exact CForest.Good_toList rest h.2 t ht

mutual
/-- **A good tree re-rooted with a good attached tree is good.** -/
theorem CTree.Good.rerootIn (k : ℕ) : ∀ {t : CTree} (H : CTree), t.Good → H.Good → (t.rerootIn k H).Good
  | .copy cs, H, ht, hH => CForest.Good.rerootIn k (cs := cs) H [] ht.2 hH (by simp)
  | .strip W a b c, H, ht, hH => CTree.Good.rerootIn k (t := c) _ ht.2.2
      ⟨by rw [ht.2.1, Decision.Even.Open.length_dualWord], by rw [ht.1, Decision.Even.Open.length_dualWord], hH⟩
  | .decoder _ _, _, _, hH => hH
  | .leaf _, _, _, hH => hH

theorem CForest.Good.rerootIn (k : ℕ) : ∀ {cs : CForest} (H : CTree) (pre : List CTree), cs.Good → H.Good →
    (∀ t ∈ pre, t.Good) → (cs.rerootIn k H pre).Good
  | .nil, _, _, _, hH, _ => hH
  | .cons t rest, H, pre, hcs, hH, hpre => by
    simp only [CForest.rerootIn]
    split_ifs
    · refine CTree.Good.rerootIn k _ hcs.1 ⟨?_, CForest.Good_ofList _ ?_⟩
      · cases h : rest.toList ++ H :: pre.reverse with
        | nil => simp at h
        | cons u us => simp [CForest.ofList]
      · intro u hu
        simp only [List.mem_append, List.mem_cons, List.mem_reverse] at hu
        rcases hu with hu | rfl | hu
        · exact CForest.Good_toList rest hcs.2 u hu
        · exact hH
        · exact hpre u hu
    · exact CForest.Good.rerootIn k H (t :: pre) hcs.2 hH fun u hu => by
        rcases List.mem_cons.mp hu with rfl | hu
        · exact hcs.1
        · exact hpre u hu
end

end SymPlGH.Decision.Even.Open

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

/-! ## The chains of the cleared tree -/

/-- **The chains of the cleared tree of a record match the chains of the state** (proof of Theorem 14.10,
`Clearing`): a tree of a record with the structure of the cleaned good tree `T` of a state, re-rooted at its corner
leaf `k` (the old root corner `ρk` attached) and made bare, gives chains that match, under one naming that agrees with
`nm` below the bound `b` of its keys, the chains of any normal form of `T` re-rooted at `k`, each against its cleaned
chain. -/
theorem bare_matches (Kt : OpenKit) (s : Bool) {ws : WordProgram} {nm : Naming} {b k ρk : ℕ} {t : RTree}
    {T : CTree} {ch : List CTree} {cu : List (Word × List ℕ × List ℕ)}
    (hB : Backward ws) (hn : t.NodesBelow ws.length) (hf : t.ReadoutsFit ws) (hk : ∀ κ ∈ t.keys, κ < b)
    (hm : CTree.Merged (t.toCTree ws nm) T.clean) (hG : T.Good) (hkT : k ∈ t.cornerNames)
    (hp : Pushes [] (T.rerootIn k (.leaf ρk)) ch cu) :
    ∃ g : Naming, (∀ κ, κ < b → g κ = nm κ) ∧
      List.Forall₂ (fun (rc : RTree) (c : CTree) =>
        rc.NodesBelow ((t.rerootIn b k (.corner ρk)).bare none (ws, b + b)).2.1.length ∧
        CTree.Agrees Kt s c (rc.toCTree ((t.rerootIn b k (.corner ρk)).bare none (ws, b + b)).2.1 g) ∧
        CTree.Merged (rc.toCTree ((t.rerootIn b k (.corner ρk)).bare none (ws, b + b)).2.1 g) c.clean)
        ((t.rerootIn b k (.corner ρk)).bare none (ws, b + b)).1 ch := by
  set t₁ := t.rerootIn b k (.corner ρk) with ht₁
  have hf₁ := RTree.rerootIn_facts ws b k t (.corner ρk) hk hn hf (by simp [RTree.keys]) trivial trivial
  have hM₁ : CTree.Merged (t₁.toCTree ws (rerootNaming nm b)) (T.clean.rerootIn k (.leaf ρk)) :=
    RTree.merged_rerootIn ws nm b k t (.corner ρk) T.clean (.leaf ρk) hk hkT hm (.leaf ρk)
  have hkTl : k ∈ T.leaves := by
    have := hm.leaves_eq
    rw [RTree.leaves_toCTree, CTree.leaves_clean] at this
    rw [← this]; exact hkT
  have hTc : (T.rerootIn k (.leaf ρk)).clean = T.clean.rerootIn k (.leaf ρk) := by
    rw [CTree.clean_rerootIn k T _ hkTl]
    exact CTree.clean_rerootIn_clean k T (.leaf ρk) hkTl trivial rfl
  have hp' := pushes_clean hp (CTree.Good.rerootIn k _ hG trivial) (by simp [SidesOK])
  rw [hTc] at hp'
  have hR := (RTree.bareM_spec Kt s (rerootNaming nm b) (b + b) t₁ none (ws, b + b) [] _ (ch.map CTree.clean) cu
    hB hf₁.2.1 hf₁.2.2 hf₁.1 le_rfl rfl (by simp [SidesOK]) hM₁ hp').1
  have hC : List.Forall₂ (ChainMatches Kt s (t₁.bare none (ws, b + b)).2.1 (rerootNaming nm b) (b + b))
      (t₁.bare none (ws, b + b)).1 (ch.map CTree.clean) :=
    hR.imp fun {rc c} h => h c ⟨[], [], c, rfl, rfl, rfl, rfl, rfl, rfl, by simp [SidesOK], by simp [SidesOK]⟩
  have hnd := (RTree.bare_keys (b + b) t₁ none (ws, b + b) hf₁.1 le_rfl).2.1
  obtain ⟨g, hg, hF⟩ := glue_chains hC hnd
  refine ⟨g, fun κ hκ => ?_, ?_⟩
  · rw [hg κ fun hm' => by
      obtain ⟨_, _, _, h⟩ := mem_freshKeys.mp hm'
      omega]
    exact rerootNaming_lt nm hκ
  · rw [List.forall₂_map_right_iff] at hF
    exact hF.imp fun {rc c} h => ⟨h.1, (CTree.agrees_clean Kt s c).trans h.2.1, h.2.2⟩

end SymPlGH.Paper.Section14Record
