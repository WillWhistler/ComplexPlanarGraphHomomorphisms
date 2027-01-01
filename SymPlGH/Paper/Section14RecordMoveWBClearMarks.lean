module

public import SymPlGH.Paper.Section14RecordMoveWBClearStatePasses
public import SymPlGH.Paper.Section14RecordMoveClearVertexMarkPushes
public import SymPlGH.Paper.Section14OpenUnmarkedLift

/-!
# The two marks of the lift in the trees of the clearing (proof of Theorem 14.10, `Clearing`)

The lift puts the two mark leaves into the root tree of the vertex of its white corner, as adjacent children of one
COPY vertex (`OState.liftTree`): beside the old tree at the root, or beside the leaf of the black corner before the
white corner. Such a tree has its marks paired (`MarkPairIn`) when the old tree has no marks, is well formed and
reads each leaf once (`markPairIn_liftTree`), and re-rooting keeps the marks paired (`markPairIn_rerootIn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

theorem CForest.ofList_toList_wb : ∀ cs : CForest, CForest.ofList cs.toList = cs
  | .nil => rfl
  | .cons t rest => by
    simp only [CForest.toList, CForest.ofList, CForest.ofList_toList_wb rest]

theorem CForest.leaves_toList_wb (cs : CForest) {c : CTree} (hc : c ∈ cs.toList) : ∀ x ∈ c.leaves, x ∈ cs.leaves := by
  intro x hx
  rw [CForest.leaves_eq_flatMap]
  exact List.mem_flatMap.mpr ⟨c, hc, hx⟩

theorem CTree.noMarks_of_sub {t c : CTree} (ht : t.NoMarks) (hs : ∀ x ∈ c.leaves, x ∈ t.leaves) : c.NoMarks :=
  ⟨fun h => ht.1 (hs _ h), fun h => ht.2 (hs _ h)⟩

/-- The COPY vertex holding the leaf `k` and the two marks after it. -/
abbrev markCopy (k m₁ m₂ : ℕ) : CTree := .copy (.cons (.leaf k) (.cons (.leaf m₁) (.cons (.leaf m₂) .nil)))

section Subst

variable (K : StrandKit) {letters : List ℕ} {k m₁ m₂ : ℕ} (hm : IsMarkPair m₁ m₂)
  (hk : k ≠ markOne ∧ k ≠ markTwo)
include hm hk

mutual
/-- **The marks put beside a leaf of a tree without marks are paired.** -/
theorem CTree.markPair_substAt : ∀ t : CTree, t.NoMarks → t.WF K letters → t.leaves.Nodup → k ∈ t.leaves →
    MarkPairIn (t.substAt k (markCopy k m₁ m₂))
  | .copy cs, hno, hwf, hnd, hkl => by
    obtain ⟨L₁, c, L₂, e, hc, hL⟩ := CForest.markPair_substAt cs hno hwf hnd hkl
    simp only [CTree.substAt]
    rw [e]
    exact MarkPairIn.child L₁ L₂ c hc hL
  | .strip W a b c, hno, hwf, hnd, hkl => by
    simp only [CTree.substAt]
    exact MarkPairIn.strip W a b _ hwf.1 hwf.2.1 (CTree.markPair_substAt c hno hwf.2.2.2 hnd hkl)
  | .decoder _ _, _, _, _, hkl => by simp [CTree.leaves] at hkl
  | .leaf j, _, _, _, hkl => by
    simp only [CTree.leaves, List.mem_singleton] at hkl
    subst hkl
    simp only [CTree.substAt, ite_true]
    refine MarkPairIn.node [.leaf k] [] m₁ m₂ hm (by simp) fun c hc => ?_
    simp only [List.append_nil, List.mem_singleton] at hc
    subst hc
    exact ⟨by simpa [CTree.leaves] using hk.1.symm, by simpa [CTree.leaves] using hk.2.symm⟩

/-- The forest version: the forest with the marks put beside the leaf is one with a child whose marks are paired,
the other children without marks. -/
theorem CForest.markPair_substAt : ∀ cs : CForest, (markOne ∉ cs.leaves ∧ markTwo ∉ cs.leaves) →
    cs.WF K letters → cs.leaves.Nodup → k ∈ cs.leaves →
    ∃ L₁ c L₂, cs.substAt k (markCopy k m₁ m₂) = CForest.ofList (L₁ ++ c :: L₂) ∧ MarkPairIn c ∧
      ∀ c' ∈ L₁ ++ L₂, c'.NoMarks
  | .nil, _, _, _, hkl => by simp [CForest.leaves] at hkl
  | .cons t rest, hno, hwf, hnd, hkl => by
    simp only [CForest.leaves, List.mem_append, List.nodup_append] at hno hkl hnd
    have hnoT : t.NoMarks := ⟨fun h => hno.1 (Or.inl h), fun h => hno.2 (Or.inl h)⟩
    have hnoR : markOne ∉ rest.leaves ∧ markTwo ∉ rest.leaves :=
      ⟨fun h => hno.1 (Or.inr h), fun h => hno.2 (Or.inr h)⟩
    by_cases hkt : k ∈ t.leaves
    · have hkr : k ∉ rest.leaves := fun h => hnd.2.2 k hkt k h rfl
      refine ⟨[], t.substAt k (markCopy k m₁ m₂), rest.toList, ?_,
        CTree.markPair_substAt t hnoT hwf.1 hnd.1 hkt, fun c' hc' => ?_⟩
      · simp only [CForest.substAt, CForest.substAt_of_not_mem k _ rest hkr, List.nil_append, CForest.ofList,
          CForest.ofList_toList_wb]
      · simp only [List.nil_append] at hc'
        exact ⟨fun h => hnoR.1 (CForest.leaves_toList_wb rest hc' _ h),
          fun h => hnoR.2 (CForest.leaves_toList_wb rest hc' _ h)⟩
    · have hkr : k ∈ rest.leaves := hkl.resolve_left hkt
      obtain ⟨L₁, c, L₂, e, hc, hL⟩ := CForest.markPair_substAt rest hnoR hwf.2 hnd.2.1 hkr
      refine ⟨t :: L₁, c, L₂, ?_, hc, fun c' hc' => ?_⟩
      · simp only [CForest.substAt, CTree.substAt_of_not_mem k _ t hkt, e, List.cons_append, CForest.ofList]
      · simp only [List.cons_append, List.mem_cons] at hc'
        rcases hc' with rfl | hc'
        · exact hnoT
        · exact hL c' hc'
end

end Subst

/-! ## Re-rooting keeps the marks paired -/

theorem CForest.toList_ofList_wb : ∀ L : List CTree, (CForest.ofList L).toList = L
  | [] => rfl
  | t :: L => by simp only [CForest.ofList, CForest.toList, CForest.toList_ofList_wb L]

theorem CForest.leaves_ofList_wb (L : List CTree) : (CForest.ofList L).leaves = L.flatMap CTree.leaves := by
  rw [CForest.leaves_eq_flatMap, CForest.toList_ofList_wb]

/-- **The walk of the re-rooting along the children of a COPY vertex** to the first child holding the leaf. -/
theorem CForest.rerootIn_ofList_wb (k : ℕ) (H : CTree) (c : CTree) (B : List CTree) (hc : k ∈ c.leaves) :
    ∀ (A pre : List CTree), (∀ a ∈ A, k ∉ a.leaves) →
      (CForest.ofList (A ++ c :: B)).rerootIn k H pre =
        c.rerootIn k (.copy (CForest.ofList (B ++ H :: (A.reverse ++ pre).reverse)))
  | [], pre, _ => by
    simp only [List.nil_append, CForest.ofList, CForest.rerootIn, if_pos hc, CForest.toList_ofList_wb,
      List.reverse_nil]
  | a :: A, pre, hA => by
    have ha : k ∉ a.leaves := hA a List.mem_cons_self
    simp only [List.cons_append, CForest.ofList, CForest.rerootIn, if_neg ha]
    rw [CForest.rerootIn_ofList_wb k H c B hc A (a :: pre) fun x hx => hA x (List.mem_cons_of_mem _ hx)]
    simp

/-- The first child holding a leaf. -/
theorem split_first_wb (k : ℕ) : ∀ L : List CTree, k ∈ L.flatMap CTree.leaves →
    ∃ A c B, L = A ++ c :: B ∧ (∀ a ∈ A, k ∉ a.leaves) ∧ k ∈ c.leaves
  | [], h => by simp at h
  | t :: L, h => by
    by_cases ht : k ∈ t.leaves
    · exact ⟨[], t, L, rfl, by simp, ht⟩
    · have h' : k ∈ L.flatMap CTree.leaves := by
        simp only [List.flatMap_cons, List.mem_append] at h; exact h.resolve_left ht
      obtain ⟨A, c, B, e, hA, hc⟩ := split_first_wb k L h'
      refine ⟨t :: A, c, B, by rw [e]; rfl, fun a ha => ?_, hc⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ht
      · exact hA a ha

theorem CTree.noMarks_copy_wb {L : List CTree} (h : ∀ c ∈ L, c.NoMarks) : (CTree.copy (CForest.ofList L)).NoMarks := by
  simp only [CTree.NoMarks, CTree.leaves, CForest.leaves_ofList_wb, List.mem_flatMap, not_exists, not_and]
  exact ⟨fun c hc => (h c hc).1, fun c hc => (h c hc).2⟩

section Reroot

variable (K : StrandKit) {letters : List ℕ} {k : ℕ}

mutual
/-- **A tree without marks re-rooted onto a tree with paired marks** has its marks paired. -/
theorem CTree.markPair_rerootIn_onto : ∀ t : CTree, t.NoMarks → t.WF K letters → k ∈ t.leaves →
    ∀ H : CTree, MarkPairIn H → MarkPairIn (t.rerootIn k H)
  | .copy cs, hno, hwf, hkl, H, hH => CForest.markPair_rerootIn_onto cs hno hwf hkl [] (by simp) H hH
  | .strip W a b c, hno, hwf, hkl, H, hH => by
    simp only [CTree.rerootIn]
    exact CTree.markPair_rerootIn_onto c hno hwf.2.2.2 hkl _
      (MarkPairIn.strip _ b a H (by rw [length_dualWord']; exact hwf.2.1) (by rw [length_dualWord']; exact hwf.1) hH)
  | .decoder _ _, _, _, hkl, _, _ => by simp [CTree.leaves] at hkl
  | .leaf _, _, _, _, H, hH => hH

theorem CForest.markPair_rerootIn_onto : ∀ cs : CForest, (markOne ∉ cs.leaves ∧ markTwo ∉ cs.leaves) →
    cs.WF K letters → k ∈ cs.leaves → ∀ pre : List CTree, (∀ c ∈ pre, c.NoMarks) →
    ∀ H : CTree, MarkPairIn H → MarkPairIn (cs.rerootIn k H pre)
  | .nil, _, _, hkl, _, _, _, _ => by simp [CForest.leaves] at hkl
  | .cons t rest, hno, hwf, hkl, pre, hpre, H, hH => by
    simp only [CForest.leaves, List.mem_append] at hno hkl
    have hnoT : t.NoMarks := ⟨fun h => hno.1 (Or.inl h), fun h => hno.2 (Or.inl h)⟩
    have hnoR : markOne ∉ rest.leaves ∧ markTwo ∉ rest.leaves :=
      ⟨fun h => hno.1 (Or.inr h), fun h => hno.2 (Or.inr h)⟩
    simp only [CForest.rerootIn]
    split
    · rename_i hkt
      refine CTree.markPair_rerootIn_onto t hnoT hwf.1 hkt _ ?_
      refine MarkPairIn.child rest.toList pre.reverse H hH fun c hc => ?_
      rcases List.mem_append.mp hc with hc | hc
      · exact ⟨fun h => hnoR.1 (CForest.leaves_toList_wb rest hc _ h),
          fun h => hnoR.2 (CForest.leaves_toList_wb rest hc _ h)⟩
      · exact hpre c (List.mem_reverse.mp hc)
    · rename_i hkt
      exact CForest.markPair_rerootIn_onto rest hnoR hwf.2 (hkl.resolve_left hkt) (t :: pre)
        (fun c hc => by rcases List.mem_cons.mp hc with rfl | hc; exacts [hnoT, hpre c hc]) H hH
end

theorem CTree.wf_ofList_wb {L : List CTree} (h : (CTree.copy (CForest.ofList L)).WF K letters) :
    ∀ c ∈ L, c.WF K letters := by
  induction L with
  | nil => simp
  | cons t L ih =>
    intro c hc
    simp only [CTree.WF, CForest.ofList, CForest.WF] at h
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact ih (by simpa [CTree.WF] using h.2) c hc

theorem CTree.leaves_copy_wb (L : List CTree) : (CTree.copy (CForest.ofList L)).leaves = L.flatMap CTree.leaves := by
  simp only [CTree.leaves, CForest.leaves_ofList_wb]

/-- **Re-rooting keeps the marks paired**, at a leaf that is not a mark, with the old root side without marks. -/
theorem markPairIn_rerootIn (hk : k ≠ markOne ∧ k ≠ markTwo) {t : CTree} (ht : MarkPairIn t) :
    t.WF K letters → k ∈ t.leaves → ∀ H : CTree, H.NoMarks → MarkPairIn (t.rerootIn k H) := by
  induction ht with
  | node L₁ L₂ m₁ m₂ hm hne hL =>
    intro hwf hkl H hH
    have hm' : m₁ ≠ k ∧ m₂ ≠ k := by
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Ne.symm hk.1, Ne.symm hk.2⟩
      · exact ⟨Ne.symm hk.2, Ne.symm hk.1⟩
    rw [CTree.leaves_copy_wb] at hkl
    obtain ⟨A, c₀, B, e, hA, hc₀⟩ := split_first_wb k _ hkl
    have hwfL := CTree.wf_ofList_wb K hwf
    simp only [CTree.rerootIn]
    rw [e, CForest.rerootIn_ofList_wb k H c₀ B hc₀ A [] hA]
    simp only [List.append_nil, List.reverse_reverse]
    have hc₀w : c₀.WF K letters := hwfL c₀ (by rw [e]; simp)
    rcases List.append_eq_append_iff.mp e.symm with ⟨a₁, h1, h2⟩ | ⟨c₁, h1, h2⟩
    · rcases a₁ with _ | ⟨a, a₂⟩
      · simp only [List.nil_append, List.cons.injEq] at h2
        rw [h2.1] at hc₀; simp [CTree.leaves] at hc₀; exact absurd hc₀.symm hm'.1
      · simp only [List.cons_append, List.cons.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        have hc₀n : c₀.NoMarks := hL c₀ (by rw [h1]; simp)
        refine CTree.markPair_rerootIn_onto K c₀ hc₀n hc₀w hc₀ _ ?_
        rw [show (a₂ ++ .leaf m₁ :: .leaf m₂ :: L₂) ++ H :: A = a₂ ++ .leaf m₁ :: .leaf m₂ :: (L₂ ++ H :: A) by simp]
        refine MarkPairIn.node a₂ (L₂ ++ H :: A) m₁ m₂ hm (by simp) fun c hc => ?_
        simp only [List.mem_append, List.mem_cons] at hc
        rcases hc with hc | hc | rfl | hc
        · exact hL c (by rw [h1]; simp [hc])
        · exact hL c (by simp [hc])
        · exact hH
        · exact hL c (by rw [h1]; simp [hc])
    · rcases c₁ with _ | ⟨x, c₂⟩
      · simp only [List.nil_append, List.cons.injEq] at h2
        rw [← h2.1] at hc₀; simp [CTree.leaves] at hc₀; exact absurd hc₀.symm hm'.1
      · rcases c₂ with _ | ⟨y, c₃⟩
        · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h2
          rw [← h2.2.1] at hc₀; simp [CTree.leaves] at hc₀; exact absurd hc₀.symm hm'.2
        · simp only [List.cons_append, List.cons.injEq] at h2
          obtain ⟨rfl, rfl, rfl⟩ := h2
          have hc₀n : c₀.NoMarks := hL c₀ (by simp)
          refine CTree.markPair_rerootIn_onto K c₀ hc₀n hc₀w hc₀ _ ?_
          rw [h1, show B ++ H :: (L₁ ++ .leaf m₁ :: .leaf m₂ :: c₃) =
            (B ++ H :: L₁) ++ .leaf m₁ :: .leaf m₂ :: c₃ by simp]
          refine MarkPairIn.node (B ++ H :: L₁) c₃ m₁ m₂ hm (by simp) fun c hc => ?_
          simp only [List.mem_append, List.mem_cons] at hc
          rcases hc with (hc | rfl | hc) | hc
          · exact hL c (by simp [hc])
          · exact hH
          · exact hL c (by simp [hc])
          · exact hL c (by simp [hc])
  | strip W a b c hab hbb hc ih =>
    intro hwf hkl H hH
    simp only [CTree.rerootIn]
    exact ih hwf.2.2.2 hkl _ hH
  | child L₁ L₂ c hc hL ih =>
    intro hwf hkl H hH
    rw [CTree.leaves_copy_wb] at hkl
    obtain ⟨A, c₀, B, e, hA, hc₀⟩ := split_first_wb k _ hkl
    have hwfL := CTree.wf_ofList_wb K hwf
    simp only [CTree.rerootIn]
    rw [e, CForest.rerootIn_ofList_wb k H c₀ B hc₀ A [] hA]
    simp only [List.append_nil, List.reverse_reverse]
    have hc₀w : c₀.WF K letters := hwfL c₀ (by rw [e]; simp)
    rcases List.append_eq_append_iff.mp e.symm with ⟨a₁, h1, h2⟩ | ⟨c₁, h1, h2⟩
    · rcases a₁ with _ | ⟨a, a₂⟩
      · simp only [List.nil_append, List.cons.injEq, List.append_nil] at h1 h2
        obtain ⟨rfl, rfl⟩ := h2
        subst h1
        refine ih hc₀w hc₀ _ (CTree.noMarks_copy_wb fun c' hc' => ?_)
        simp only [List.mem_append, List.mem_cons] at hc'
        rcases hc' with hc' | rfl | hc'
        · exact hL c' (by simp [hc'])
        · exact hH
        · exact hL c' (by simp [hc'])
      · simp only [List.cons_append, List.cons.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        have hc₀n : c₀.NoMarks := hL c₀ (by rw [h1]; simp)
        refine CTree.markPair_rerootIn_onto K c₀ hc₀n hc₀w hc₀ _ ?_
        rw [show (a₂ ++ c :: L₂) ++ H :: A = a₂ ++ c :: (L₂ ++ H :: A) by simp]
        refine MarkPairIn.child a₂ (L₂ ++ H :: A) c hc fun c' hc' => ?_
        simp only [List.mem_append, List.mem_cons] at hc'
        rcases hc' with hc' | hc' | rfl | hc'
        · exact hL c' (by rw [h1]; simp [hc'])
        · exact hL c' (by simp [hc'])
        · exact hH
        · exact hL c' (by rw [h1]; simp [hc'])
    · rcases c₁ with _ | ⟨x, c₂⟩
      · simp only [List.nil_append, List.cons.injEq, List.append_nil] at h1 h2
        obtain ⟨rfl, rfl⟩ := h2
        subst h1
        refine ih hc₀w hc₀ _ (CTree.noMarks_copy_wb fun c' hc' => ?_)
        simp only [List.mem_append, List.mem_cons] at hc'
        rcases hc' with hc' | rfl | hc'
        · exact hL c' (by simp [hc'])
        · exact hH
        · exact hL c' (by simp [hc'])
      · simp only [List.cons_append, List.cons.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        have hc₀n : c₀.NoMarks := hL c₀ (by simp)
        refine CTree.markPair_rerootIn_onto K c₀ hc₀n hc₀w hc₀ _ ?_
        rw [h1, show B ++ H :: (L₁ ++ c :: c₂) = (B ++ H :: L₁) ++ c :: c₂ by simp]
        refine MarkPairIn.child (B ++ H :: L₁) c₂ c hc fun c' hc' => ?_
        simp only [List.mem_append, List.mem_cons] at hc'
        rcases hc' with (hc' | rfl | hc') | hc'
        · exact hL c' (by simp [hc'])
        · exact hH
        · exact hL c' (by simp [hc'])
        · exact hL c' (by simp [hc'])

end Reroot

/-- **The lifted tree has its marks paired.** -/
theorem markPairIn_liftTree (K : StrandKit) {letters : List ℕ} {D : Type} [Fintype D] [DecidableEq D]
    (st : OState D) (v : VRec D) (c : D) (hno : v.tree.NoMarks) (hwf : v.tree.WF K letters)
    (hnd : v.tree.leaves.Nodup) (hl : st.S.left c ≠ v.root → st.cname (st.S.left c) ∈ v.tree.leaves)
    (hcn : st.cname (st.S.left c) ≠ markOne ∧ st.cname (st.S.left c) ≠ markTwo) :
    MarkPairIn (st.liftTree v c) := by
  unfold OState.liftTree
  split
  · exact MarkPairIn.node [] [v.tree] markOne markTwo (Or.inl ⟨rfl, rfl⟩) (by simp)
      (fun c' hc' => by simp only [List.nil_append, List.mem_singleton] at hc'; subst hc'; exact hno)
  · rename_i h
    exact CTree.markPair_substAt K (Or.inl ⟨rfl, rfl⟩) hcn v.tree hno hwf hnd (hl h)

theorem CTree.IsChain.leaves_wb {k : ℕ} {c : CTree} (h : c.IsChain k) : c.leaves = [k] := by
  induction h with
  | leaf => rfl
  | strip W a b c _ ih => simpa [CTree.leaves] using ih

/-- **The chain over the leaf of a corner is no chain over a mark.** -/
theorem CTree.IsChain.not_markChain {k : ℕ} {c : CTree} (h : c.IsChain k) (hk : k ≠ markOne ∧ k ≠ markTwo) :
    c.isMarkChain = false := by
  rw [CTree.isMarkChain, CTree.IsChain.leaves_wb h]
  simp [hk.1, hk.2]

/-! ## Re-rooting one vertex at a time -/

section Roots

variable {D : Type} [Fintype D] [DecidableEq D]

theorem VRec.mem_reroot_iff_wb (cname : D → ℕ) (v : VRec D) (r' x : D) :
    x ∈ (v.reroot cname r').root :: (v.reroot cname r').ds ↔ x ∈ v.root :: v.ds := by
  obtain ⟨j, hj⟩ := v.reroot_list cname r'
  rw [hj, List.mem_rotate]

theorem VRec.nodup_reroot_wb (cname : D → ℕ) (v : VRec D) (r' : D) (h : (v.root :: v.ds).Nodup) :
    ((v.reroot cname r').root :: (v.reroot cname r').ds).Nodup := by
  obtain ⟨j, hj⟩ := v.reroot_list cname r'
  rw [hj]; exact List.nodup_rotate.mpr h

theorem VRec.reroot_self_wb (cname : D → ℕ) (v : VRec D) (h : (v.root :: v.ds).Nodup) :
    v.reroot cname v.root = v :=
  v.reroot_of_not_mem cname _ (List.nodup_cons.mp h).1

/-- Re-rooting at a dart of the record or its root, as the white bigon chooses. -/
theorem VRec.reroot_ite_wb (cname : D → ℕ) (v : VRec D) (x : D) (h : (v.root :: v.ds).Nodup) :
    v.reroot cname (if x ∈ v.ds then x else v.root) = v.reroot cname (if x ∈ v.root :: v.ds then x else v.root) := by
  by_cases hx : x ∈ v.ds
  · rw [if_pos hx, if_pos (List.mem_cons_of_mem _ hx)]
  · rw [if_neg hx]
    by_cases hr : x ∈ v.root :: v.ds
    · rw [if_pos hr]
      rcases List.mem_cons.mp hr with e | e
      · rw [e]
      · exact absurd e hx
    · rw [if_neg hr]

/-- **Re-rooting at `d`, then at `φ d`, is the re-rooting of the white bigon**, when no vertex holds both. -/
theorem reroot_reroot_wbRooted (st : OState D) (d : D)
    (hdy : ∀ v ∈ st.verts, d ∈ v.root :: v.ds → SymPlGH.Decision.Even.Open.facePerm st.S d ∉ v.root :: v.ds)
    (hnd : ∀ v ∈ st.verts, (v.root :: v.ds).Nodup) :
    (st.reroot (fun v => if d ∈ v.ds then d else v.root)).reroot
      (fun v => if SymPlGH.Decision.Even.Open.facePerm st.S d ∈ v.ds then
        SymPlGH.Decision.Even.Open.facePerm st.S d else v.root) = st.wbRooted d := by
  set y := SymPlGH.Decision.Even.Open.facePerm st.S d
  unfold OState.wbRooted OState.reroot OState.withRecords
  simp only [List.map_map]
  congr 1
  refine List.map_congr_left fun v hv => ?_
  simp only [Function.comp_apply, wbRoots]
  show (v.reroot st.cname (if d ∈ v.ds then d else v.root)).reroot st.cname
    (if y ∈ (v.reroot st.cname (if d ∈ v.ds then d else v.root)).ds then y else
      (v.reroot st.cname (if d ∈ v.ds then d else v.root)).root) = _
  have hn := hnd v hv
  have hn₁ := VRec.nodup_reroot_wb st.cname v (if d ∈ v.ds then d else v.root) hn
  rw [VRec.reroot_ite_wb st.cname _ y hn₁, VRec.reroot_ite_wb st.cname v d hn]
  by_cases hd : d ∈ v.root :: v.ds
  · have hy : y ∉ v.root :: v.ds := hdy v hv hd
    rw [if_pos hd, if_neg (fun h => hy ((VRec.mem_reroot_iff_wb st.cname v _ y).mp h)), if_pos hd]
    exact VRec.reroot_self_wb st.cname _ (VRec.nodup_reroot_wb st.cname v d hn)
  · rw [if_neg hd, VRec.reroot_self_wb st.cname v hn, if_neg hd]

end Roots

end SymPlGH.Paper.Section14Record
