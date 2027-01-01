module

public import SymPlGH.Paper.Section14RecordMoveM2Merged

/-!
# The two neighbours in the normal form for the contraction (Lemma 14.8)

In the normal form of a state for M2 at `d` (`OState.m2Norm`), the record of the first neighbour is the old record of
the vertex of `b = R d` re-rooted at `ra = L⁻¹ b` (`OState.m2X_spec`), and the record of the second neighbour is the
old record of the vertex of `rc = R (L d)` re-rooted at `rc` (`OState.m2X'_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.Source

variable {D : Type} [Fintype D] [DecidableEq D] {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {st : OState D} (inv : StateInv Kt letters decs PM st) {d : D}
  (move : M2At st.S st.markedP d) (hd : st.black d = true)

include inv move hd in
/-- **The first neighbour in the normal form**: its old record re-rooted at `ra`. -/
theorem OState.m2X_spec : ∃ v ∈ st.verts, st.S.right d ∈ v.root :: v.ds ∧
    st.m2X d = v.reroot st.cname (st.S.left⁻¹ (st.S.right d)) := by
  obtain ⟨h₁, -, -⟩ := inv.m2_picks move hd
  have mem : st.m2X d ∈ (st.m2Rerooted d).verts.filter (recordHas (st.S.right d)) := by
    rw [h₁]; exact List.mem_cons_self
  obtain ⟨hm, hb⟩ := List.mem_filter.mp mem
  obtain ⟨v, hv, e⟩ := m2_rerooted_mem hm
  rw [e, VRec.reroot_has] at hb
  have hb' : st.S.right d ∈ v.root :: v.ds := by simpa [recordHas] using hb
  refine ⟨v, hv, hb', ?_⟩
  rw [e]
  unfold m2Roots
  rw [if_pos hb']

include inv move hd in
/-- **The second neighbour in the normal form**: its old record re-rooted at `rc`. -/
theorem OState.m2X'_spec : ∃ v ∈ st.verts, st.S.right (st.S.left d) ∈ v.root :: v.ds ∧
    st.m2X' d = v.reroot st.cname (st.S.right (st.S.left d)) := by
  obtain ⟨-, -, h₃⟩ := inv.m2_picks move hd
  have mem : st.m2X' d ∈ (st.m2Rest₂ d).filter (recordHas (st.S.right (st.S.left d))) := by
    rw [h₃]; exact List.mem_cons_self
  obtain ⟨hm₂, hc⟩ := List.mem_filter.mp mem
  have hm : st.m2X' d ∈ (st.m2Rerooted d).verts :=
    (List.mem_filter.mp (List.mem_filter.mp hm₂).1).1
  obtain ⟨v, hv, e⟩ := m2_rerooted_mem hm
  rw [e, VRec.reroot_has] at hc
  have hc' : st.S.right (st.S.left d) ∈ v.root :: v.ds := by simpa [recordHas] using hc
  have hnb : st.S.right d ∉ v.root :: v.ds := fun hb =>
    move.2.2 (inv.record_sameCycle hv (by simpa [recordHas] using hb) (by simpa [recordHas] using hc'))
  refine ⟨v, hv, hc', ?_⟩
  rw [e]
  unfold m2Roots
  rw [if_neg hnb, if_pos hc']

/-! ## A lifted tree re-rooted, stripped and cleaned -/

/-- A leaf other than the marks stays a leaf when the marks are made trivial. -/
theorem CTree.mem_leaves_stripMarks {t : CTree} {k : ℕ} (h₁ : markOne ≠ k) (h₂ : markTwo ≠ k) (hk : k ∈ t.leaves) :
    k ∈ t.stripMarks.leaves := by
  unfold CTree.stripMarks
  exact (CTree.mem_leaves_substAt _ _ _ h₂ _).2 (Or.inl ((CTree.mem_leaves_substAt _ _ _ h₁ _).2 (Or.inl hk)))

mutual
/-- A leaf substituted by a tree holding it is still a leaf. -/
theorem CTree.mem_leaves_substAt_self (k : ℕ) (S : CTree) (hS : k ∈ S.leaves) :
    ∀ t : CTree, k ∈ t.leaves → k ∈ (t.substAt k S).leaves
  | .copy cs, h => by
    simpa [CTree.substAt, CTree.leaves] using CForest.mem_leaves_substAt_self k S hS cs (by simpa [CTree.leaves] using h)
  | .strip _ _ _ c, h => by
    simpa [CTree.substAt, CTree.leaves] using CTree.mem_leaves_substAt_self k S hS c (by simpa [CTree.leaves] using h)
  | .decoder _ _, h => by simp [CTree.leaves] at h
  | .leaf j, h => by
    have : k = j := by simpa [CTree.leaves] using h
    subst this
    simpa [CTree.substAt] using hS

theorem CForest.mem_leaves_substAt_self (k : ℕ) (S : CTree) (hS : k ∈ S.leaves) :
    ∀ cs : CForest, k ∈ cs.leaves → k ∈ (cs.substAt k S).leaves
  | .nil, h => by simp [CForest.leaves] at h
  | .cons t rest, h => by
    simp only [CForest.leaves, List.mem_append, CForest.substAt] at h ⊢
    rcases h with h | h
    · exact Or.inl (CTree.mem_leaves_substAt_self k S hS t h)
    · exact Or.inr (CForest.mem_leaves_substAt_self k S hS rest h)
end

/-- A leaf of a root tree stays a leaf of the lifted tree. -/
theorem OState.mem_leaves_liftTree (st : OState D) (u : VRec D) (c : D) {k : ℕ} (hk : k ∈ u.tree.leaves) :
    k ∈ (st.liftTree u c).leaves := by
  unfold OState.liftTree
  split_ifs
  · simp [CTree.leaves, CForest.leaves, hk]
  · by_cases hkk : st.cname (st.S.left c) = k
    · subst hkk
      exact CTree.mem_leaves_substAt_self _ _ (by simp [CTree.leaves, CForest.leaves]) _ hk
    · exact (CTree.mem_leaves_substAt _ _ _ hkk _).2 (Or.inl hk)

/-- **A root tree, lifted or not, re-rooted at a leaf, with its marks made trivial, cleans as the old cleaned tree
re-rooted.** -/
theorem OState.lifted_reroot_clean (st : OState D) (u : VRec D) (c : D) {k cr : ℕ}
    (h₁ : markOne ∉ u.tree.leaves) (h₂ : markTwo ∉ u.tree.leaves) (hk₁ : markOne ≠ k) (hk₂ : markTwo ≠ k)
    (hc₁ : st.cname (st.S.left c) ≠ markOne) (hc₂ : st.cname (st.S.left c) ≠ markTwo)
    (hr₁ : cr ≠ markOne) (hr₂ : cr ≠ markTwo) (hk : k ∈ u.tree.leaves) (lifted : Bool) :
    (((if lifted then st.liftTree u c else u.tree).rerootIn k (.leaf cr)).stripMarks).clean =
      (u.tree.clean.rerootIn k (.leaf cr)).clean := by
  have hkL : k ∈ (if lifted then st.liftTree u c else u.tree).leaves := by
    split_ifs
    · exact st.mem_leaves_liftTree u c hk
    · exact hk
  have hleaf : (CTree.leaf cr).stripMarks = .leaf cr := by
    simp only [CTree.stripMarks, CTree.substAt, if_neg hr₁, if_neg hr₂]
  rw [CTree.stripMarks_rerootIn k hk₁ hk₂ _ _ hkL, hleaf,
    CTree.clean_rerootIn k _ _ (CTree.mem_leaves_stripMarks hk₁ hk₂ hkL)]
  have hs : (if lifted then st.liftTree u c else u.tree).stripMarks.clean = u.tree.clean := by
    split_ifs
    · exact liftTree_stripMarks_clean st u c h₁ h₂ hc₁ hc₂
    · rw [CTree.stripMarks_of_not h₁ h₂]
  rw [hs]
  rfl

/-- The same without re-rooting. -/
theorem OState.lifted_clean (st : OState D) (u : VRec D) (c : D)
    (h₁ : markOne ∉ u.tree.leaves) (h₂ : markTwo ∉ u.tree.leaves)
    (hc₁ : st.cname (st.S.left c) ≠ markOne) (hc₂ : st.cname (st.S.left c) ≠ markTwo) (lifted : Bool) :
    ((if lifted then st.liftTree u c else u.tree).stripMarks).clean = u.tree.clean := by
  split_ifs
  · exact liftTree_stripMarks_clean st u c h₁ h₂ hc₁ hc₂
  · rw [CTree.stripMarks_of_not h₁ h₂]

end SymPlGH.Decision.Even.Open
