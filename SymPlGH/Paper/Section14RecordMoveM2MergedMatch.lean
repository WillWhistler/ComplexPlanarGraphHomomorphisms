module

public import SymPlGH.Paper.Section14RecordMoveM2MergedState
public import SymPlGH.Paper.Section14RecordMoveWBBareMerged

/-!
# The merged tree of the contraction matches the state (Lemma 14.8)

A record tree merged with the cleaned state tree matches the state tree (`matches_of_merged`). The merged tree of the
state after the contraction, its marks made trivial, cleans like the equality tensor of the strip through `Y` above
the cleaned re-rooted tree of `x`, beside that of `x'` (`m2_state_merged_clean`); with the normal form of the merged
tree of the record (`m2Raw_norm_merged`) the two match (`m2_merged_matches`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

/-- **A record tree merged with the cleaned state tree matches the state tree.** -/
theorem matches_of_merged {Kt : OpenKit} {s : Bool} {T t : CTree} (h : CTree.Merged t T.clean) :
    CTree.Matches Kt s T t := by
  refine ⟨?_, h⟩
  have h₂ := CTree.Merged.agrees Kt s h
  refine ⟨?_, ?_, fun p hp κ ℓ => ?_⟩
  · rw [← CTree.items_clean T]; exact h₂.1
  · rw [← CTree.word_clean _ T]; exact h₂.2.1
  · rw [← CTree.val_clean _ T p hp]; exact h₂.2.2 p hp κ ℓ

/-- The shape of the merged tree cleans through its two parts. -/
theorem clean_m2shape (W : Word) (a b : List ℕ) {A A' B B' : CTree} (hA : A.clean = A'.clean)
    (hB : B.clean = B'.clean) :
    (CTree.copy (.cons (.strip W a b A) (.cons B .nil))).clean =
      (CTree.copy (.cons (.strip W a b A') (.cons B' .nil))).clean := by
  simp only [CTree.clean_copy, CForest.clean_cons, CTree.clean_strip_congr W a b hA, hB]

/-- The marks of the merged tree are made trivial in its two parts. -/
theorem stripMarks_m2Tree (Y : Word) (ys y : List ℕ) (A B : CTree) :
    (m2Tree Y ys y A B).stripMarks = .copy (.cons (.strip Y ys.reverse y A.stripMarks) (.cons B.stripMarks .nil)) :=
  rfl

/-- **The merged tree matches**, from the match of the normal form with the cleaned shape and the cleaning of the
two parts of the state tree. -/
theorem m2_merged_matches {Kt : OpenKit} {s : Bool} {Y : Word} {ys y : List ℕ} {A B Zx Zx' t : CTree}
    {W : Word} {a b : List ℕ} (hW : Y = W) (ha : ys.reverse = a) (hb : y = b)
    (hA : A.stripMarks.clean = Zx.clean) (hB : B.stripMarks.clean = Zx'.clean)
    (hM : CTree.Merged t (CTree.copy (.cons (.strip W a b Zx) (.cons Zx' .nil))).clean) :
    CTree.Matches Kt s (m2Tree Y ys y A B).stripMarks t := by
  refine matches_of_merged ?_
  rw [stripMarks_m2Tree, hW, ha, hb, clean_m2shape W a b hA hB]
  exact hM

section State

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt] {st : OState Dt}

/-- The leaves of a root tree of an unmarked state are names of black corners, never marks. -/
theorem UInv.leaf_ne_mark (hu : UInv Kt letters decs PM st) {u : VRec Dt} (hu' : u ∈ st.verts) {k : ℕ}
    (hk : k ∈ u.tree.leaves) : k ≠ markOne ∧ k ≠ markTwo := by
  rw [CTree.leaves_eq_items, hu.items u hu'] at hk
  obtain ⟨x, hx, hxk⟩ := List.mem_filterMap.mp hk
  obtain ⟨y, -, hy⟩ : ∃ y ∈ u.ds, x ∈ st.cornerItems y := by simpa using hx
  unfold OState.cornerItems at hy
  split_ifs at hy with hb
  · simp only [List.mem_singleton] at hy
    subst hy
    simp only [Sum.getRight?_inr, Option.some.injEq] at hxk
    rw [← hxk]
    exact hu.cname_mark y hb
  · obtain ⟨n, rfl⟩ := hu.seg_legs y (by simpa using hb) x hy
    simp at hxk

/-- **A root record of the lift, re-rooted at a black dart, stripped and cleaned**: the cleaned tree of the old
record re-rooted at that dart (kept at the root). -/
theorem lift_reroot_clean (hu : UInv Kt letters decs PM st) {c : Dt} (hc : st.black c = false) {v : VRec Dt}
    (hv : v ∈ (st.liftAt c).verts) {y : Dt} (hyv : y ∈ v.root :: v.ds) (hy : st.black y = true) :
    ∃ u ∈ st.verts, y ∈ u.root :: u.ds ∧
      (v.reroot st.cname y).tree.stripMarks.clean =
        (if u.root = y then u.tree.clean else u.tree.clean.rerootIn (st.cname y) (.leaf (st.cname u.root))).clean := by
  obtain ⟨u, hu', rfl⟩ := List.mem_map.mp hv
  have hroot : (if c ∈ u.ds then (⟨u.root, u.ds, st.liftTree u c⟩ : VRec Dt) else u).root = u.root := by
    split_ifs <;> rfl
  have hds : (if c ∈ u.ds then (⟨u.root, u.ds, st.liftTree u c⟩ : VRec Dt) else u).ds = u.ds := by
    split_ifs <;> rfl
  have htree : (if c ∈ u.ds then (⟨u.root, u.ds, st.liftTree u c⟩ : VRec Dt) else u).tree =
      (if decide (c ∈ u.ds) then st.liftTree u c else u.tree) := by
    split_ifs <;> simp_all
  refine ⟨u, hu', by rwa [hroot, hds] at hyv, ?_⟩
  have hm₁ : markOne ∉ u.tree.leaves := fun h => (UInv.leaf_ne_mark hu hu' h).1 rfl
  have hm₂ : markTwo ∉ u.tree.leaves := fun h => (UInv.leaf_ne_mark hu hu' h).2 rfl
  have hcl : st.black (st.S.left c) = true := by
    unfold OState.black at hc ⊢
    rw [st.C.colour_at_next_vertex, hc]; rfl
  obtain ⟨hc₁, hc₂⟩ := hu.cname_mark _ hcl
  have hrootb : st.black u.root = true := hu.records.rootBlack (u.root, u.ds) (List.mem_map_of_mem hu')
  obtain ⟨hr₁, hr₂⟩ := hu.cname_mark _ hrootb
  have hnd : (u.root :: u.ds).Nodup := (hu.records.vertCycle (u.root, u.ds) (List.mem_map_of_mem hu')).2.1
  unfold VRec.reroot
  rw [hds, hroot]
  by_cases he : u.root = y
  · have hny : y ∉ u.ds := fun h => (List.nodup_cons.mp hnd).1 (he ▸ h)
    rw [if_neg hny, if_pos he, CTree.clean_clean, htree]
    exact OState.lifted_clean st u c hm₁ hm₂ hc₁ hc₂ _
  · have hyd : y ∈ u.ds := by
      rcases List.mem_cons.mp (by rwa [hroot, hds] at hyv) with h | h
      · exact absurd h.symm he
      · exact h
    rw [if_pos hyd, if_neg he]
    have hk : st.cname y ∈ u.tree.leaves := by
      rw [CTree.leaves_eq_items, hu.items u hu']
      refine List.mem_filterMap.mpr ⟨Sum.inr (st.cname y), List.mem_flatten.mpr
        ⟨_, List.mem_map_of_mem hyd, by simp [OState.cornerItems, hy]⟩, rfl⟩
    obtain ⟨hk₁, hk₂⟩ := hu.cname_mark y hy
    simp only [htree]
    exact OState.lifted_reroot_clean st u c hm₁ hm₂ (Ne.symm hk₁) (Ne.symm hk₂) hc₁ hc₂ hr₁ hr₂ hk _

end State

end SymPlGH.Paper.Section14Record
