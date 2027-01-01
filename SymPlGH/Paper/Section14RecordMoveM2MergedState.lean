module

public import SymPlGH.Paper.Section14RecordMoveM2MergedCore

/-!
# The re-rooted trees of the two neighbours match the state (Lemma 14.8)

The tree that the record finds at a black dart (the vertex of a neighbour), re-rooted there, is merged with the
cleaned tree of the vertex record of the state re-rooted there (`M2Run.rerootAt_merged`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r : Record} {nm : Naming} {st : OState Dt} {d : ℕ}

theorem le_foldr_max' : ∀ {l : List ℕ} {x : ℕ}, x ∈ l → x ≤ l.foldr max 0
  | [], _, h => absurd h List.not_mem_nil
  | y :: l, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (le_foldr_max' h).trans (le_max_right _ _)

/-- The keys of the trees lie below the key bound. -/
theorem keys_lt_keyBound' {r : Record} {t : RTree} (ht : t ∈ r.rtrees) {κ : ℕ} (hκ : κ ∈ t.keys) :
    κ < r.keyBound := by
  have : κ ∈ r.usedKeys := List.mem_append_left _ (List.mem_flatMap.mpr ⟨t, ht, hκ⟩)
  have := le_foldr_max' this
  unfold Record.keyBound
  omega

/-- **The tree found at a black dart, re-rooted there, is merged with the cleaned state tree re-rooted there.** -/
theorem M2Run.rerootAt_merged (hu : UInv Kt letters decs PM st) (R : M2Run Kt K letters decs PM r nm d st)
    {y : Dt} (hy : st.black y = true) :
    ∃ u ∈ st.verts, y ∈ u.root :: u.ds ∧
      CTree.Merged ((r.rerootAt r.keyBound (R.e y)).toCTree r.program (rerootNaming nm r.keyBound))
        (if u.root = y then u.tree.clean else u.tree.clean.rerootIn (st.cname y) (.leaf (st.cname u.root))) := by
  obtain ⟨u, hu', hyu, hmem, hroot, hM⟩ := R.treeAt_spec hu y
  refine ⟨u, hu', hyu, ?_⟩
  have hkeys : ∀ κ ∈ (r.treeAt (R.e y)).2.keys, κ < r.keyBound := fun κ hκ =>
    keys_lt_keyBound' (List.mem_append_left _ (List.mem_map_of_mem hmem)) hκ
  have hrootb : st.black u.root = true := hu.records.rootBlack (u.root, u.ds) (List.mem_map_of_mem hu')
  unfold Record.rerootAt
  by_cases he : u.root = y
  · have h1 : (r.treeAt (R.e y)).1 = (R.e y).val := by rw [← hroot, he]
    rw [if_pos h1, if_pos he, RTree.toCTree_congr r.program nm (rerootNaming nm r.keyBound) _
      (fun κ hκ => rerootNaming_lt nm (hkeys κ hκ))]
    exact hM.2
  · have h1 : (r.treeAt (R.e y)).1 ≠ (R.e y).val := fun h =>
      he (R.e.injective (Fin.ext (by rw [hroot, h])))
    rw [if_neg h1, if_neg he]
    have hk := R.corner_in hu hy h1
    have hcr : r.graph.cornerNames.getD (r.treeAt (R.e y)).1 0 = st.cname u.root := by
      rw [← hroot, R.hN u.root hrootb]
    have hcy : r.graph.cornerNames.getD (R.e y) 0 = st.cname y := (R.hN y hy).symm
    rw [hcr]
    rw [hcy] at hk ⊢
    exact RTree.merged_rerootIn r.program nm r.keyBound (st.cname y) _ (.corner (st.cname u.root)) _ _ hkeys hk
      hM.2 (.leaf _)

end SymPlGH.Paper.Section14Record
