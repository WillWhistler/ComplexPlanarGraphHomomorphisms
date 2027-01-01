module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedPreCover
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormRecInv

/-!
# The invariants of the steps at the start of the normal forms of the shaded bigon (proof of Lemma 14.23)

The trees before the normal forms refer to the program `sLL` of the strings of the move: the tree at `x` by
`Record.sb_pre_x`, the tree at `y` by the same argument (`Record.sb_pre_y₀`), the other trees by the program of the
record. Their keys are distinct and below the first fresh key, and the items of the faces away from the bigon,
re-rooted, lie below it. With the program of the move, which extends `sLL`, the record before the normal forms keeps
the invariants of the steps (`Record.sbW₀_stepInv`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

namespace Record

variable {r : Record} (hI : RunInv K r) (d : ℕ)
include hI

/-- **The new tree at `y` is fine for the program of the strings.** -/
theorem sb_pre_y₀ : (r.sbTy d).Fine (r.sbParts d).sLL.2 (r.sbS₀ d).2 := by
  obtain ⟨hextP, hBLL, -, hextL⟩ := Record.sb_sLL_spec hI d
  obtain ⟨⟨m₁, e₁⟩, -, -⟩ := Record.sb_sI_spec hI d
  obtain ⟨⟨m₂, e₂⟩, hBL, hLn⟩ := Record.sb_sL_spec hI d
  have hv : (r.sbParts d).vy.1.2.Fine r.program (r.sbKeyBound + r.sbKeyBound) :=
    rerootAt_fine r.graph _ _ (Record.fine_vertex hI _)
  have hy : (r.sbParts d).yg.Fine (r.sbParts d).sL.2 (2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length) := by
    refine ygR_fine (by omega) _ _ _ ?_ hLn fun f hf => ?_
    · intro κ hκ
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hκ
      have : i < (r.sbParts d).sL.1.length := List.mem_range.mp hi
      omega
    · exact (Record.sb_JI_fine hI d f hf).mono' hI.backward ⟨m₁ ++ m₂, by rw [e₂, e₁, List.append_assoc]⟩
        (by omega)
  exact RTree.fine_substCorner _ _ (hy.mono' hBL hextL le_rfl) _ (hv.mono' hI.backward hextP (by
    show r.sbKeyBound + r.sbKeyBound ≤ 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length; omega))

omit hI in
theorem sbTreesWith_mem {u w t : RTree} (ht : t ∈ r.sbTreesWith d u w) : t = u ∨ t = w ∨ t ∈ r.trees := by
  unfold sbTreesWith at ht
  rcases List.mem_append.mp ht with ht | ht
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
    rcases List.mem_or_eq_of_mem_set hv with hv | rfl
    · rcases List.mem_or_eq_of_mem_set hv with hv | rfl
      · exact .inr (.inr (List.mem_append_left _ (List.mem_map_of_mem hv)))
      · exact .inl rfl
    · exact .inr (.inl rfl)
  · obtain ⟨s, hs, ht⟩ := List.mem_flatMap.mp ht
    exact .inr (.inr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, (List.mem_filter.mp hs).1, ht⟩)))

/-- **The trees before the normal forms refer to the program of the strings.** -/
theorem sbPre_below : ∀ t ∈ r.sbPreTrees d, t.NodesBelow (r.sbParts d).sLL.2.length := by
  intro t ht
  obtain ⟨⟨more, hm⟩, -, -, -⟩ := Record.sb_sLL_spec hI d
  rcases sbTreesWith_mem d ht with rfl | rfl | ht
  · exact (Record.sb_pre_x hI d).1
  · exact (sb_pre_y₀ hI d).1
  · rw [hm]; exact RTree.nodesBelow_mono (by simp) t (hI.treesBelow t ht)

/-- The program of the move extends the program of the strings. -/
theorem sbF_program_sLL {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) :
    ∃ more, (r.sbF d ops).program = (r.sbParts d).sLL.2 ++ more := by
  obtain ⟨a, ea⟩ := (Record.sb_norm_x hI d shadedKit₀ false).grow
  obtain ⟨b', eb⟩ := (Record.sb_norm_y hI d shadedKit₀ false).grow
  obtain ⟨c, hc, -⟩ := sbF_program r d ops
  refine ⟨a ++ b' ++ c, ?_⟩
  rw [hc, Record.sb_program, eb, ea]
  simp

omit hI in
theorem item_lt_sbKeyBound {it : RItem} (hit : it ∈ r.allItems) : it.key < r.sbKeyBound := by
  unfold Record.sbKeyBound
  exact lt_foldr_max_succ _ _ (List.mem_append_right _ (List.mem_map_of_mem hit))

/-- **The record before the normal forms keeps the invariants of the steps.** -/
theorem sbW₀_stepInv {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) (h : SBShape r d) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (hK : K.DetachedLocal) (hF : Cat.FlatCat) (hcov : r.Covered Cat K) (hRB : Backward (r.sbF d ops).program) :
    Record.StepInv Cat K (r.sbR d ops) (treesState (r.sbPreTrees d) (r.sbS₀ d)) (r.sbPreFaces d) := by
  obtain ⟨hnd, hlt⟩ := Record.sbPre_keys h hI
  have hgrow : Record.ProgGrow r (r.sbR d ops) := by
    obtain ⟨⟨m, hm⟩, -⟩ := Record.sb_extends hI d
    obtain ⟨c, hc, -⟩ := sbF_program r d ops
    exact ⟨⟨m ++ c, by show (r.sbF d ops).program = _; rw [hc, hm, List.append_assoc]⟩, rfl, rfl, rfl, rfl, rfl⟩
  have E : Record.ExtOK Cat K r (r.sbR d ops) := ⟨hCat, hNew, hK, hI.growInv, hcov, hgrow⟩
  have hb := sbPre_below hI d
  have hc : ∀ c ∈ (treesState (r.sbPreTrees d) (r.sbS₀ d)).cross,
      c.1 < (treesState (r.sbPreTrees d) (r.sbS₀ d)).b ∧ c.2.1 < (treesState (r.sbPreTrees d) (r.sbS₀ d)).ws.length := by
    intro c hcm
    obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hcm
    refine ⟨hlt _ (List.mem_flatMap.mpr ⟨t, ht, RTree.crossT_keys t c hct⟩), ?_⟩
    exact RTree.crossKN_below t (hb t ht) (c.1, c.2.1) (by rw [← RTree.crossT_kn]; exact List.mem_map_of_mem hct)
  have hr : ∀ c ∈ (treesState (r.sbPreTrees d) (r.sbS₀ d)).reads,
      c.1 < (treesState (r.sbPreTrees d) (r.sbS₀ d)).b ∧ c.2.1 < (treesState (r.sbPreTrees d) (r.sbS₀ d)).ws.length := by
    intro c hcm
    obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hcm
    exact ⟨hlt _ (List.mem_flatMap.mpr ⟨t, ht, RTree.readouts_keys t c hct⟩), RTree.readKND_below t (hb t ht) c hct⟩
  have hle : r.program.length ≤ (treesState (r.sbPreTrees d) (r.sbS₀ d)).ws.length := by
    obtain ⟨⟨more, hm⟩, -, -, -⟩ := Record.sb_sLL_spec hI d
    show r.program.length ≤ (r.sbParts d).sLL.2.length
    rw [hm, List.length_append]; omega
  exact
    { pre := by
        obtain ⟨m, hm⟩ := sbF_program_sLL hI d ops
        exact ⟨m, hm⟩
      backward := hRB
      keysNd := sbPre_cross_keys_nodup hI h
      crossLt := hc
      readLt := hr
      itemsLt := by
        intro f hf its hits it hit
        unfold sbPreFaces at hf
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
        obtain ⟨its₀, hits₀, rfl⟩ := List.mem_map.mp hits
        obtain ⟨it₀, hit₀, rfl⟩ := List.mem_map.mp hit
        have hmem : it₀ ∈ r.allItems := by
          have hilt : i < r.faces.length := List.mem_range.mp (List.mem_filter.mp hi).1
          refine List.mem_flatMap.mpr ⟨r.faces.getD i ([], [], 0), ?_, List.mem_flatten.mpr ⟨its₀, hits₀, hit₀⟩⟩
          rw [List.getD_eq_getElem _ _ hilt]; exact List.getElem_mem hilt
        have hk := item_lt_sbKeyBound hmem
        have hbx : ∀ x ∈ (r.sbParts d).vx.2, x < r.sbKeyBound := by
          intro x hx
          have hxX := sbRerootAt_path r.graph r.sbKeyBound _ _ h.rootX x hx
          have hmem : (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2 ∈ r.trees := by
            rw [List.getD_eq_getElem _ _ h.ix_lt]
            simp only [Record.trees, List.mem_append, List.mem_map]
            exact .inl ⟨_, List.getElem_mem h.ix_lt, rfl⟩
          exact r.keys_lt_sbKeyBound _ hmem x hxX
        have key1 : ∀ (b : ℕ) (ks : List ℕ) (it : RItem), (it.reroot b ks).key = it.key ∨
            ((it.reroot b ks).key = b + it.key ∧ it.key ∈ ks) := by
          intro b ks it
          unfold RItem.reroot
          rcases it with ⟨κ, _ | _ | _, p⟩ <;> simp only <;> split_ifs with hh <;> simp [hh]
        show (r.sbRR d it₀).key < 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length
        unfold sbRR
        rcases key1 r.sbKeyBound (r.sbParts d).vy.2 it₀ with e₁ | ⟨e₁, -⟩ <;>
          rcases key1 r.sbKeyBound (r.sbParts d).vx.2 (it₀.reroot r.sbKeyBound (r.sbParts d).vy.2) with
            e₂ | ⟨e₂, hm⟩
        · rw [e₂, e₁]; omega
        · rw [e₂, e₁]; have := hbx _ (e₁ ▸ hm); omega
        · rw [e₂, e₁]; omega
        · rw [e₁] at hm; have := hbx _ hm; omega
      absentNew := E.absent_withState hF hRB (fun c h => (hc c h).2) (fun c h => (hr c h).2) hle }

end Record

end SymPlGH.Paper.Section14Record
