module

public import SymPlGH.Paper.Section14RecordMoveShadedCoarseRuns
public import SymPlGH.Paper.Section14RecordMoveShadedFacesItems
public import SymPlGH.Paper.Section14RecordMoveShadedFacesContent
public import SymPlGH.Paper.Section14RecordMoveShadedFacesReading

/-!
# The legs of a run of a grafted tree after the shaded bigon (proof of Lemma 14.23)

A run of the tree of `x` or `y` with its graft, before its normal form, that holds no side of a removed crossing,
read under the naming after the move, carried through the steps of the two normal forms, reads the same legs
(`Record.sb_x_run_legs`, `Record.sb_y_run_legs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

namespace Record

variable {K : RecordKit} {r : Record} (hI : RunInv K r) (d : ℕ) (h : SBShape r d)
include hI h

/-- **A run of the grafted tree of `x` without removed crossings keeps its legs through the normal forms.** -/
theorem sb_x_run_legs (nm : Naming) (zpx zpy zLx zLy : List ℕ) {c₁ c₂ : Option ℕ} {G : List RItem}
    (hG : Delim c₁ c₂ G (r.sbTx d).citems) (hfree : ∀ it ∈ G, it.key ∉ r.sbStubKeys d) :
    readingLegs (r.sb d).program (sbNaming r d nm zpx zpy zLx zLy) (NormStep.applyAll (r.sbParts d).steps G) =
      readingLegs (r.sb d).program (sbNaming r d nm zpx zpy zLx zLy) G := by
  set t := RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2 with ht
  set s : WordProgram × ℕ := ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length) with hs
  set nm₀ := sbNaming₀ r d nm zpx zpy zLx zLy with hnm₀
  have hdead : r.sbStubKeys d = (t.deadCross ++ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d))
      (r.sbParts d).yg (r.sbParts d).vy.1.2).deadCross).map Prod.fst := by
    unfold Record.sbStubKeys; rw [sb_stubs_dead]
  have hf := Record.sb_pre_x hI d
  have hfy := Record.sb_pre_y hI d
  have hknd := List.nodup_append.mp (sb_pre_keys_nodup hI d h)
  have hylt := sb_y_keys_lt hI d h
  have hB := (Record.sb_sLL_spec hI d).2.1
  obtain ⟨hIC, hmem⟩ := RTree.norm_run_kept shadedKit₀ t s hB hf.1 hf.2.1 hf.2.2 (sb_pre_x_keys hI h).1 nm₀ hG
  have sx := RTree.norm_spec shadedKit₀ false t s hB hf.1 hf.2.1 hf.2.2
  have hnxe : t.norm s = (r.sbParts d).nx := rfl
  rw [hnxe] at hIC hmem sx
  have hGi := mem_ritems_of_delim hG
  have hGk : ∀ it ∈ G, it.key ∈ t.keys := fun it hit => RTree.key_mem_of_ritems_norm _ it (hGi it hit)
  set G' := NormStep.applyAll (r.sbParts d).nx.2.2 G with hG'
  have hG'i : ∀ it ∈ G', it ∈ (r.sbParts d).nx.1.ritems := fun it hit => mem_ritems_of_citems (hmem it hit)
  have hG'k : ∀ it ∈ G', it.key < (r.sbParts d).nx.2.1.2 := fun it hit =>
    sx.2.2.1 _ (RTree.key_mem_of_ritems_norm _ it (hG'i it hit))
  have e1 : G.filter (fun it => decide (it.key ∉ t.deadCross.map Prod.fst)) = G := by
    refine List.filter_eq_self.mpr fun it hit => ?_
    simp only [decide_eq_true_eq]
    intro hm
    exact hfree it hit (by rw [hdead, List.map_append]; exact List.mem_append_left _ hm)
  have e2 : NormStep.applyAll (r.sbParts d).steps G = G' := by
    unfold SBParts.steps
    rw [NormStep.applyAll_append]
    refine applyAll_of_free fun it hit x hx hr => ?_
    obtain ⟨nxk, -⟩ := RTree.norm_keys_sub t s
    rw [hnxe] at nxk
    have hk := RTree.key_mem_of_ritems_norm _ it (hG'i it hit)
    rcases RTree.norm_reads (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg
      (r.sbParts d).vy.1.2) (r.sbParts d).nx.2.1 (sb_pre_y_keys hI h).1 hfy.2.1 x hx it.key hr with h₁ | h₁
    · rcases nxk it.key hk with h₂ | h₂
      · exact hknd.2.2 _ h₂ _ h₁ rfl
      · have := hylt _ h₁; have hs2 : s.2 = 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length := rfl; omega
    · have := hG'k it hit
      exact absurd h₁ (by omega)
  obtain ⟨-, hL⟩ := ICoarse.eq hIC
  rw [e1] at hL
  rw [e2]
  have hy := Record.sb_norm_y hI d shadedKit₀ false
  obtain ⟨mny, hmny⟩ := hy.grow
  have lhs : readingLegs (r.sb d).program (sbNaming r d nm zpx zpy zLx zLy) G' =
      readingLegs (r.sbParts d).nx.2.1.1 (normNaming (r.sbParts d).nx.2.2 nm₀) G' := by
    refine readingLegs_congr G' fun it hit => ⟨?_, ?_⟩
    · unfold sbNaming
      rw [SBParts.steps, normNaming_append, hy.naming _ it.key (.inl (hG'k it hit))]
    · rw [Record.sb_program, hmny]
      exact WordProgram.word_append _ _ (RTree.mem_ritems _ sx.2.1 it (hG'i it hit)).2
  obtain ⟨more, hmore⟩ := sb_program_grow_sLL hI d
  have rhs : readingLegs (r.sbParts d).sLL.2 nm₀ G =
      readingLegs (r.sb d).program (sbNaming r d nm zpx zpy zLx zLy) G := by
    refine (readingLegs_congr G fun it hit => ⟨?_, ?_⟩).symm
    · exact sbNaming_low hI d nm zpx zpy zLx zLy (hf.2.1 _ (hGk it hit))
    · rw [hmore]
      exact WordProgram.word_append _ _ (RTree.mem_ritems _ hf.1 it (hGi it hit)).2
  rw [lhs, hL, rhs]

/-- **A run of the grafted tree of `y` without removed crossings keeps its legs through the normal forms.** -/
theorem sb_y_run_legs (nm : Naming) (zpx zpy zLx zLy : List ℕ) {c₁ c₂ : Option ℕ} {G : List RItem}
    (hG : Delim c₁ c₂ G (r.sbTy d).citems) (hfree : ∀ it ∈ G, it.key ∉ r.sbStubKeys d) :
    readingLegs (r.sb d).program (sbNaming r d nm zpx zpy zLx zLy) (NormStep.applyAll (r.sbParts d).steps G) =
      readingLegs (r.sb d).program (sbNaming r d nm zpx zpy zLx zLy) G := by
  set t := RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2 with ht
  set nm₀ := sbNaming₀ r d nm zpx zpy zLx zLy with hnm₀
  set nm₁ := normNaming (r.sbParts d).nx.2.2 nm₀ with hnm₁
  have hdead : r.sbStubKeys d = ((RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg
      (r.sbParts d).vx.1.2).deadCross ++ t.deadCross).map Prod.fst := by
    unfold Record.sbStubKeys; rw [sb_stubs_dead]
  have hf := Record.sb_pre_x hI d
  have hfy := Record.sb_pre_y hI d
  have hknd := List.nodup_append.mp (sb_pre_keys_nodup hI d h)
  have hylt := sb_y_keys_lt hI d h
  have hokx := Record.sb_norm_x hI d shadedKit₀ false
  obtain ⟨hIC, hmem⟩ := RTree.norm_run_kept shadedKit₀ t (r.sbParts d).nx.2.1 hokx.backward hfy.1 hfy.2.1
    hfy.2.2 (sb_pre_y_keys hI h).1 nm₁ hG
  have hnye : t.norm (r.sbParts d).nx.2.1 = (r.sbParts d).ny := rfl
  rw [hnye] at hIC hmem
  have hGi := mem_ritems_of_delim hG
  have hGk : ∀ it ∈ G, it.key ∈ t.keys := fun it hit => RTree.key_mem_of_ritems_norm _ it (hGi it hit)
  set G' := NormStep.applyAll (r.sbParts d).ny.2.2 G with hG'
  have e1 : G.filter (fun it => decide (it.key ∉ t.deadCross.map Prod.fst)) = G := by
    refine List.filter_eq_self.mpr fun it hit => ?_
    simp only [decide_eq_true_eq]
    intro hm
    exact hfree it hit (by rw [hdead, List.map_append]; exact List.mem_append_right _ hm)
  have e2 : NormStep.applyAll (r.sbParts d).steps G = G' := by
    unfold SBParts.steps
    rw [NormStep.applyAll_append, applyAll_of_free (s := (r.sbParts d).nx.2.2) fun it hit x hx hr => ?_]
    have hk := hGk it hit
    rcases RTree.norm_reads (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg
      (r.sbParts d).vx.1.2) ((r.sbParts d).sLL.2, (2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length))
      (sb_pre_x_keys hI h).1 hf.2.1 x hx it.key hr with h₁ | h₁
    · exact hknd.2.2 _ h₁ _ hk rfl
    · have := hylt _ hk; simp at h₁; omega
  obtain ⟨-, hL⟩ := ICoarse.eq hIC
  rw [e1] at hL
  rw [e2]
  have lhs : readingLegs (r.sb d).program (sbNaming r d nm zpx zpy zLx zLy) G' =
      readingLegs (r.sbParts d).ny.2.1.1 (normNaming (r.sbParts d).ny.2.2 nm₁) G' := by
    refine readingLegs_congr G' fun it _ => ⟨?_, ?_⟩
    · unfold sbNaming; rw [SBParts.steps, normNaming_append]
    · rw [Record.sb_program]
  obtain ⟨more, hmore⟩ := Record.sb_program_grow_nx hI d
  have rhs : readingLegs (r.sbParts d).nx.2.1.1 nm₁ G =
      readingLegs (r.sb d).program (sbNaming r d nm zpx zpy zLx zLy) G := by
    refine (readingLegs_congr G fun it hit => ⟨?_, ?_⟩).symm
    · have hk := hylt _ (hGk it hit)
      rw [sbNaming_low hI d nm zpx zpy zLx zLy (by have := hokx.keys; omega)]
      exact (hokx.naming nm₀ it.key (.inl hk)).symm
    · rw [hmore]
      exact WordProgram.word_append _ _ (RTree.mem_ritems _ hfy.1 it (hGi it hit)).2
  rw [lhs, hL, rhs]

end Record

end SymPlGH.Paper.Section14Record
