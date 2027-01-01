module

public import SymPlGH.Paper.Section14RecordMoveShadedDenotesRunLegs
public import SymPlGH.Paper.Section14RecordMoveShadedCornersContent
public import SymPlGH.Paper.Section14RecordMoveShadedLeafInvCorner

/-!
# The legs of the entries of the faces away from the bigon after the shaded bigon (proof of Lemma 14.23)

An entry of a face of the record other than the two faces across the bigon, re-keyed, has the right shape
(`SbCorners.entry_ok`) and keeps no side of a removed crossing; so the steps of the normal forms keep its legs
(`Record.sb_entry_steps_legs`). It is the stretch on the edge of its dart, which the move keeps, then a run of a vertex tree
(`entry_delim`); neither reads a leg of the hanging trees of the bigon, so the re-keyed entry reads under the naming
after the move the legs it read before (`SbCorners.other_entry_legs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked
open Record

namespace Record

variable {K : RecordKit} {r : Record} (hI : RunInv K r) (d : ℕ) (h : SBShape r d)
include hI h

/-- **An entry of the right shape without removed crossings keeps its legs through the normal forms**, under the
program and the naming after the move. -/
theorem sb_entry_steps_legs (nm : Naming) (zpx zpy zLx zLy : List ℕ) {l : List RItem} (hl : r.SbEntryOK d l)
    (hfree : ∀ it ∈ l, it.key ∉ r.sbStubKeys d) :
    readingLegs (r.sb d).program (sbNaming r d nm zpx zpy zLx zLy) (NormStep.applyAll (r.sbParts d).steps l) =
      readingLegs (r.sb d).program (sbNaming r d nm zpx zpy zLx zLy) l := by
  obtain ⟨S, G, rfl, hS, hG⟩ := hl
  rw [NormStep.applyAll_append_items, readingLegs_append, readingLegs_append,
    (sb_untouched_clean hI d h hS).1]
  congr 1
  have hfG : ∀ it ∈ G, it.key ∉ r.sbStubKeys d := fun it hit => hfree it (List.mem_append_right _ hit)
  rcases hG with hG | ⟨c₁, c₂, hG⟩ | ⟨c₁, c₂, hG⟩
  · rw [(sb_untouched_clean hI d h hG).1]
  · exact Record.sb_x_run_legs hI d h nm zpx zpy zLx zLy (G := G) (c₁ := c₁) (c₂ := c₂) hG hfG
  · exact Record.sb_y_run_legs hI d h nm zpx zpy zLx zLy (G := G) (c₁ := c₁) (c₂ := c₂) hG hfG

end Record

section Legs

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {c : D}

theorem sb_stretchLegs_mem {d n : ℕ} (hI : RunInv K r) (hS : SBShape r d)
    (hn : n ∈ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I)) :
    ∃ s ∈ r.stretches, ubKeep r.graph d s.1 = false ∧ ∃ f ∈ s.2, n ∈ readingLegs r.program nm f.2.ritems := by
  obtain ⟨f, hf, hnf⟩ := List.mem_flatMap.mp hn
  obtain ⟨s, hs, hfs⟩ := List.mem_flatMap.mp (hS.removed.symm.subset hf)
  obtain ⟨hs', hk⟩ := List.mem_filter.mp hs
  have hft : f.2 ∈ r.rtrees := List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, hs', List.mem_map_of_mem hfs⟩)
  refine ⟨s, hs', by simpa using hk, f, hfs, ?_⟩
  rw [← RTree.legs_toCTree _ _ _ (hI.fit _ hft)]; exact hnf

/-- **The legs of a vertex tree are no legs of a hanging tree of the bigon.** -/
theorem sb_vertex_legs_not_JI (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    {d : ℕ} (hS : SBShape r d) {v : ℕ × RTree} (hv : v ∈ r.vertexTrees) {n : ℕ}
    (hn : n ∈ readingLegs r.program nm v.2.ritems) :
    n ∉ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I) := by
  intro hm
  obtain ⟨s, hs, -, f, hf, hnf⟩ := sb_stretchLegs_mem hI hS hm
  have nd := rtrees_legs_nodup hd hu hI
  unfold Record.rtrees at nd
  rw [List.flatMap_append] at nd
  refine (List.nodup_append.mp nd).2.2 n (List.mem_flatMap.mpr ⟨v.2, List.mem_map_of_mem hv, hn⟩) n
    (List.mem_flatMap.mpr ⟨f.2, List.mem_flatMap.mpr ⟨s, hs, List.mem_map_of_mem hf⟩, hnf⟩) rfl

/-- **The legs of a surviving hanging tree are no legs of a hanging tree of the bigon.** -/
theorem sb_kept_legs_not_JI (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    {d : ℕ} (hS : SBShape r d) {s : ℕ × List (Bool × RTree)} (hs : s ∈ r.stretches) (hk : ubKeep r.graph d s.1 = true)
    {f : Bool × RTree} (hf : f ∈ s.2) {n : ℕ} (hn : n ∈ readingLegs r.program nm f.2.ritems) :
    n ∉ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I) := by
  intro hm
  obtain ⟨s', hs', hk', f', hf', hnf'⟩ := sb_stretchLegs_mem hI hS hm
  have nd := rtrees_legs_nodup hd hu hI
  unfold Record.rtrees at nd
  rw [List.flatMap_append] at nd
  have nd₂ := (List.nodup_append.mp nd).2.1
  rw [List.flatMap_assoc] at nd₂
  have heq := eq_of_mem_flatMap_nodup_sl (fun s : ℕ × List (Bool × RTree) =>
    (s.2.map Prod.snd).flatMap fun t => readingLegs r.program nm t.ritems) _ nd₂ hs hs'
    (List.mem_flatMap.mpr ⟨f.2, List.mem_map_of_mem hf, hn⟩)
    (List.mem_flatMap.mpr ⟨f'.2, List.mem_map_of_mem hf', hnf'⟩)
  rw [heq, hk'] at hk
  cases hk

/-- **The items of the record after the move read the same legs on any extension of its program.** -/
theorem sb_legs_extend {K : RecordKit} {r : Record} (hI : RunInv K r) {d : ℕ} (hS : SBShape r d) (g : Naming)
    {ws' : WordProgram} (hws : ∃ m, ws' = (r.sb d).program ++ m) {l : List RItem}
    (hl : ∀ it ∈ l, it ∈ (r.sb d).allItems) : readingLegs ws' g l = readingLegs (r.sb d).program g l := by
  obtain ⟨m, rfl⟩ := hws
  unfold readingLegs
  refine List.flatMap_congr fun it hit => ?_
  unfold RItem.legs
  rw [WordProgram.word_append _ m ?_]
  obtain ⟨t, ht, hit'⟩ := List.mem_flatMap.mp (sb_itemsOfTrees hI hS it (hl it hit))
  exact (RTree.mem_ritems t (sb_trees_fine hI d t ht).1 it hit').2

/-- **The entries of the faces away from the bigon keep their legs** through the shaded bigon: each entry, re-keyed
and carried through the steps of the normal forms, reads under the naming after the move, on any extension of the
program after the move, the legs it read before. -/
theorem SbCorners.other_entry_legs (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (hs : StageInv K letters r) {d : ℕ} {e₀ : D} {pl : BBPlan D}
    (C : SbCorners K r nm e st c e₀ pl) (he₀ : (e e₀).val = r.graph.sbE₁ d) (hS : SBShape r d) (hFS : SBFaceShape r d)
    (hdc : d < r.graph.count) (hFd : r.graph.F d < r.graph.count)
    (hRR : ∀ x < r.graph.count, r.graph.R x < r.graph.count ∧ r.graph.R (r.graph.R x) = x)
    (hblk : ∀ i (hi : i < (NormStep.stubs (r.sbParts d).steps).length),
      CloseBlock (NormStep.stubs (r.sbParts d).steps)[i]
        (((NormStep.stubs (r.sbParts d).steps).take i).map Prod.fst) (r.sbReading₀ d))
    (zpx zpy zLx zLy : List ℕ) {ws' : WordProgram} (hws : ∃ m, ws' = (r.sb d).program ++ m)
    {i : ℕ} (hi : i < r.faces.length) (hi₁ : i ≠ Section14Record.faceOf r (r.graph.sbQ d))
    (hi₂ : i ≠ Section14Record.faceOf r (r.graph.sbP d))
    {l : List RItem} (hl : l ∈ (r.faces[i]).2.1) :
    readingLegs ws' (sbNaming r d nm zpx zpy zLx zLy) (NormStep.applyAll (r.sbParts d).steps (l.map (r.sbRR d))) =
      readingLegs r.program nm l := by
  set f := r.faces[i] with hfdef
  have hf : f ∈ r.faces := List.getElem_mem hi
  have hlen := hI.facesNodup.2.2 f hf
  obtain ⟨fds, R, reading, hm, hwhite⟩ := face_match_of_mem hd hu f hf
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl
  have hfi : r.faces.getD i ([], [], 0) = f := by rw [List.getD_eq_getElem _ _ hi]
  have hQ : f.1[k]'(by omega) ≠ r.graph.sbQ d := fun e' => hi₁ (sb_face_idx_unique hI.facesNodup.1 ([], [], 0)
    hi hFS.i₁_lt (by rw [hfi, ← e']; exact List.getElem_mem _) hFS.q_mem)
  have hP : f.1[k]'(by omega) ≠ r.graph.sbP d := fun e' => hi₂ (sb_face_idx_unique hI.facesNodup.1 ([], [], 0)
    hi hFS.i₂_lt (by rw [hfi, ← e']; exact List.getElem_mem _) hFS.p_mem)
  -- the items of the face among the old items of the other faces
  have hO : ∀ a ∈ f.2.1[k], a ∈ sbO r d := by
    intro a ha
    unfold sbO
    refine List.mem_flatMap.mpr ⟨r.faces.getD i ([], [], 0), List.mem_map.mpr ⟨i, ?_, rfl⟩, ?_⟩
    · simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]; exact ⟨hi, hi₁, hi₂⟩
    · rw [hfi]; exact List.mem_flatten.mpr ⟨_, List.getElem_mem _, ha⟩
  have hn := sb_rr_nodup hI hS hFS hdc hFd hRR
  rw [List.map_map] at hn
  have apart : ∀ a ∈ f.2.1[k], ∀ b ∈ sbB r d, (r.sbRR d a).keySide ≠ (r.sbRR d b).keySide := fun a ha b hb =>
    map_nodup_apart (g := RItem.keySide ∘ r.sbRR d) hn (hO a ha) hb
  have hB₁ : ∀ b ∈ r.sbE₁' d, b ∈ sbB r d := fun b hb => List.mem_flatten.mpr ⟨_, by simp, hb⟩
  have hB₂ : ∀ b ∈ r.sbE₂' d, b ∈ sbB r d := fun b hb => List.mem_flatten.mpr ⟨_, by simp, hb⟩
  have hav : ∀ a ∈ f.2.1[k], r.sbRR d a ∉ (r.sbE₁' d).map (r.sbRR d) ∧
      r.sbRR d a ∉ (r.sbE₂' d).map (r.sbRR d) := by
    intro a ha
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · obtain ⟨b, hb, e'⟩ := List.mem_map.mp hm
      exact apart a ha b (hB₁ b hb) (by rw [e'])
    · obtain ⟨b, hb, e'⟩ := List.mem_map.mp hm
      exact apart a ha b (hB₂ b hb) (by rw [e'])
  have hOK := C.entry_ok hd hu hI hs he₀ hS hFS hdc hFd hRR hf hm hwhite (by omega) hQ hP hav
  -- no side of a removed crossing among the items of the face
  have hfree : ∀ it ∈ (f.2.1[k]).map (r.sbRR d), it.key ∉ r.sbStubKeys d := by
    intro it hit hmem
    obtain ⟨x, hx, hxk⟩ := List.mem_map.mp hmem
    have hside := sb_entry_stub_side hI d hS hOK x hx it hit hxk.symm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hit
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨A, B', C', hrd, -, -⟩ := hblk j hj
    obtain ⟨y, hy, hyks⟩ : ∃ y ∈ r.sbReading₀ d, y.keySide = (r.sbRR d a).keySide := by
      rcases hs' : (r.sbRR d a).side with _ | s
      · rw [hs'] at hside; simp at hside
      · cases s
        · refine ⟨nearI (NormStep.stubs (r.sbParts d).steps)[j], by rw [hrd]; simp, ?_⟩
          simp [RItem.keySide, nearI, hs', hxk]
        · refine ⟨farI (NormStep.stubs (r.sbParts d).steps)[j], by rw [hrd]; simp, ?_⟩
          simp [RItem.keySide, farI, hs', hxk]
    unfold Record.sbReading₀ Record.faceReading at hy
    simp only [List.mem_flatten, List.mem_reverse, List.mem_map] at hy
    obtain ⟨_, ⟨l', hl', rfl⟩, hy⟩ := hy
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
    exact apart a ha b (List.mem_flatten.mpr ⟨l', hl', hb⟩) hyks.symm
  -- the entry after the move is an entry of a face of the record after the move
  have hall : ∀ it ∈ NormStep.applyAll (r.sbParts d).steps ((f.2.1[k]).map (r.sbRR d)), it ∈ (r.sb d).allItems := by
    intro it hit
    set f' := renumberFace (ubKeep r.graph d) (f.1, f.2.1.map fun e => NormStep.applyAll (r.sbParts d).steps
      (e.map (r.sbRR d)), f.2.2) with hf'
    have hf'mem : f' ∈ (r.sb d).faces := by
      have : f' ∈ r.sbOthers d := by
        unfold Record.sbOthers
        refine List.mem_map.mpr ⟨i, ?_, ?_⟩
        · simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]; exact ⟨hi, hi₁, hi₂⟩
        · simp only [List.getD_eq_getElem _ _ hi]; rfl
      rw [sb_faces]
      split
      · exact List.mem_cons_of_mem _ this
      · exact List.mem_append_left _ this
    exact List.mem_flatMap.mpr ⟨f', hf'mem, List.mem_flatten.mpr ⟨_, List.mem_map_of_mem (List.getElem_mem hk), hit⟩⟩
  rw [sb_legs_extend hI hS _ hws hall, Record.sb_entry_steps_legs hI d hS nm zpx zpy zLx zLy hOK hfree]
  -- the old legs
  have hallO : ∀ it ∈ f.2.1[k], it ∈ r.allItems := fun x hx =>
    List.mem_flatMap.mpr ⟨f, hf, List.mem_flatten.mpr ⟨_, List.getElem_mem hk, hx⟩⟩
  refine sb_old_legs hI d nm zpx zpy zLx zLy _ hallO fun n hn => ?_
  have hlt : ∀ i ∈ f.1, i < r.graph.count := fun i hi => hI.facesNodup.2.1 f hf i hi
  have hval := dartsOf_val_norm e f.1 hlt
  have hlenD : (dartsOf e f.1).length = f.1.length := by
    have := congrArg List.length hval; simpa using this
  obtain ⟨u, A, B, hu', -, tr, htr, G, hent, hDl⟩ := entry_delim hd hu hs hf hm hwhite k hk (by omega)
  have hw : (e (st.S.right ((dartsOf e f.1)[k]'(by omega)))).val = r.graph.R (f.1[k]'(by omega)) := by
    rw [hd.2.1.2.1]
    congr 1
    have h1 := List.getElem_of_eq hval (i := k) (by simp; omega)
    simpa using h1
  have hkeep := sb_keep_R hI d hFS hdc hFd hRR hf (List.getElem_mem _) hQ hP
  rw [hent, hw, readingLegs_append] at hn
  rcases List.mem_append.mp hn with hn | hn
  · obtain ⟨it, hit, hnit⟩ := List.mem_flatMap.mp hn
    unfold Record.stretchItems at hit
    cases hlk : r.stretches.lookup (r.graph.R (f.1[k]'(by omega))) with
    | none => rw [hlk] at hit; simp at hit
    | some ls =>
      rw [hlk] at hit
      obtain ⟨g, hg, hitg⟩ := List.mem_flatMap.mp hit
      exact sb_kept_legs_not_JI hd hu hI hS (mem_of_lookup' hlk) hkeep hg
        (List.mem_flatMap.mpr ⟨it, hitg, hnit⟩)
  · refine sb_vertex_legs_not_JI hd hu hI hS htr ?_
    obtain ⟨it, hit, hnit⟩ := List.mem_flatMap.mp hn
    exact List.mem_flatMap.mpr ⟨it, mem_ritems_of_delim hDl it hit, hnit⟩

end Legs

end SymPlGH.Paper.Section14Record
