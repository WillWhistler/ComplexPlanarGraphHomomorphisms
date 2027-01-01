module

public import SymPlGH.Paper.Section14RecordMoveShadedCornersCases
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedPreCover

/-!
# The removed crossings are read by no face away from the bigon (proof of Lemma 14.23)

The crossings that the normal forms of the shaded bigon remove (`NormStep.stubs`) are sides of the merged reading,
standing there in blocks (`SbAt.blocks`). An item of an entry of a face other than the two across the bigon, re-keyed
for the move, has a key apart from every item of the merged reading; an item with the key of a removed crossing would
be a side of it (`Record.sb_entry_stub_side`), hence an item of the merged reading. So no such item has the key of a
removed crossing (`SbCorners.preFaces_stubFree`). The removed keys lie below the first fresh key of the normal forms,
being keys of the trees before them; so the removals of the steps of the two normal forms are read by none of the faces
away from the bigon (`SbCorners.preFaces_stubsUnread`, `SbAt.preFaces_stubsUnread`), whichever face across the bigon
is the outer face.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked
open Record

section Stubs

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {c : D}

/-- **No item of a face away from the bigon, re-keyed, has the key of a removed crossing.** -/
theorem SbCorners.preFaces_stubFree (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st)
    (hI : RunInv K r) (hs : StageInv K letters r) {d : ℕ} {e₀ : D} {pl : BBPlan D}
    (C : SbCorners K r nm e st c e₀ pl) (he₀ : (e e₀).val = r.graph.sbE₁ d) (hS : SBShape r d)
    (hFS : SBFaceShape r d) (hdc : d < r.graph.count) (hFd : r.graph.F d < r.graph.count)
    (hRR : ∀ x < r.graph.count, r.graph.R x < r.graph.count ∧ r.graph.R (r.graph.R x) = x)
    (hblk : ∀ i (hi : i < (NormStep.stubs (r.sbParts d).steps).length),
      CloseBlock (NormStep.stubs (r.sbParts d).steps)[i]
        (((NormStep.stubs (r.sbParts d).steps).take i).map Prod.fst) (r.sbReading₀ d)) :
    ∀ g ∈ r.sbPreFaces d, ∀ its ∈ g.2.1, ∀ it ∈ its, it.key ∉ r.sbStubKeys d := by
  intro f' hf' its hits
  unfold Record.sbPreFaces at hf'
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf'
  unfold Record.sbOtherIdx at hi
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hi
  obtain ⟨hi, hi₁, hi₂⟩ := hi
  have hfi : r.faces.getD i ([], [], 0) = r.faces[i] := List.getD_eq_getElem _ _ hi
  rw [hfi] at hits
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hits
  set f := r.faces[i] with hfdef
  have hf : f ∈ r.faces := List.getElem_mem hi
  have hlen := hI.facesNodup.2.2 f hf
  obtain ⟨fds, R, reading, hm, hwhite⟩ := face_match_of_mem hd hu f hf
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl
  have hQ : f.1[k]'(by omega) ≠ r.graph.sbQ d := fun e' => hi₁ (sb_face_idx_unique hI.facesNodup.1 ([], [], 0)
    hi hFS.i₁_lt (by rw [hfi, ← e']; exact List.getElem_mem _) hFS.q_mem)
  have hP : f.1[k]'(by omega) ≠ r.graph.sbP d := fun e' => hi₂ (sb_face_idx_unique hI.facesNodup.1 ([], [], 0)
    hi hFS.i₂_lt (by rw [hfi, ← e']; exact List.getElem_mem _) hFS.p_mem)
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

/-- **The removals of the normal forms are read by no face away from the bigon**, their keys lying below the first
fresh key. -/
theorem SbCorners.preFaces_stubsUnread (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st)
    (hI : RunInv K r) (hs : StageInv K letters r) {d : ℕ} {e₀ : D} {pl : BBPlan D}
    (C : SbCorners K r nm e st c e₀ pl) (he₀ : (e e₀).val = r.graph.sbE₁ d) (hS : SBShape r d)
    (hFS : SBFaceShape r d) (hdc : d < r.graph.count) (hFd : r.graph.F d < r.graph.count)
    (hRR : ∀ x < r.graph.count, r.graph.R x < r.graph.count ∧ r.graph.R (r.graph.R x) = x)
    (hblk : ∀ i (hi : i < (NormStep.stubs (r.sbParts d).steps).length),
      CloseBlock (NormStep.stubs (r.sbParts d).steps)[i]
        (((NormStep.stubs (r.sbParts d).steps).take i).map Prod.fst) (r.sbReading₀ d)) :
    StubsUnread (r.sbStepsT d) (r.sbS₀ d).2 (r.sbPreFaces d) := by
  intro key p inv hx
  have hm : (key, p, inv) ∈ NormStep.stubs (r.sbParts d).steps := by
    rw [← Record.sbStepsT_step]
    exact List.mem_filterMap.mpr ⟨NormStep.stub key p inv,
      List.mem_map.mpr ⟨TStep.stub key p inv, hx, rfl⟩, rfl⟩
  have hkey : key ∈ r.sbStubKeys d := List.mem_map_of_mem (f := Prod.fst) hm
  refine ⟨?_, fun g hg its hits it hit e' => ?_⟩
  · have hlt := (Record.sbPre_keys hS hI).2
    rw [Record.sb_stubs_dead] at hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hlt key (List.mem_flatMap.mpr ⟨r.sbTx d, Record.sbTx_mem_pre hS,
        RTree.mem_deadCross_keys (List.mem_map_of_mem (f := Prod.fst) hm)⟩)
    · exact hlt key (List.mem_flatMap.mpr ⟨r.sbTy d, Record.sbTy_mem_pre hS,
        RTree.mem_deadCross_keys (List.mem_map_of_mem (f := Prod.fst) hm)⟩)
  · exact C.preFaces_stubFree hd hu hI hs he₀ hS hFS hdc hFd hRR hblk g hg its hits it hit (e' ▸ hkey)

end Stubs

namespace SbAt

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {d : ℕ} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c e₀ : D}

/-- **The removals of the normal forms are read by no face away from the bigon**, at a record of the run where the
shaded bigon applies. -/
theorem preFaces_stubsUnread (h : SbAt Kt K letters decs PM r d nm e st ds c e₀) :
    StubsUnread (r.sbStepsT d) (r.sbS₀ d).2 (r.sbPreFaces d) := by
  obtain ⟨k, hv⟩ := h.valid
  exact (h.bigonCorners hv).preFaces_stubsUnread h.den h.uinv h.run h.stage h.dart h.shape h.faceShape h.lt h.F_lt
    h.RR h.blocks

end SbAt

end SymPlGH.Paper.Section14Record
