module

public import SymPlGH.Paper.Section14RecordMoveShadedFacesReading

/-!
# A face of the state through a face of the record, listed to end at a dart (proof of Lemma 14.23)

For any face of the state that a face of the record matches (an inner white face or the outer face), listed from
some dart to end at the dart `x`: the record's face of the number of `x`, listed to end there, reads the state's
reading so listed (`fm_endAt`), by its parts (`fm_block`); its last entry starts with the stretch of the edge of `x`
(`fm_last_prefix`) and reads the fringe of that edge and the corner before `x` (`fm_last`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt]
  [DecidableEq Dt] {e : Dt ≃ Fin r.graph.count} {st : OState Dt}

/-- **A matched face listed to end at a dart** reads, on the record's face listed to end there, the state's reading
so listed. -/
theorem fm_endAt (hd : DenotesE Kt K r nm e st) (hI : RunInv K r) {f : List ℕ × List (List RItem) × ℕ}
    (hf : f ∈ r.faces) {fds : List Dt} {R : List ℕ → ℂ} {rd : List SymPlGH.Decision.Even.Open.Item}
    (hm : FaceMatch K r nm e st.frame.dc.entry st.ltr f fds R rd)
    {Wds : List Dt} (hW : ∃ j, Wds = fds.rotate j) {x : Dt} (hx : Wds.getLast? = some x) :
    r.faces.getD (faceOf r (e x).val) ([], [], 0) = f ∧
      readingLegs r.program nm (Record.faceReading ((endAt r.program f (e x).val).1,
        (endAt r.program f (e x).val).2.1, 0)) = itemLegs (st.deco.reading Wds) := by
  have hlt : ∀ i ∈ f.1, i < r.graph.count := fun i hi => hI.facesNodup.2.1 f hf i hi
  have hndf : f.1.Nodup := (List.nodup_flatMap.mp hI.facesNodup.1).1 f hf
  have hlen : f.2.1.length = f.1.length := hI.facesNodup.2.2 f hf
  have hxw : x ∈ fds := by
    obtain ⟨j, rfl⟩ := hW
    exact List.mem_rotate.mp (List.mem_of_getLast? hx)
  have hxi : (e x).val ∈ f.1 := by
    obtain ⟨-, j', t, hds, -, -⟩ := hm
    rw [hds, List.mem_rotate] at hxw
    exact mem_face_of_dartsOf e hxw
  obtain ⟨hget, -⟩ := faceOf_getD hI.facesNodup.1 hf hxi
  refine ⟨hget, ?_⟩
  obtain ⟨hD, hent⟩ := dartsOf_endAt hm hlt hndf hlen r.program (by
    obtain ⟨j, rfl⟩ := hW; exact ⟨j, rfl⟩) hx
  have hr := reading_of_entries st.frame.dc r.program nm hent
  have e₁ : st.frame.dc.reading Wds = st.deco.reading Wds := rfl
  rw [← e₁, hr, itemLegs_map_inl]
  rfl

/-- **A matched face listed to end at a dart, by its parts**: the items of the stretch on the edge of the dart, the
rest of its entry, the entries of the run read backwards, the entry of the first dart. -/
theorem fm_block (hd : DenotesE Kt K r nm e st) (hI : RunInv K r) {f : List ℕ × List (List RItem) × ℕ}
    (hf : f ∈ r.faces) {fds : List Dt} {R : List ℕ → ℂ} {rd : List SymPlGH.Decision.Even.Open.Item}
    (hm : FaceMatch K r nm e st.frame.dc.entry st.ltr f fds R rd)
    {Wds : List Dt} (hW : ∃ j, Wds = fds.rotate j) {x : Dt} (hx : Wds.getLast? = some x) (h2 : 2 ≤ Wds.length) :
    readingLegs r.program nm (r.stretchItems (e (st.S.right x)).val) ++
      readingLegs r.program nm (((endAt r.program f (e x).val).2.1.getLastD
        []).drop (r.stretchItems (e (st.S.right x)).val).length) ++
      readingLegs r.program nm ((((endAt r.program f (e x).val).2.1.drop 1).dropLast).reverse.flatten) ++
      readingLegs r.program nm ((endAt r.program f (e x).val).2.1.headD [])
        = itemLegs (st.deco.reading Wds) := by
  obtain ⟨-, hlegs⟩ := fm_endAt hd hI hf hm hW hx
  set g := endAt r.program f (e x).val
  have hxw : x ∈ fds := by
    obtain ⟨j, rfl⟩ := hW
    exact List.mem_rotate.mp (List.mem_of_getLast? hx)
  have hxi : (e x).val ∈ f.1 := by
    obtain ⟨-, j', t, hds, -, -⟩ := hm
    rw [hds, List.mem_rotate] at hxw
    exact mem_face_of_dartsOf e hxw
  have hlen : f.2.1.length = f.1.length := hI.facesNodup.2.2 f hf
  have hlt : ∀ i ∈ f.1, i < r.graph.count := fun i hi => hI.facesNodup.2.1 f hf i hi
  have hndf : f.1.Nodup := (List.nodup_flatMap.mp hI.facesNodup.1).1 f hf
  obtain ⟨hD, -⟩ := dartsOf_endAt hm hlt hndf hlen r.program (by obtain ⟨j, rfl⟩ := hW; exact ⟨j, rfl⟩) hx
  have hgl : g.2.1.length = Wds.length := by
    have := congrArg List.length hD
    have hl2 : (dartsOf e (endAt r.program f (e x).val).1).length = f.1.length := by
      show (dartsOf e (f.1.rotate _)).length = _
      rw [length_dartsOf e _ (fun i hi => hlt i (List.mem_rotate.mp hi)), List.length_rotate]
    show (f.2.1.rotate _).length = _
    rw [List.length_rotate, hlen, ← hl2, this]
  have hidx : f.1.idxOf (e x).val < f.1.length := List.idxOf_lt_length_of_mem hxi
  have hlast : g.2.1.getLastD [] = f.2.1[f.1.idxOf (e x).val]'(by omega) :=
    getLastD_rotate_idx f.2.1 _ (by omega) []
  have hpre := hI.entriesStart f hf (f.1[f.1.idxOf (e x).val], f.2.1[f.1.idxOf (e x).val]'(by omega)) (by
    rw [List.mem_iff_getElem]
    exact ⟨f.1.idxOf (e x).val, by simp; omega, by simp⟩)
  simp only [List.getElem_idxOf] at hpre
  have hR : r.graph.right.getD (e x).val 0 = (e (st.S.right x)).val := (hd.2.1.2.1 x).symm
  rw [hR] at hpre
  obtain ⟨rest, hrest⟩ := hpre
  have hsplit : g.2.1.getLastD [] = r.stretchItems (e (st.S.right x)).val ++
      (g.2.1.getLastD []).drop (r.stretchItems (e (st.S.right x)).val).length := by
    rw [hlast, ← hrest, List.drop_left]
  rw [← hlegs]
  simp only [Record.faceReading]
  rw [reverse_flatten_ends g.2.1 (by omega)]
  conv_rhs => rw [hsplit]
  simp only [readingLegs_append, List.append_assoc]

/-- **The last entry of a matched face listed to end at a dart starts with the stretch of the edge of the dart.** -/
theorem fm_last_prefix (hd : DenotesE Kt K r nm e st) (hI : RunInv K r) {f : List ℕ × List (List RItem) × ℕ}
    (hf : f ∈ r.faces) {fds : List Dt} {R : List ℕ → ℂ} {rd : List SymPlGH.Decision.Even.Open.Item}
    (hm : FaceMatch K r nm e st.frame.dc.entry st.ltr f fds R rd) {x : Dt} (hxw : x ∈ fds) :
    r.stretchItems (e (st.S.right x)).val <+: (endAt r.program f (e x).val).2.1.getLastD [] := by
  have hxi : (e x).val ∈ f.1 := by
    obtain ⟨-, j', t, hds, -, -⟩ := hm
    rw [hds, List.mem_rotate] at hxw
    exact mem_face_of_dartsOf e hxw
  have hlen : f.2.1.length = f.1.length := hI.facesNodup.2.2 f hf
  have hidx : f.1.idxOf (e x).val < f.1.length := List.idxOf_lt_length_of_mem hxi
  have hlast : (endAt r.program f (e x).val).2.1.getLastD [] = f.2.1[f.1.idxOf (e x).val]'(by omega) :=
    getLastD_rotate_idx f.2.1 _ (by omega) []
  have hpre := hI.entriesStart f hf (f.1[f.1.idxOf (e x).val], f.2.1[f.1.idxOf (e x).val]'(by omega)) (by
    rw [List.mem_iff_getElem]
    exact ⟨f.1.idxOf (e x).val, by simp; omega, by simp⟩)
  simp only [List.getElem_idxOf] at hpre
  rw [hlast, show (e (st.S.right x)).val = r.graph.right.getD (e x).val 0 from hd.2.1.2.1 x]
  exact hpre

/-- **The last entry of a matched face listed to end at a dart** reads the fringe of the edge of that dart and the
corner before it. -/
theorem fm_last (hd : DenotesE Kt K r nm e st) (hI : RunInv K r) {f : List ℕ × List (List RItem) × ℕ}
    (hf : f ∈ r.faces) {fds : List Dt} {R : List ℕ → ℂ} {rd : List SymPlGH.Decision.Even.Open.Item}
    (hm : FaceMatch K r nm e st.frame.dc.entry st.ltr f fds R rd)
    {A : List Dt} {x : Dt} (hW : ∃ j, A ++ [x] = fds.rotate j) (hA : A ≠ [])
    (hcyc : SymPlGH.Decision.Even.Open.facePerm st.S (A.getLast hA) = x) :
    readingLegs r.program nm ((endAt r.program f (e x).val).2.1.getLastD []) =
      st.deco.fringeLegs (st.S.right x) ++ itemLegs (st.seg (st.S.left⁻¹ x)) := by
  have hlen : f.2.1.length = f.1.length := hI.facesNodup.2.2 f hf
  have hlt : ∀ i ∈ f.1, i < r.graph.count := fun i hi => hI.facesNodup.2.1 f hf i hi
  have hndf : f.1.Nodup := (List.nodup_flatMap.mp hI.facesNodup.1).1 f hf
  obtain ⟨-, hent⟩ := dartsOf_endAt hm hlt hndf hlen r.program (Wds := A ++ [x]) (x := x)
    (by obtain ⟨j, hj⟩ := hW; exact ⟨j, hj⟩) (by simp)
  have hne₂ : (endAt r.program f (e x).val).2.1 ≠ [] := by
    intro h0
    have := hent.length_eq
    rw [h0] at this
    simp at this
  have hz : (A ++ [x]).zip ((A ++ [x]).rotate ((A ++ [x]).length - 1)) ≠ [] := by
    intro h0; have := congrArg List.length h0; simp at this
  have hl := forall₂_getLast hent hz hne₂
  have hr := rotate_length_sub_one (A ++ [x]) x (by simp)
  rw [List.dropLast_concat] at hr
  have hzl : ((A ++ [x]).zip ((A ++ [x]).rotate ((A ++ [x]).length - 1))).getLast hz = (x, A.getLast hA) := by
    rw [List.getLast_eq_getElem]
    simp only [List.getElem_zip]
    congr 1
    · simp
    · simp only [hr, List.length_zip, List.length_rotate, min_self, List.length_append, List.length_singleton]
      rw [List.getLast_eq_getElem]
      cases A with
      | nil => exact absurd rfl hA
      | cons a A' => simp
  rw [hzl] at hl
  simp only at hl
  have hgl : (endAt r.program f (e x).val).2.1.getLastD [] = (endAt r.program f (e x).val).2.1.getLast hne₂ := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast hne₂]; rfl
  rw [hgl]
  have e₁ : st.frame.dc.entry x (A.getLast hA) = (st.deco.fringeLegs (st.S.right x)).map Sum.inl ++
      st.seg (st.S.left⁻¹ x) := by
    show (st.deco.fringeLegs (st.deco.right x)).map Sum.inl ++ st.deco.seg (st.deco.right (A.getLast hA)) = _
    have hr : st.S.right (A.getLast hA) = st.S.left⁻¹ x := by
      rw [← hcyc]; show _ = st.S.left⁻¹ (st.S.left (st.S.right _)); simp
    show _ ++ st.seg (st.S.right (A.getLast hA)) = _
    rw [hr]
    rfl
  rw [e₁] at hl
  have := congrArg itemLegs hl
  rw [Decision.Even.Open.itemLegs_append, itemLegs_map_inl, itemLegs_map_inl] at this
  exact this.symm

end SymPlGH.Paper.Section14Record
