module

public import SymPlGH.Paper.Section14RecordMoveShadedInvTrees

/-!
# The shaded bigon on records: the darts of the faces after the move (Lemma 14.9(a), proof of Lemma 14.23)

The faces after the shaded bigon are the faces of the record other than the two faces across the bigon, renumbered,
and the merged face, whose darts are those of the first face but `Q_y` and those of the second but `P_x`
(`Record.sbMerged`). When the two faces across the bigon are distinct faces holding `Q_y` and `P_x`, with at least two
darts each, and no face holds a dart of the bigon (`SBFaceShape`), the darts of the faces after the move are distinct
surviving darts, renumbered by rank, each face with an entry for each of its darts (`Record.sb_facesNodup`,
`Record.sbF_facesNodup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The two faces across a shaded bigon**: the face of `Q_y` and the face of `P_x` are distinct faces of the
record with at least two darts each, no face holds a dart of the bigon, and the bigon is a face of two darts. -/
structure SBFaceShape (r : Record) (d : ℕ) : Prop where
  FF : r.graph.F (r.graph.F d) = d
  q_mem : r.graph.sbQ d ∈ (r.sbF₁ d).1
  p_mem : r.graph.sbP d ∈ (r.sbF₂ d).1
  i₁_lt : faceOf r (r.graph.sbQ d) < r.faces.length
  i₂_lt : faceOf r (r.graph.sbP d) < r.faces.length
  ne : faceOf r (r.graph.sbQ d) ≠ faceOf r (r.graph.sbP d)
  bigon_out : ∀ f ∈ r.faces, d ∉ f.1 ∧ r.graph.F d ∉ f.1
  len₁ : 2 ≤ (r.sbF₁ d).1.length
  len₂ : 2 ≤ (r.sbF₂ d).1.length

/-! ## Lists -/

theorem getD_mem_face {α : Type} (l : List α) (i : ℕ) (dflt : α) (h : i < l.length) : l.getD i dflt ∈ l := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

theorem sublist_flatMap_mem_sb {α β : Type} {f : α → List β} {l : List α} {a : α} (h : a ∈ l) :
    (f a).Sublist (l.flatMap f) := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    rw [List.flatMap_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact List.sublist_append_left _ _
    · exact (ih h).trans (List.sublist_append_right _ _)

theorem subperm_nodup {α : Type} {l₁ l₂ : List α} (h : l₁.Subperm l₂) (hn : l₂.Nodup) : l₁.Nodup := by
  obtain ⟨l, hp, hs⟩ := h
  exact hp.nodup_iff.mp (hn.sublist hs)

/-- **A dart lies in one face only.** -/
theorem sb_face_idx_unique {F : Type} {faces : List F} {ds : F → List ℕ} (h : (faces.flatMap ds).Nodup) (dflt : F)
    {a b : ℕ} (ha : a < faces.length) (hb : b < faces.length) {x : ℕ} (hxa : x ∈ ds (faces.getD a dflt))
    (hxb : x ∈ ds (faces.getD b dflt)) : a = b := by
  rw [List.getD_eq_getElem _ _ ha] at hxa
  rw [List.getD_eq_getElem _ _ hb] at hxb
  rw [List.nodup_flatMap] at h
  have hp := List.pairwise_iff_getElem.mp h.2
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact (hp a b ha hb hlt) hxa hxb
  · exact (hp b a hb ha hlt) hxb hxa

/-- **A list read through two of its places and the others.** -/
theorem flatMap_perm_two {α β : Type} (l : List α) (g : α → List β) (dflt : α) {i j : ℕ} (hi : i < l.length)
    (hj : j < l.length) (hij : i ≠ j) :
    (l.flatMap g).Perm ((((List.range l.length).filter fun k => decide (k ≠ i ∧ k ≠ j)).map
      fun k => l.getD k dflt).flatMap g ++ (g (l.getD i dflt) ++ g (l.getD j dflt))) := by
  have e : l = (List.range l.length).map fun k => l.getD k dflt := by
    apply List.ext_getElem (by simp)
    intro n h₁ h₂
    rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ h₁]
  have h1 : (List.range l.length).Perm
      ((List.range l.length).filter (fun k => decide (k ≠ i ∧ k ≠ j)) ++ [i, j]) := by
    refine (List.filter_append_perm (fun k => decide (k ≠ i ∧ k ≠ j)) _).symm.trans (List.Perm.append_left _ ?_)
    refine (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) (by simp [hij])).mpr fun k => ?_
    simp only [List.mem_filter, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨-, h⟩
      simp only [ne_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_and, not_not] at h
      by_cases hk : k = i
      · exact Or.inl hk
      · exact Or.inr (h hk)
    · rintro (rfl | rfl)
      · exact ⟨hi, by simp⟩
      · exact ⟨hj, by simp⟩
  have h2 := h1.flatMap_right fun k => g (l.getD k dflt)
  have h3 : l.flatMap g = (List.range l.length).flatMap fun k => g (l.getD k dflt) := by
    conv_lhs => rw [e]
    rw [List.flatMap_map]
  rw [h3]
  refine h2.trans (List.Perm.of_eq ?_)
  simp [List.flatMap_append, List.flatMap_map]

/-- The list rotated past its `i`-th element, without its last element. -/
theorem rotate_succ_dropLast {α : Type} (l : List α) {i : ℕ} (hi : i < l.length) :
    (l.rotate (i + 1)).dropLast = l.drop (i + 1) ++ l.take i := by
  rw [List.rotate_eq_drop_append_take (by omega), List.take_add_one, List.getElem?_eq_getElem hi]
  simp only [Option.toList_some]
  rw [← List.append_assoc, List.dropLast_concat]

theorem rotate_succ_dropLast_length {α : Type} (l : List α) (i : ℕ) :
    (l.rotate (i + 1)).dropLast.length = l.length - 1 := by
  simp

theorem rotate_succ_dropLast_subperm {α : Type} (l : List α) (i : ℕ) : (l.rotate (i + 1)).dropLast.Subperm l :=
  (List.dropLast_sublist _).subperm.trans (List.rotate_perm l (i + 1)).subperm

/-- **A list without repetition, rotated to end at an element, holds it only at its end.** -/
theorem not_mem_rotate_dropLast {l : List ℕ} (hl : l.Nodup) {Q : ℕ} (hQ : Q ∈ l) :
    Q ∉ (l.rotate (l.idxOf Q + 1)).dropLast := by
  have hi : l.idxOf Q < l.length := List.idxOf_lt_length_of_mem hQ
  rw [rotate_succ_dropLast l hi]
  intro hm
  have e : l = l.take (l.idxOf Q) ++ Q :: l.drop (l.idxOf Q + 1) := by
    conv_lhs => rw [← List.take_append_drop (l.idxOf Q + 1) l]
    rw [List.take_add_one, List.getElem?_eq_getElem hi, List.getElem_idxOf]
    simp
  have hc : l.count Q ≤ 1 := List.nodup_iff_count_le_one.mp hl Q
  rw [e] at hc
  simp only [List.count_append, List.count_cons_self] at hc
  rcases List.mem_append.mp hm with h | h
  · have := List.count_pos_iff.mpr h; omega
  · have := List.count_pos_iff.mpr h; omega

/-! ## The darts after the move -/

namespace Record

variable {r : Record} {d : ℕ}

/-- The surviving darts are those other than the two darts of the bigon and `Q_y`, `P_x`. -/
theorem sb_keep_of (hFF : r.graph.F (r.graph.F d) = d) {x : ℕ} (h₁ : x ≠ d) (h₂ : x ≠ r.graph.F d)
    (hQ : x ≠ r.graph.sbQ d) (hP : x ≠ r.graph.sbP d) : ubKeep r.graph d x = true := by
  rw [ubKeep_iff]
  simp only [DartCode.sbQ, DartCode.sbP, DartCode.sbE₂, DartCode.sbE₁] at hQ hP
  by_cases hs : r.graph.shore.getD d false = true
  · simp only [hs, ↓reduceIte] at hQ hP
    rw [hFF] at hP
    exact ⟨h₁, h₂, hP, hQ⟩
  · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hQ hP
    exact ⟨h₁, h₂, hQ, hP⟩

theorem sbF₁_eq : r.sbF₁ d = r.faces.getD (Section14Record.faceOf r (r.graph.sbQ d)) ([], [], 0) := rfl
theorem sbF₂_eq : r.sbF₂ d = r.faces.getD (Section14Record.faceOf r (r.graph.sbP d)) ([], [], 0) := rfl

theorem sbG₁_darts : (r.sbG₁ d).1 = (r.sbF₁ d).1.rotate ((r.sbF₁ d).1.idxOf (r.graph.sbQ d) + 1) := rfl
theorem sbG₂_darts : (r.sbG₂ d).1 = (r.sbF₂ d).1.rotate ((r.sbF₂ d).1.idxOf (r.graph.sbP d) + 1) := rfl

/-- The darts of the other faces, before the renumbering. -/
def sbOthers₀ (r : Record) (d : ℕ) : List ℕ :=
  (((List.range r.faces.length).filter fun i => decide (i ≠ Section14Record.faceOf r (r.graph.sbQ d) ∧ i ≠ Section14Record.faceOf r (r.graph.sbP d))).map
    fun i => r.faces.getD i ([], [], 0)).flatMap Prod.fst

theorem sbOthers_darts : (r.sbOthers d).flatMap Prod.fst = (sbOthers₀ r d).map (rankBelow (ubKeep r.graph d)) := by
  simp only [Record.sbOthers, sbOthers₀, renumberFace, List.flatMap_map, List.map_flatMap]

theorem sbMerged_darts : (r.sbMerged d).1 = (r.sbMdarts d).map (rankBelow (ubKeep r.graph d)) := rfl

theorem sb_faces_darts_perm : ((r.sb d).faces.flatMap Prod.fst).Perm
    ((sbOthers₀ r d ++ r.sbMdarts d).map (rankBelow (ubKeep r.graph d))) := by
  rw [List.map_append, ← sbOthers_darts, ← sbMerged_darts, Record.sb_faces]
  split
  · simp only [List.flatMap_cons]
    exact List.perm_append_comm
  · simp

theorem sbF₁_mem (h : SBFaceShape r d) : r.sbF₁ d ∈ r.faces := getD_mem_face _ _ _ h.i₁_lt
theorem sbF₂_mem (h : SBFaceShape r d) : r.sbF₂ d ∈ r.faces := getD_mem_face _ _ _ h.i₂_lt

section Shape

variable (hI : RunInv K r) (h : SBFaceShape r d)
include hI h


/-- **The darts of the faces after the move, before the renumbering**: distinct surviving darts. -/
theorem sb_pre_darts : (sbOthers₀ r d ++ r.sbMdarts d).Nodup ∧
    ∀ x ∈ sbOthers₀ r d ++ r.sbMdarts d, ubKeep r.graph d x = true ∧ x < r.graph.count := by
  have hnd := hI.facesNodup.1
  have hF₁ := sbF₁_mem h
  have hF₂ := sbF₂_mem h
  have hsub : (sbOthers₀ r d ++ r.sbMdarts d).Subperm (r.faces.flatMap Prod.fst) := by
    refine List.Subperm.trans ?_ (flatMap_perm_two r.faces Prod.fst ([], [], 0) h.i₁_lt h.i₂_lt h.ne).symm.subperm
    refine List.Subperm.append (List.Subperm.refl _) (List.Subperm.append ?_ ?_)
    · rw [sbG₁_darts]; exact rotate_succ_dropLast_subperm _ _
    · rw [sbG₂_darts]; exact rotate_succ_dropLast_subperm _ _
  have hnd₁ : (r.sbF₁ d).1.Nodup := hnd.sublist (sublist_flatMap_mem_sb (f := Prod.fst) hF₁)
  have hnd₂ : (r.sbF₂ d).1.Nodup := hnd.sublist (sublist_flatMap_mem_sb (f := Prod.fst) hF₂)
  refine ⟨subperm_nodup hsub hnd, fun x hx => ?_⟩
  have hc : x < r.graph.count := by
    obtain ⟨f, hf, hxf⟩ := List.mem_flatMap.mp (hsub.subset hx)
    exact hI.facesNodup.2.1 f hf x hxf
  refine ⟨?_, hc⟩
  have huq : ∀ {a b y : ℕ}, a < r.faces.length → b < r.faces.length → y ∈ (r.faces.getD a ([], [], 0)).1 →
      y ∈ (r.faces.getD b ([], [], 0)).1 → a = b := fun ha hb h1 h2 =>
    sb_face_idx_unique (ds := Prod.fst) hnd ([], [], 0) ha hb h1 h2
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨f, hf, hxf⟩ := List.mem_flatMap.mp hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hf
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hk
    obtain ⟨hk, hk₁, hk₂⟩ := hk
    have hmem := getD_mem_face r.faces k ([], [], 0) hk
    refine sb_keep_of h.FF (fun e => (h.bigon_out _ hmem).1 (e ▸ hxf))
      (fun e => (h.bigon_out _ hmem).2 (e ▸ hxf)) (fun e => hk₁ ?_) (fun e => hk₂ ?_)
    · exact huq hk h.i₁_lt hxf (by rw [e]; exact h.q_mem)
    · exact huq hk h.i₂_lt hxf (by rw [e]; exact h.p_mem)
  · rcases List.mem_append.mp hx with hx | hx
    · rw [sbG₁_darts] at hx
      have hxf : x ∈ (r.sbF₁ d).1 := (rotate_succ_dropLast_subperm _ _).subset hx
      refine sb_keep_of h.FF (fun e => (h.bigon_out _ hF₁).1 (e ▸ hxf))
        (fun e => (h.bigon_out _ hF₁).2 (e ▸ hxf)) (fun e => not_mem_rotate_dropLast hnd₁ h.q_mem (e ▸ hx))
        (fun e => h.ne (huq h.i₁_lt h.i₂_lt hxf (by rw [e]; exact h.p_mem)))
    · rw [sbG₂_darts] at hx
      have hxf : x ∈ (r.sbF₂ d).1 := (rotate_succ_dropLast_subperm _ _).subset hx
      refine sb_keep_of h.FF (fun e => (h.bigon_out _ hF₂).1 (e ▸ hxf))
        (fun e => (h.bigon_out _ hF₂).2 (e ▸ hxf)) (fun e => h.ne (huq h.i₁_lt h.i₂_lt (by rw [e]; exact h.q_mem) hxf))
        (fun e => not_mem_rotate_dropLast hnd₂ h.p_mem (e ▸ hx))

/-- **The merged face has an entry for each of its darts.** -/
theorem sbMerged_length : (r.sbMerged d).2.1.length = (r.sbMerged d).1.length := by
  have hl₁ := hI.facesNodup.2.2 _ (sbF₁_mem h)
  have hl₂ := hI.facesNodup.2.2 _ (sbF₂_mem h)
  have h₁ := h.len₁
  have h₂ := h.len₂
  simp only [Record.sbMerged, renumberFace, Record.sbMerged₀, Record.sbMents, Record.sbMdarts, Record.sbG₁,
    Record.sbG₂, endAt, List.length_map, List.length_append, List.length_cons, List.length_dropLast,
    List.length_drop, List.length_rotate]
  omega

/-- **The darts of the faces after the shaded bigon** are distinct surviving darts, renumbered by rank, each face with
an entry for each of its darts. -/
theorem sb_facesNodup : ((r.sb d).faces.flatMap Prod.fst).Nodup ∧
    (∀ f ∈ (r.sb d).faces, ∀ i ∈ f.1, i < (r.sb d).graph.count) ∧
    ∀ f ∈ (r.sb d).faces, f.2.1.length = f.1.length := by
  obtain ⟨hnd, hk⟩ := sb_pre_darts hI h
  have hperm := sb_faces_darts_perm (r := r) (d := d)
  refine ⟨hperm.nodup_iff.mpr (hnd.map_on fun x hx y hy hxy =>
    rankBelow_injective _ (hk x hx).1 (hk y hy).1 hxy), fun f hf i hi => ?_, fun f hf => ?_⟩
  · have hi' : i ∈ (r.sb d).faces.flatMap Prod.fst := List.mem_flatMap.mpr ⟨f, hf, hi⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (hperm.subset hi')
    rw [Record.sb_graph]
    exact rankBelow_lt _ (hk x hx).2 (hk x hx).1
  · rw [Record.sb_faces] at hf
    have hO : ∀ f ∈ r.sbOthers d, f.2.1.length = f.1.length := by
      intro f hf
      simp only [Record.sbOthers, List.mem_map, List.mem_filter, List.mem_range] at hf
      obtain ⟨k, ⟨hk, -⟩, rfl⟩ := hf
      simp only [renumberFace, List.length_map]
      exact hI.facesNodup.2.2 _ (getD_mem_face _ _ _ hk)
    split at hf
    · rcases List.mem_cons.mp hf with rfl | hf
      · exact sbMerged_length hI h
      · exact hO f hf
    · rcases List.mem_append.mp hf with hf | hf
      · exact hO f hf
      · rw [List.mem_singleton.mp hf]; exact sbMerged_length hI h

end Shape

/-! ## With the stored forms -/

theorem modify_content_fst (l : List (List ℕ × List (List RItem) × ℕ)) (j c : ℕ) :
    (l.modify j fun f => (f.1, f.2.1, c)).flatMap Prod.fst = l.flatMap Prod.fst := by
  have e : (l.modify j fun f => (f.1, f.2.1, c)).map Prod.fst = l.map Prod.fst := by
    apply List.ext_getElem (by simp)
    intro m h₁ h₂
    simp only [List.getElem_map, List.getElem_modify]
    split <;> rfl
  rw [List.flatMap_def, List.flatMap_def, e]

theorem mem_modify_content {l : List (List ℕ × List (List RItem) × ℕ)} {j c : ℕ}
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ l.modify j fun f => (f.1, f.2.1, c)) :
    ∃ g ∈ l, f.1 = g.1 ∧ f.2.1 = g.2.1 := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hf
  have hk' : k < l.length := by simpa using hk
  refine ⟨l[k], List.getElem_mem hk', ?_⟩
  simp only [List.getElem_modify]
  split <;> exact ⟨rfl, rfl⟩

/-- **The darts of the faces after the shaded bigon with its forms.** -/
theorem sbF_facesNodup (ops : KitFormOps K Kt letters bank Gen) (hI : RunInv K r) (h : SBFaceShape r d) :
    ((r.sbF d ops).faces.flatMap Prod.fst).Nodup ∧
    (∀ f ∈ (r.sbF d ops).faces, ∀ i ∈ f.1, i < (r.sbF d ops).graph.count) ∧
    ∀ f ∈ (r.sbF d ops).faces, f.2.1.length = f.1.length := by
  obtain ⟨h₁, h₂, h₃⟩ := sb_facesNodup hI h
  obtain ⟨j, c, hfa⟩ : ∃ j c, (r.sbF d ops).faces = (r.sb d).faces.modify j (fun f => (f.1, f.2.1, c)) :=
    ⟨_, _, rfl⟩
  refine ⟨?_, fun f hf i hi => ?_, fun f hf => ?_⟩
  · rw [hfa, modify_content_fst]; exact h₁
  · rw [hfa] at hf
    obtain ⟨g, hg, e1, -⟩ := mem_modify_content hf
    rw [e1] at hi
    exact h₂ g hg i hi
  · rw [hfa] at hf
    obtain ⟨g, hg, e1, e2⟩ := mem_modify_content hf
    rw [e1, e2]; exact h₃ g hg

end Record

end SymPlGH.Paper.Section14Record
