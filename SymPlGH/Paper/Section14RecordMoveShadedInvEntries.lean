module

public import SymPlGH.Paper.Section14RecordMoveShadedInvKeys
public import SymPlGH.Paper.Section14RecordMoveShadedInvFacesShape
public import SymPlGH.Paper.Section14RecordMoveM2InvEntries
public import SymPlGH.Paper.Section14RecordMoveShadedDenotesKeep

/-!
# The shaded bigon on records: the entries start with their stretches (Lemma 14.9(a), proof of Lemma 14.23)

Every entry of a face after the shaded bigon is an old entry of a surviving dart, with items appended (the grafts and
the corners carried over, at the first darts of the merged face), its items renamed by the re-rooting and by the steps
of the normal forms, and in the merged face without the sides of the removed crossings. The stretch on the edge of a
surviving dart is the old one, and its items have keys of surviving hanging trees: no re-rooting, no step of the normal
forms and no removed crossing touches them (`Record.sb_stretch_untouched`). So the entries after the move start with
their stretches (`Record.sb_entriesStart`, `Record.sbF_entriesStart`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-! ## Tools -/

theorem NormStep.applyAll_eq_fuseSteps : ∀ (steps : List NormStep) (l : List RItem),
    NormStep.applyAll steps l = fuseSteps steps l
  | [], _ => rfl
  | x :: steps, l => by
    have e : x.applyItems l = x.fuse l := by cases x <;> rfl
    show NormStep.applyAll steps (x.applyItems l) = fuseSteps steps (x.fuse l)
    rw [e]
    exact NormStep.applyAll_eq_fuseSteps steps _

theorem NormStep.stubs_touched {steps : List NormStep} {κ : ℕ} (h : κ ∈ (NormStep.stubs steps).map Prod.fst) :
    ∃ x ∈ steps, κ ∈ x.touched := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
  obtain ⟨x, hx, hxs⟩ := List.mem_filterMap.mp hs
  refine ⟨x, hx, ?_⟩
  cases x with
  | stub key p inv => cases hxs; simp [NormStep.touched]
  | merge => cases hxs
  | absorb => cases hxs

mutual
theorem RTree.key_mem_keys_of_ritems : ∀ (t : RTree), ∀ it ∈ t.ritems, it.key ∈ t.keys
  | .equality cs, it, h => RForest.key_mem_keys_of_ritems cs it h
  | .crossing key p inv c, it, h => by
    simp only [RTree.ritems, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
    rcases h with rfl | h | rfl
    · simp [RTree.keys]
    · exact List.mem_cons_of_mem _ (RTree.key_mem_keys_of_ritems c it h)
    · simp [RTree.keys]
  | .readout key _ p _, it, h => by
    simp only [RTree.ritems, List.mem_singleton] at h
    subst h; simp [RTree.keys]
  | .corner _, it, h => by simp [RTree.ritems] at h

theorem RForest.key_mem_keys_of_ritems : ∀ (cs : RForest), ∀ it ∈ cs.ritems, it.key ∈ cs.keys
  | .nil, it, h => by simp [RForest.ritems] at h
  | .cons t rest, it, h => by
    simp only [RForest.ritems, List.mem_append] at h
    simp only [RForest.keys, List.mem_append]
    rcases h with h | h
    · exact Or.inl (RTree.key_mem_keys_of_ritems t it h)
    · exact Or.inr (RForest.key_mem_keys_of_ritems rest it h)
end

mutual
theorem RTree.sbPathKeys_keys (k : ℕ) : ∀ (t : RTree), ∀ κ ∈ t.sbPathKeys k, κ ∈ t.keys
  | .equality cs, κ, h => RForest.sbPathKeys_keys k cs κ h
  | .crossing key _ _ c, κ, h => by
    simp only [RTree.sbPathKeys] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · simp [RTree.keys]
      · exact List.mem_cons_of_mem _ (RTree.sbPathKeys_keys k c κ h)
    · cases h
  | .readout _ _ _ _, κ, h => by simp [RTree.sbPathKeys] at h
  | .corner _, κ, h => by simp [RTree.sbPathKeys] at h

theorem RForest.sbPathKeys_keys (k : ℕ) : ∀ (cs : RForest), ∀ κ ∈ cs.sbPathKeys k, κ ∈ cs.keys
  | .nil, κ, h => by simp [RForest.sbPathKeys] at h
  | .cons t rest, κ, h => by
    simp only [RForest.sbPathKeys] at h
    simp only [RForest.keys, List.mem_append]
    split at h
    · exact Or.inl (RTree.sbPathKeys_keys k t κ h)
    · exact Or.inr (RForest.sbPathKeys_keys k rest κ h)
end

theorem sbRerootAt_keys_sub (c : DartCode) (b : ℕ) (v : ℕ × RTree) (r' : ℕ) :
    ∀ κ ∈ (sbRerootAt c b v r').2, κ ∈ v.2.keys := by
  unfold sbRerootAt
  split
  · simp
  · exact RTree.sbPathKeys_keys _ v.2

theorem RItem.reroot_eq_self (b : ℕ) {keys : List ℕ} {it : RItem} (h : it.key ∉ keys) : it.reroot b keys = it := by
  simp [RItem.reroot, h]

/-- The list rotated: a pair at a place is a pair of the lists. -/
theorem zip_rotate_mem {α β : Type} (D : List α) (E : List β) (hl : D.length = E.length) (k i : ℕ)
    (hi : i < D.length) :
    ((D.rotate k)[i]'(by simpa using hi), (E.rotate k)[i]'(by simpa [← hl] using hi)) ∈ D.zip E := by
  rw [List.getElem_rotate, List.getElem_rotate]
  have hm : (i + k) % D.length < D.length := Nat.mod_lt _ (by omega)
  have : (D.zip E)[(i + k) % D.length]'(by simp [hl] at hm ⊢; omega) = (D[(i + k) % D.length],
      E[(i + k) % E.length]'(Nat.mod_lt _ (by omega))) := by
    simp only [List.getElem_zip, hl]
  rw [← this]
  exact List.getElem_mem _

/-- **The pairs of a block of the merged face**: the darts but the last, the first entry with items appended and the
middle entries. -/
theorem block_pairs {α β : Type} (D : List α) (E : List (List β)) (hl : E.length = D.length) (hn : 2 ≤ D.length)
    (extra : List β) :
    ∀ p ∈ D.dropLast.zip ((E.headD [] ++ extra) :: (E.drop 1).dropLast), ∃ (i : ℕ) (hi : i + 1 < D.length),
      p.1 = D[i] ∧ ∃ ex, p.2 = E[i]'(by omega) ++ ex := by
  intro p hp
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
  have hj' : j + 1 < D.length := by simp at hj; omega
  refine ⟨j, hj', by simp, ?_⟩
  rcases j with _ | j
  · refine ⟨extra, ?_⟩
    simp only [List.getElem_zip, List.getElem_cons_zero]
    cases E with
    | nil => simp at hl; omega
    | cons a E => rfl
  · refine ⟨[], ?_⟩
    simp [List.getElem_zip, List.getElem_dropLast]

/-! ## The darts and stretches -/

/-- The pairing is an involution on the darts, and the walk of the faces stays among the darts (read on the state). -/
theorem sb_RR_of_denotes {Dt : Type} [Fintype Dt] [DecidableEq Dt] {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count}
    {st : OState Dt} (hd : DenotesE Kt K r nm e st) :
    (∀ x < r.graph.count, r.graph.R x < r.graph.count ∧ r.graph.R (r.graph.R x) = x) ∧
      ∀ x < r.graph.count, r.graph.F x < r.graph.count := by
  obtain ⟨-, ⟨hL, hR, -⟩, -⟩ := hd
  have hRz : ∀ z : Dt, r.graph.R (e z).val = (e (st.S.right z)).val := fun z => (hR z).symm
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨z, rfl⟩ : ∃ z, (e z).val = x := ⟨e.symm ⟨x, hx⟩, by simp⟩
    rw [hRz, hRz, st.C.pairInvolutive z]
    exact ⟨(e _).isLt, rfl⟩
  · obtain ⟨z, rfl⟩ : ∃ z, (e z).val = x := ⟨e.symm ⟨x, hx⟩, by simp⟩
    rw [← sb_enum_face hL hR z]
    exact (e _).isLt

namespace Record

variable {r : Record} {d : ℕ}

/-- **The mate of a surviving dart other than `Q_y`, `P_x` survives.** -/
theorem sb_R_keep (hFF : r.graph.F (r.graph.F d) = d) (hd : d < r.graph.count) (hFd : r.graph.F d < r.graph.count)
    (hRR : ∀ x < r.graph.count, r.graph.R x < r.graph.count ∧ r.graph.R (r.graph.R x) = x) {x : ℕ}
    (hx : x < r.graph.count) (h₁ : x ≠ d) (h₂ : x ≠ r.graph.F d) (hQ : x ≠ r.graph.sbQ d) (hP : x ≠ r.graph.sbP d) :
    ubKeep r.graph d (r.graph.R x) = true ∧ r.graph.R x < r.graph.count := by
  have hk := sb_keep_of hFF h₁ h₂ hQ hP
  rw [ubKeep_iff] at hk
  obtain ⟨-, -, hRd, hRFd⟩ := hk
  refine ⟨?_, (hRR x hx).1⟩
  rw [ubKeep_iff]
  refine ⟨fun e => hRd ?_, fun e => hRFd ?_, fun e => h₁ ?_, fun e => h₂ ?_⟩
  · rw [← e, (hRR x hx).2]
  · rw [← e, (hRR x hx).2]
  · rw [← (hRR x hx).2, e, (hRR d hd).2]
  · rw [← (hRR x hx).2, e, (hRR _ hFd).2]

section Shape

variable (hI : RunInv K r) (h : SBShape r d)
include hI h

/-- **The steps of the normal forms touch keys of the new trees before their normal forms or fresh keys.** -/
theorem sb_steps_touched : ∀ x ∈ (r.sbParts d).steps, ∀ κ ∈ x.touched,
    κ ∈ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2).keys ∨
    κ ∈ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2).keys ∨
    2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length ≤ κ := by
  obtain ⟨hnd, hlt⟩ := sb_old_parts hI h
  obtain ⟨hXn, hXm⟩ := sb_pre_x_keys hI h
  obtain ⟨hYn, hYm⟩ := sb_pre_y_keys hI h
  set b := r.sbKeyBound
  set F₀ := 2 * b + 1 + (r.sbParts d).sL.1.length
  have hlt' : ∀ κ, κ ∈ (r.sbX d).keys ∨ κ ∈ (r.sbY d).keys ∨ κ ∈ leftKeys ((r.sbParts d).J ++ (r.sbParts d).I) ∨
      κ ∈ rightKeys ((r.sbParts d).J ++ (r.sbParts d).I) → κ < b := by
    intro κ hκ
    refine hlt κ ?_
    simp only [List.mem_append]
    tauto
  have hXlt : ∀ κ ∈ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg
      (r.sbParts d).vx.1.2).keys, κ < F₀ := by
    intro κ hκ
    rcases hXm κ hκ with h' | h' | h' | h'
    · have := hlt' κ (Or.inl h'); omega
    · have := hlt' _ (Or.inl h'.2); omega
    · omega
    · have := hlt' κ (Or.inr (Or.inr (Or.inl h'))); omega
  obtain ⟨-, -, hF₁⟩ := RTree.norm_keys _ ((r.sbParts d).sLL.2, F₀) hXn hXlt
  have hnx : (r.sbParts d).nx = (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg
      (r.sbParts d).vx.1.2).norm ((r.sbParts d).sLL.2, F₀) := rfl
  rw [← hnx] at hF₁
  have hYlt : ∀ κ ∈ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg
      (r.sbParts d).vy.1.2).keys, κ < (r.sbParts d).nx.2.1.2 := by
    intro κ hκ
    have : F₀ ≤ (r.sbParts d).nx.2.1.2 := hF₁
    rcases hYm κ hκ with h' | h' | h' | h'
    · have := hlt' κ (Or.inr (Or.inl h')); omega
    · have := hlt' _ (Or.inr (Or.inl h'.2)); omega
    · omega
    · have := hlt' κ (Or.inr (Or.inr (Or.inr h'))); omega
  have tx := RTree.norm_touched _ ((r.sbParts d).sLL.2, F₀) hXn hXlt
  have ty := RTree.norm_touched _ (r.sbParts d).nx.2.1 hYn hYlt
  rw [← hnx] at tx
  have hny : (r.sbParts d).ny = (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg
      (r.sbParts d).vy.1.2).norm (r.sbParts d).nx.2.1 := rfl
  rw [← hny] at ty
  intro x hx κ hκ
  rcases List.mem_append.mp hx with hx | hx
  · rcases tx x hx κ hκ with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inr h')
  · rcases ty x hx κ hκ with h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (le_trans hF₁ h'))

/-- **The items of a surviving stretch are left alone**: by the re-rooting, by the steps of the normal forms and by the
removal of the sides of the removed crossings. -/
theorem sb_stretch_untouched {y : ℕ} (hy : ubKeep r.graph d y = true) : ∀ it ∈ r.stretchItems y,
    r.sbRR d it = it ∧ (∀ x ∈ (r.sbParts d).steps, it.key ∉ x.touched) ∧
      it.key ∉ (NormStep.stubs (r.sbParts d).steps).map Prod.fst := by
  intro it hit
  obtain ⟨hnd, hlt⟩ := sb_old_parts hI h
  obtain ⟨hXn, hXm⟩ := sb_pre_x_keys hI h
  obtain ⟨hYn, hYm⟩ := sb_pre_y_keys hI h
  set b := r.sbKeyBound
  have hO : it.key ∈ sbOtherSKeys r d := by
    unfold Record.stretchItems at hit
    cases hl : r.stretches.lookup y with
    | none => rw [hl] at hit; simp at hit
    | some l =>
      rw [hl] at hit
      obtain ⟨f, hf, hitf⟩ := List.mem_flatMap.mp hit
      refine List.mem_flatMap.mpr ⟨(y, l), List.mem_filter.mpr ⟨mem_of_lookup' hl, hy⟩, ?_⟩
      exact List.mem_flatMap.mpr ⟨f, hf, RTree.key_mem_keys_of_ritems f.2 it hitf⟩
  have cnt := List.nodup_iff_count_le_one.mp hnd it.key
  have hpos := List.count_pos_iff.mpr hO
  have hlt₀ : it.key < b := hlt _ (by simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl
    (Or.inr hO)))))
  simp only [List.count_append] at cnt
  have nX : it.key ∉ (r.sbX d).keys := fun hm => by have := List.count_pos_iff.mpr hm; omega
  have nY : it.key ∉ (r.sbY d).keys := fun hm => by have := List.count_pos_iff.mpr hm; omega
  have nL : it.key ∉ leftKeys ((r.sbParts d).J ++ (r.sbParts d).I) := fun hm => by
    have := List.count_pos_iff.mpr hm; omega
  have nR : it.key ∉ rightKeys ((r.sbParts d).J ++ (r.sbParts d).I) := fun hm => by
    have := List.count_pos_iff.mpr hm; omega
  have nT : ∀ x ∈ (r.sbParts d).steps, it.key ∉ x.touched := by
    intro x hx hm
    rcases sb_steps_touched hI h x hx _ hm with h' | h' | h'
    · rcases hXm _ h' with h'' | h'' | h'' | h''
      · exact nX h''
      · omega
      · omega
      · exact nL h''
    · rcases hYm _ h' with h'' | h'' | h'' | h''
      · exact nY h''
      · omega
      · omega
      · exact nR h''
    · omega
  refine ⟨?_, nT, fun hm => ?_⟩
  · have px : it.key ∉ (r.sbParts d).vx.2 := fun hm => nX (sbRerootAt_keys_sub _ _ _ _ _ hm)
    have py : it.key ∉ (r.sbParts d).vy.2 := fun hm => nY (sbRerootAt_keys_sub _ _ _ _ _ hm)
    unfold Record.sbRR
    rw [RItem.reroot_eq_self _ py, RItem.reroot_eq_self _ px]
  · obtain ⟨x, hx, hκ⟩ := NormStep.stubs_touched hm
    exact nT x hx hκ

/-- **An old entry of a surviving dart, carried through the move, starts with the stretch of the dart after the
move.** -/
theorem sb_entry_prefix (hFS : SBFaceShape r d) (hd : d < r.graph.count) (hFd : r.graph.F d < r.graph.count)
    (hRR : ∀ x < r.graph.count, r.graph.R x < r.graph.count ∧ r.graph.R (r.graph.R x) = x)
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {x₀ : ℕ} {E₀ : List RItem}
    (hp : (x₀, E₀) ∈ f.1.zip f.2.1) (hQ : x₀ ≠ r.graph.sbQ d) (hP : x₀ ≠ r.graph.sbP d) (ex : List RItem) :
    (r.sb d).stretchItems ((r.sb d).graph.right.getD (rankBelow (ubKeep r.graph d) x₀) 0) <+:
      NormStep.applyAll (r.sbParts d).steps ((E₀ ++ ex).map (r.sbRR d)) ∧
    (r.sb d).stretchItems ((r.sb d).graph.right.getD (rankBelow (ubKeep r.graph d) x₀) 0) <+:
      (NormStep.applyAll (r.sbParts d).steps ((E₀ ++ ex).map (r.sbRR d))).filter
        (fun it => decide (it.key ∉ (NormStep.stubs (r.sbParts d).steps).map Prod.fst)) := by
  have hx₀f : x₀ ∈ f.1 := (List.of_mem_zip hp).1
  have hxc : x₀ < r.graph.count := hI.facesNodup.2.1 f hf x₀ hx₀f
  have h₁ : x₀ ≠ d := fun e => (hFS.bigon_out f hf).1 (e ▸ hx₀f)
  have h₂ : x₀ ≠ r.graph.F d := fun e => (hFS.bigon_out f hf).2 (e ▸ hx₀f)
  have hk := sb_keep_of hFS.FF h₁ h₂ hQ hP
  obtain ⟨hyk, hyc⟩ := sb_R_keep hFS.FF hd hFd hRR hxc h₁ h₂ hQ hP
  have hright : (r.sb d).graph.right.getD (rankBelow (ubKeep r.graph d) x₀) 0 =
      rankBelow (ubKeep r.graph d) (r.graph.R x₀) := by
    rw [Record.sb_graph]
    exact (DartCode.restrict_getD r.graph _ _ _ hxc hk).2.1
  have hS : (r.sb d).stretchItems ((r.sb d).graph.right.getD (rankBelow (ubKeep r.graph d) x₀) 0) =
      r.stretchItems (r.graph.R x₀) := by
    rw [hright]
    unfold Record.stretchItems
    rw [Record.sb_stretch_lookup r d hyk]
  rw [hS]
  have hstart : r.stretchItems (r.graph.R x₀) <+: E₀ := by
    have := hI.entriesStart f hf (x₀, E₀) hp
    simpa [DartCode.R] using this
  have hu := sb_stretch_untouched hI h hyk
  have hpre : r.stretchItems (r.graph.R x₀) <+: NormStep.applyAll (r.sbParts d).steps ((E₀ ++ ex).map (r.sbRR d)) := by
    obtain ⟨T, hT⟩ := hstart
    rw [← hT, List.append_assoc, List.map_append]
    have hm : (r.stretchItems (r.graph.R x₀)).map (r.sbRR d) = r.stretchItems (r.graph.R x₀) :=
      (List.map_congr_left fun it hit => (hu it hit).1).trans (List.map_id _)
    rw [NormStep.applyAll_eq_fuseSteps, hm]
    exact prefix_fuseSteps _ (List.prefix_append _ _) fun x hx it hit => (hu it hit).2.1 x hx
  refine ⟨hpre, ?_⟩
  obtain ⟨T, hT⟩ := hpre
  rw [← hT, List.filter_append]
  have : (r.stretchItems (r.graph.R x₀)).filter
      (fun it => decide (it.key ∉ (NormStep.stubs (r.sbParts d).steps).map Prod.fst)) =
      r.stretchItems (r.graph.R x₀) := List.filter_eq_self.mpr fun it hit => by simpa using (hu it hit).2.2
  rw [this]
  exact List.prefix_append _ _

omit h in
/-- **The pairs of a face listed to end at a dart, but that dart**: darts of the face other than the dart, each with its
old entry and items appended at the first. -/
theorem face_block {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {c : ℕ} (hc : c ∈ f.1)
    (hn : 2 ≤ f.1.length) (extra : List RItem) :
    ∀ p ∈ (f.1.rotate (f.1.idxOf c + 1)).dropLast.zip (((f.2.1.rotate (f.1.idxOf c + 1)).headD [] ++ extra) ::
      ((f.2.1.rotate (f.1.idxOf c + 1)).drop 1).dropLast),
      ∃ E₀ ex, (p.1, E₀) ∈ f.1.zip f.2.1 ∧ p.1 ≠ c ∧ p.2 = E₀ ++ ex := by
  intro p hp
  have hl : f.2.1.length = f.1.length := hI.facesNodup.2.2 f hf
  have hnd : f.1.Nodup := hI.facesNodup.1.sublist (sublist_flatMap_mem_sb (f := Prod.fst) hf)
  obtain ⟨i, hi, e₁, ex, e₂⟩ := block_pairs (f.1.rotate (f.1.idxOf c + 1)) (f.2.1.rotate (f.1.idxOf c + 1))
    (by simp [hl]) (by simpa using hn) extra p hp
  refine ⟨_, ex, ?_, ?_, e₂⟩
  · rw [e₁]
    exact zip_rotate_mem f.1 f.2.1 hl.symm _ i (by simp at hi; omega)
  · intro hpc
    have hm : p.1 ∈ (f.1.rotate (f.1.idxOf c + 1)).dropLast := by
      rw [e₁, ← List.getElem_dropLast (by simp at hi ⊢; omega)]
      exact List.getElem_mem _
    rw [hpc] at hm
    exact not_mem_rotate_dropLast hnd hc hm

/-- **The entries after the shaded bigon start with their stretches.** -/
theorem sb_entriesStart (hFS : SBFaceShape r d) (hd : d < r.graph.count) (hFd : r.graph.F d < r.graph.count)
    (hRR : ∀ x < r.graph.count, r.graph.R x < r.graph.count ∧ r.graph.R (r.graph.R x) = x) :
    (r.sb d).EntriesStart := by
  have hnd := hI.facesNodup.1
  have huq : ∀ {a b y : ℕ}, a < r.faces.length → b < r.faces.length → y ∈ (r.faces.getD a ([], [], 0)).1 →
      y ∈ (r.faces.getD b ([], [], 0)).1 → a = b := fun ha hb h1 h2 =>
    sb_face_idx_unique (ds := Prod.fst) hnd ([], [], 0) ha hb h1 h2
  intro f hf a ha
  have hO : ∀ g ∈ r.sbOthers d, ∀ a ∈ g.1.zip g.2.1,
      (r.sb d).stretchItems ((r.sb d).graph.right.getD a.1 0) <+: a.2 := by
    intro g hg a ha
    simp only [Record.sbOthers, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at hg
    obtain ⟨k, ⟨hk, hk₁, hk₂⟩, rfl⟩ := hg
    simp only [renumberFace, List.zip_map, List.mem_map] at ha
    obtain ⟨⟨x₀, E₀⟩, hp, rfl⟩ := ha
    have hmem := getD_mem_face r.faces k ([], [], 0) hk
    have hx₀ : x₀ ∈ (r.faces.getD k ([], [], 0)).1 := (List.of_mem_zip hp).1
    have := (sb_entry_prefix hI h hFS hd hFd hRR hmem hp (fun e => hk₁ (huq hk hFS.i₁_lt hx₀ (by rw [e]; exact hFS.q_mem)))
      (fun e => hk₂ (huq hk hFS.i₂_lt hx₀ (by rw [e]; exact hFS.p_mem))) []).1
    simpa using this
  have hM : ∀ a ∈ (r.sbMerged d).1.zip (r.sbMerged d).2.1,
      (r.sb d).stretchItems ((r.sb d).graph.right.getD a.1 0) <+: a.2 := by
    intro a ha
    have hl₁ := hI.facesNodup.2.2 _ (sbF₁_mem hFS)
    have hl₂ := hI.facesNodup.2.2 _ (sbF₂_mem hFS)
    have n₁ := hFS.len₁
    have n₂ := hFS.len₂
    simp only [Record.sbMerged, renumberFace, Record.sbMerged₀, Record.sbMents, Record.sbMdarts, List.map_map,
      List.zip_map] at ha
    obtain ⟨⟨x, e⟩, hp, rfl⟩ := List.mem_map.mp ha
    rw [List.zip_append (by simp [Record.sbG₁, endAt]; omega)] at hp
    have key : ∃ E₀ ex, ((x, E₀) ∈ (r.sbF₁ d).1.zip (r.sbF₁ d).2.1 ∨ (x, E₀) ∈ (r.sbF₂ d).1.zip (r.sbF₂ d).2.1) ∧
        x ≠ r.graph.sbQ d ∧ x ≠ r.graph.sbP d ∧ e = E₀ ++ ex := by
      rcases List.mem_append.mp hp with hp | hp
      · have e₁ : r.sbE₁' d = (r.sbG₁ d).2.1.headD [] ++ ((r.sbParts d).xg.ritems ++
            ((r.sbG₂ d).2.1.getLastD []).drop (stretchItemsOf (r.sbParts d).J).length) := by
          rw [Record.sbE₁', List.append_assoc]
        rw [e₁] at hp
        obtain ⟨E₀, ex, h₁, h₂, h₃⟩ := face_block hI (sbF₁_mem hFS) hFS.q_mem hFS.len₁ _ (x, e) hp
        refine ⟨E₀, ex, Or.inl h₁, h₂, fun hxP => hFS.ne ?_, h₃⟩
        exact huq hFS.i₁_lt hFS.i₂_lt (List.of_mem_zip h₁).1 (by rw [hxP]; exact hFS.p_mem)
      · have e₂ : r.sbE₂' d = (r.sbG₂ d).2.1.headD [] ++ ((r.sbParts d).yg.ritems ++
            ((r.sbG₁ d).2.1.getLastD []).drop (stretchItemsOf (r.sbParts d).I).length) := by
          rw [Record.sbE₂', List.append_assoc]
        rw [e₂] at hp
        obtain ⟨E₀, ex, h₁, h₂, h₃⟩ := face_block hI (sbF₂_mem hFS) hFS.p_mem hFS.len₂ _ (x, e) hp
        refine ⟨E₀, ex, Or.inr h₁, fun hxQ => hFS.ne ?_, h₂, h₃⟩
        exact huq hFS.i₁_lt hFS.i₂_lt (by rw [hxQ]; exact hFS.q_mem) (List.of_mem_zip h₁).1
    obtain ⟨E₀, ex, hz, hQ, hP, rfl⟩ := key
    rcases hz with hz | hz
    · exact (sb_entry_prefix hI h hFS hd hFd hRR (sbF₁_mem hFS) hz hQ hP ex).2
    · exact (sb_entry_prefix hI h hFS hd hFd hRR (sbF₂_mem hFS) hz hQ hP ex).2
  rw [Record.sb_faces] at hf
  split at hf
  · rcases List.mem_cons.mp hf with rfl | hf
    · exact hM a ha
    · exact hO f hf a ha
  · rcases List.mem_append.mp hf with hf | hf
    · exact hO f hf a ha
    · rw [List.mem_singleton.mp hf] at ha; exact hM a ha

/-- **The entries after the shaded bigon with its forms start with their stretches.** -/
theorem sbF_entriesStart (ops : KitFormOps K Kt letters bank Gen) (hFS : SBFaceShape r d) (hd : d < r.graph.count)
    (hFd : r.graph.F d < r.graph.count)
    (hRR : ∀ x < r.graph.count, r.graph.R x < r.graph.count ∧ r.graph.R (r.graph.R x) = x) :
    (r.sbF d ops).EntriesStart := by
  intro f hf a ha
  obtain ⟨j, c, hfa⟩ : ∃ j c, (r.sbF d ops).faces = (r.sb d).faces.modify j (fun f => (f.1, f.2.1, c)) :=
    ⟨_, _, rfl⟩
  rw [hfa] at hf
  obtain ⟨g, hg, e1, e2⟩ := mem_modify_content hf
  rw [e1, e2] at ha
  exact sb_entriesStart hI h hFS hd hFd hRR g hg a ha

end Shape

end Record

end SymPlGH.Paper.Section14Record
