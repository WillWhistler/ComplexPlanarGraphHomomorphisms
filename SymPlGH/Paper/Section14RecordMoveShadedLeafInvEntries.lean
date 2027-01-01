module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafInvKeys
public import SymPlGH.Paper.Section14RecordMoveShadedInvEntries
public import SymPlGH.Paper.Section14RecordMoveM2InvKeysSub

/-!
# The shaded doubled leaf on records: the entries start with their stretches (Lemma 14.9(b), proof of Lemma 14.23)

The trees of the two ends of the bigon before their normal forms (`Record.slTx`, `Record.slTy`) have keys of the old
trees of the ends, keys of them moved by `b`, keys of the grafts from `2b` on and keys of hanging trees of the bigon
(`Record.sl_tx_keys_mem`, `Record.sl_ty_keys_mem`); the steps of the two normal forms touch these keys or fresh ones
(`Record.sl_steps_touched`). The stretch on the edge of a surviving dart is the old one, and its items have keys of
surviving hanging trees, which no re-rooting, no step and no removed crossing touches (`Record.sl_stretch_untouched`).
Every entry after the move is an old entry of a surviving dart, with items appended at the first dart of the merged
face, carried through the re-rooting and the steps, and in the merged face without the sides of the removed crossings
of the hub. So the entries after the move start with their stretches (`shadedLeafOp_entriesStart`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-! ## Tools -/

theorem mem_keys_substCorner_sl {k : ℕ} {s t : RTree} {κ : ℕ} (h : κ ∈ (RTree.sbSubstCorner k s t).keys) :
    κ ∈ t.keys ∨ κ ∈ s.keys := by
  have hc := RTree.keys_count_substCorner k s t κ
  have hp := List.count_pos_iff.mpr h
  by_cases ht : κ ∈ t.keys
  · exact Or.inl ht
  · right
    have h0 : t.keys.count κ = 0 := List.count_eq_zero.mpr ht
    rw [h0, zero_add] at hc
    rw [hc] at hp
    exact List.count_pos_iff.mp (Nat.pos_of_mul_pos_left hp)

theorem mem_keys_closedWith_sl {t g : RTree} {κ : ℕ} (h : κ ∈ (closedWith t g).keys) : κ ∈ t.keys ∨ κ ∈ g.keys := by
  simpa [closedWith, RTree.keys, RForest.keys] using h

/-- **The pairs of a block of the merged face of the leaf**: the darts but the last two, the first entry with items
appended and the middle entries. -/
theorem block_pairs_two {α β : Type} (D : List α) (E : List (List β)) (hl : E.length = D.length) (hn : 3 ≤ D.length)
    (extra : List β) :
    ∀ p ∈ D.dropLast.dropLast.zip ((E.headD [] ++ extra) :: (E.drop 1).dropLast.dropLast),
      ∃ (i : ℕ) (hi : i + 2 < D.length), p.1 = D[i] ∧ ∃ ex, p.2 = E[i]'(by omega) ++ ex := by
  intro p hp
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
  have hj' : j + 2 < D.length := by simp at hj; omega
  refine ⟨j, hj', by simp, ?_⟩
  rcases j with _ | j
  · refine ⟨extra, ?_⟩
    simp only [List.getElem_zip, List.getElem_cons_zero]
    cases E with
    | nil => simp at hl; omega
    | cons a E => rfl
  · refine ⟨[], ?_⟩
    simp [List.getElem_zip, List.getElem_dropLast]

namespace Record

variable {r : Record} {d : ℕ}

section Shape

variable (hI : RunInv K r) (h : SLShape r d)
include hI h

omit hI in
/-- **The keys of the tree of `x` before its normal form**: keys of the old tree of `x`, keys of it moved by `b`, the
key `2b` or keys of trees of the left side. -/
theorem sl_tx_keys_mem {κ : ℕ} (hκ : κ ∈ (r.slTx d).keys) :
    κ ∈ (r.sbX d).keys ∨ (r.sbKeyBound ≤ κ ∧ κ - r.sbKeyBound ∈ (r.sbX d).keys) ∨ κ = 2 * r.sbKeyBound ∨
      κ ∈ leftKeys ((r.sbParts d).J ++ (r.sbParts d).I) := by
  set b := r.sbKeyBound
  have hm : κ ∈ (r.sbParts d).vx.1.2.keys ∨ κ ∈ (r.sbParts d).xg.keys := by
    unfold Record.slTx at hκ
    split at hκ
    · exact mem_keys_closedWith_sl hκ
    · exact mem_keys_substCorner_sl hκ
  obtain ⟨l₁, l₂, h₁, h₂⟩ := sb_rerootAt_keys r.graph b (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil))
    (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d))) h.rootX
  have hvx : (r.sbParts d).vx = sbRerootAt r.graph b (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil))
    (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d))) := rfl
  rw [← hvx] at h₂
  have hX : (r.sbX d).keys = (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2.keys := rfl
  rw [← hX] at h₁
  have hxg := xgR_keys_subperm (2 * b) (r.sbParts d).sI.1 ((r.sbParts d).J ++ (r.sbParts d).I)
  have hxg' : (r.sbParts d).xg = xgR (2 * b) (r.sbParts d).sI.1 ((r.sbParts d).J ++ (r.sbParts d).I) := rfl
  rw [← hxg'] at hxg
  rcases hm with hv | hg
  · rcases List.mem_append.mp (h₂.subset hv) with h' | h'
    · exact Or.inl (h₁.symm.subset (List.mem_append_left _ h'))
    · obtain ⟨κ', hκ', rfl⟩ := List.mem_map.mp h'
      exact Or.inr (Or.inl ⟨by omega, by simpa using h₁.symm.subset (List.mem_append_right _ hκ')⟩)
  · rcases List.mem_cons.mp (hxg.subset hg) with rfl | h'
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr h'))

omit hI in
/-- **The keys of the tree of `y` before its normal form**: keys of the old tree of `y`, keys of it moved by `b`,
keys of the graft from `2b + 1` on or keys of trees of the right side. -/
theorem sl_ty_keys_mem {κ : ℕ} (hκ : κ ∈ (r.slTy d).keys) :
    κ ∈ (r.sbY d).keys ∨ (r.sbKeyBound ≤ κ ∧ κ - r.sbKeyBound ∈ (r.sbY d).keys) ∨
      (2 * r.sbKeyBound + 1 ≤ κ ∧ κ < 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length) ∨
      κ ∈ rightKeys ((r.sbParts d).J ++ (r.sbParts d).I) := by
  set b := r.sbKeyBound
  have hm : κ ∈ (r.sbParts d).vy.1.2.keys ∨ κ ∈ (r.sbParts d).yg.keys := by
    unfold Record.slTy at hκ
    split at hκ
    · exact mem_keys_closedWith_sl hκ
    · exact mem_keys_substCorner_sl hκ
  obtain ⟨l₁, l₂, h₁, h₂⟩ := sb_rerootAt_keys r.graph b (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil))
    (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d))) h.rootY
  have hvy : (r.sbParts d).vy = sbRerootAt r.graph b (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil))
    (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d))) := rfl
  rw [← hvy] at h₂
  have hY : (r.sbY d).keys = (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2.keys := rfl
  rw [← hY] at h₁
  set ks := (List.range (r.sbParts d).sL.1.length).map fun i => 2 * b + 1 + i with hks
  have hyg := ygR_keys_subperm ((r.sbParts d).J ++ (r.sbParts d).I) ks (r.sbParts d).sL.1 (by simp [hks])
  have hyg' : (r.sbParts d).yg = ygR ((r.sbParts d).J ++ (r.sbParts d).I) ks (r.sbParts d).sL.1 := rfl
  rw [← hyg'] at hyg
  rcases hm with hv | hg
  · rcases List.mem_append.mp (h₂.subset hv) with h' | h'
    · exact Or.inl (h₁.symm.subset (List.mem_append_left _ h'))
    · obtain ⟨κ', hκ', rfl⟩ := List.mem_map.mp h'
      exact Or.inr (Or.inl ⟨by omega, by simpa using h₁.symm.subset (List.mem_append_right _ hκ')⟩)
  · rcases List.mem_append.mp (hyg.subset hg) with h' | h'
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h'
      have := List.mem_range.mp hi
      exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr h'))

omit h in
/-- **The steps of the normal forms of the shaded doubled leaf touch keys of the two trees before their normal forms
or fresh keys.** -/
theorem sl_steps_touched : ∀ x ∈ (r.slParts d).steps, ∀ κ ∈ x.touched,
    κ ∈ (r.slTx d).keys ∨ κ ∈ (r.slTy d).keys ∨ 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length ≤ κ := by
  have hok := Record.sl_norm_x hI d shadedKit₀ false
  have hkey : 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length ≤ (r.slParts d).nx.2.1.2 := hok.keys
  have tx := RTree.norm_touched' (r.slTx d) ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length)
  rw [← Record.slParts_nx] at tx
  have ty := RTree.norm_touched' (r.slTy d) (r.slParts d).nx.2.1
  rw [← Record.slParts_ny] at ty
  intro x hx κ hκ
  rcases List.mem_append.mp hx with hx | hx
  · rcases tx x hx κ hκ with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inr h')
  · rcases ty x hx κ hκ with h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (le_trans hkey h'))

/-- **Keys away from the two ends and the removed stretches are left alone** by the steps of the normal forms and by
the re-rooting. -/
theorem sl_key_untouched {κ : ℕ} (hκ : κ < r.sbKeyBound) (nX : κ ∉ (r.sbX d).keys) (nY : κ ∉ (r.sbY d).keys)
    (nL : κ ∉ leftKeys ((r.sbParts d).J ++ (r.sbParts d).I))
    (nR : κ ∉ rightKeys ((r.sbParts d).J ++ (r.sbParts d).I)) :
    (∀ x ∈ (r.slParts d).steps, κ ∉ x.touched) ∧ κ ∉ (r.slParts d).vx.2 ∧ κ ∉ (r.slParts d).vy.2 := by
  refine ⟨fun x hx hm => ?_, fun hm => nX (sbRerootAt_keys_sub _ _ _ _ _ hm),
    fun hm => nY (sbRerootAt_keys_sub _ _ _ _ _ hm)⟩
  rcases sl_steps_touched hI x hx _ hm with h' | h' | h'
  · rcases sl_tx_keys_mem h h' with h'' | h'' | h'' | h''
    · exact nX h''
    · omega
    · omega
    · exact nL h''
  · rcases sl_ty_keys_mem h h' with h'' | h'' | h'' | h''
    · exact nY h''
    · omega
    · omega
    · exact nR h''
  · omega

/-- **The items of a surviving stretch are left alone**: by the re-rooting, by the steps of the normal forms and by
the removal of the sides of the removed crossings. -/
theorem sl_stretch_untouched {y : ℕ} (hy : ubKeep r.graph d y = true) : ∀ it ∈ r.stretchItems y,
    r.slRR d it = it ∧ (∀ x ∈ (r.slParts d).steps, it.key ∉ x.touched) ∧
      it.key ∉ (NormStep.stubs (r.slParts d).steps).map Prod.fst := by
  intro it hit
  obtain ⟨hnd, hlt⟩ := sl_old_parts hI h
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
  have hlt₀ : it.key < r.sbKeyBound := hlt _ (by simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl
    (Or.inr hO)))))
  simp only [List.count_append] at cnt
  obtain ⟨nT, px, py⟩ := sl_key_untouched hI h hlt₀ (fun hm => by have := List.count_pos_iff.mpr hm; omega)
    (fun hm => by have := List.count_pos_iff.mpr hm; omega) (fun hm => by have := List.count_pos_iff.mpr hm; omega)
    (fun hm => by have := List.count_pos_iff.mpr hm; omega)
  refine ⟨?_, nT, fun hm => ?_⟩
  · unfold Record.slRR
    rw [RItem.reroot_eq_self _ py, RItem.reroot_eq_self _ px]
  · obtain ⟨x, hx, hκ⟩ := NormStep.stubs_touched hm
    exact nT x hx hκ

/-- **An old entry of a surviving dart, carried through the move, starts with the stretch of the dart after the
move**, also without the sides of the removed crossings of the hub. -/
theorem sl_entry_prefix (hFS : SLFaceShape r d)
    (hRR : ∀ x < r.graph.count, r.graph.R x < r.graph.count ∧ r.graph.R (r.graph.R x) = x)
    (hRL : r.graph.R (r.graph.L d) = r.graph.F d) (hdc : d < r.graph.count) {r' : Record} (hg : r'.graph = ubCode r.graph d)
    (hst : r'.stretches = (r.stretches.filter fun s => ubKeep r.graph d s.1).map
      fun s => (rankBelow (ubKeep r.graph d) s.1, s.2))
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {x₀ : ℕ} {E₀ : List RItem}
    (hp : (x₀, E₀) ∈ f.1.zip f.2.1) (hR : x₀ ≠ r.graph.R d) (hL : x₀ ≠ r.graph.L d) (ex : List RItem) :
    r'.stretchItems (r'.graph.right.getD (rankBelow (ubKeep r.graph d) x₀) 0) <+:
      NormStep.applyAll (r.slParts d).steps ((E₀ ++ ex).map (r.slRR d)) ∧
    r'.stretchItems (r'.graph.right.getD (rankBelow (ubKeep r.graph d) x₀) 0) <+:
      (NormStep.applyAll (r.slParts d).steps ((E₀ ++ ex).map (r.slRR d))).filter
        (fun it => decide (it.key ∉ (r.slStubsH d).map Prod.fst)) := by
  have hx₀f : x₀ ∈ f.1 := (List.of_mem_zip hp).1
  have hxc : x₀ < r.graph.count := hI.facesNodup.2.1 f hf x₀ hx₀f
  have h₁ : x₀ ≠ d := fun e => (hFS.bigon_out f hf).1 (e ▸ hx₀f)
  have h₂ : x₀ ≠ r.graph.F d := fun e => (hFS.bigon_out f hf).2 (e ▸ hx₀f)
  have hk : ubKeep r.graph d x₀ = true := by
    rw [ubKeep_iff, hFS.RF]; exact ⟨h₁, h₂, hR, hL⟩
  have hinv := (hRR x₀ hxc).2
  have hyk : ubKeep r.graph d (r.graph.R x₀) = true := by
    rw [ubKeep_iff, hFS.RF]
    refine ⟨fun e => hR ?_, fun e => hL ?_, fun e => h₁ ?_, fun e => h₂ ?_⟩
    · rw [← hinv, e]
    · rw [← hinv, e, hFS.RF]
    · rw [← hinv, e, (hRR d hdc).2]
    · rw [← hinv, e, hRL]
  have hright : r'.graph.right.getD (rankBelow (ubKeep r.graph d) x₀) 0 =
      rankBelow (ubKeep r.graph d) (r.graph.R x₀) := by
    rw [hg]
    exact (DartCode.restrict_getD r.graph _ _ _ hxc hk).2.1
  have hS : r'.stretchItems (r'.graph.right.getD (rankBelow (ubKeep r.graph d) x₀) 0) =
      r.stretchItems (r.graph.R x₀) := by
    rw [hright]
    unfold Record.stretchItems
    rw [hst, lookup_filter_rank _ hyk r.stretches]
  rw [hS]
  have hstart : r.stretchItems (r.graph.R x₀) <+: E₀ := by
    have := hI.entriesStart f hf (x₀, E₀) hp
    simpa [DartCode.R] using this
  have hu := sl_stretch_untouched hI h hyk
  have hpre : r.stretchItems (r.graph.R x₀) <+:
      NormStep.applyAll (r.slParts d).steps ((E₀ ++ ex).map (r.slRR d)) := by
    obtain ⟨T, hT⟩ := hstart
    rw [← hT, List.append_assoc, List.map_append]
    have hm : (r.stretchItems (r.graph.R x₀)).map (r.slRR d) = r.stretchItems (r.graph.R x₀) :=
      (List.map_congr_left fun it hit => (hu it hit).1).trans (List.map_id _)
    rw [NormStep.applyAll_eq_fuseSteps, hm]
    exact prefix_fuseSteps _ (List.prefix_append _ _) fun x hx it hit => (hu it hit).2.1 x hx
  refine ⟨hpre, ?_⟩
  obtain ⟨T, hT⟩ := hpre
  rw [← hT, List.filter_append]
  have : (r.stretchItems (r.graph.R x₀)).filter
      (fun it => decide (it.key ∉ (r.slStubsH d).map Prod.fst)) = r.stretchItems (r.graph.R x₀) := by
    refine List.filter_eq_self.mpr fun it hit => ?_
    have hn := (hu it hit).2.2
    simp only [decide_eq_true_eq]
    intro hm
    apply hn
    obtain ⟨x, hx, hx1⟩ := List.mem_map.mp hm
    exact List.mem_map.mpr ⟨x, (List.mem_filter.mp hx).1, hx1⟩
  rw [this]
  exact List.prefix_append _ _

end Shape

end Record

section Start

variable (ops : KitFormOps K Kt letters bank Gen) (test : Bool × RTree × WordProgram → Option ℕ)
  (scale : ℕ → ℕ) {r r' : Record} {d : ℕ}

/-- **The entries after the shaded doubled leaf start with their stretches.** -/
theorem shadedLeafOp_entriesStart (hI : RunInv K r) (h : shadedLeafOpAt ops test scale r d = some r')
    (hSh : r.graph.slFinal d = false → SLShape r d ∧ SLFaceShape r d)
    (hRR : ∀ x < r.graph.count, r.graph.R x < r.graph.count ∧ r.graph.R (r.graph.R x) = x)
    (hF : ∀ x < r.graph.count, r.graph.F x < r.graph.count) (hdc : d < r.graph.count) :
    r'.EntriesStart := by
  obtain ⟨-, hg, -, -, hc⟩ := shadedLeafOp_some ops test scale h
  rcases hc with ⟨-, -, -, -, c, hfa⟩ | ⟨hfin, -, hst⟩
  · intro f hf a ha
    rw [hfa] at hf
    rw [List.mem_singleton.mp hf] at ha
    simp at ha
  obtain ⟨hS, hFS⟩ := hSh hfin
  obtain ⟨c, hfa⟩ := shadedLeafOp_faces ops test scale h hfin
  have hRL : r.graph.R (r.graph.L d) = r.graph.F d := by
    rw [← hFS.RF, (hRR _ (hF d hdc)).2]
  have hnd := hI.facesNodup.1
  have huq : ∀ {a b y : ℕ}, a < r.faces.length → b < r.faces.length → y ∈ (r.faces.getD a ([], [], 0)).1 →
      y ∈ (r.faces.getD b ([], [], 0)).1 → a = b := fun ha hb h1 h2 =>
    sb_face_idx_unique (ds := Prod.fst) hnd ([], [], 0) ha hb h1 h2
  obtain ⟨M, hM0, hM⟩ := hFS.ends
  have hW' : r.faces.getD (faceOf r (r.graph.L d)) ([], [], 0) = r.slW d := rfl
  have hrot : (endAt r.program (r.slW d) (r.graph.L d)).1.Perm (r.slW d).1 := List.rotate_perm _ _
  have hRW : r.graph.R d ∈ (r.slW d).1 := hrot.subset (by rw [hM]; simp)
  intro f hf a ha
  rw [hfa] at hf
  obtain ⟨j, hj, rfl⟩ := mem_mapIdx_sl _ r.faces hf
  have hmem : r.faces[j] ∈ r.faces := List.getElem_mem hj
  have hgj : r.faces.getD j ([], [], 0) = r.faces[j] := List.getD_eq_getElem _ _ hj
  split at ha
  · rename_i hjW
    subst hjW
    simp only [renumberFace, Record.slMents', Record.slMents, List.map_map, List.zip_map] at ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    set g := endAt r.program (r.slW d) (r.graph.L d) with hgdef
    have hl : g.2.1.length = g.1.length := by
      simp only [hgdef, endAt, List.length_rotate]; exact hI.facesNodup.2.2 _ hFS.W_mem
    have hg1 : g.1.length = M.length + 2 := by rw [hM]; simp
    have hM1 : 1 ≤ M.length := List.length_pos_of_ne_nil hM0
    have e₁ : Record.slE₁ r d = g.2.1.headD [] ++ ((r.slGh d).ritems ++ r.slSegR d) := by
      rw [Record.slE₁, List.append_assoc]; rfl
    have hp' : p ∈ g.1.dropLast.dropLast.zip ((g.2.1.headD [] ++ ((r.slGh d).ritems ++ r.slSegR d)) ::
        (g.2.1.drop 1).dropLast.dropLast) := by
      rw [← e₁]; exact hp
    obtain ⟨i, hi, hp1, ex, hp2⟩ := block_pairs_two g.1 g.2.1 hl (by omega) _ p hp'
    have hz : (g.1[i], g.2.1[i]'(by omega)) ∈ (r.slW d).1.zip (r.slW d).2.1 :=
      zip_rotate_mem (r.slW d).1 (r.slW d).2.1 (hI.facesNodup.2.2 _ hFS.W_mem).symm _ i
        (by simp only [hgdef, endAt, List.length_rotate] at hi; omega)
    have hgi : g.1[i] = M[i]'(by omega) := by
      simp only [hM, List.getElem_append_left (show i < M.length by omega)]
    have hndW : (r.slW d).1.Nodup := (List.nodup_flatMap.mp hnd).1 _ hFS.W_mem
    have hndG : (M ++ [r.graph.R d, r.graph.L d]).Nodup := by rw [← hM]; exact hrot.nodup_iff.mpr hndW
    have hMi : M[i]'(by omega) ∈ M := List.getElem_mem _
    have hxR : g.1[i] ≠ r.graph.R d := fun e => by
      rw [hgi] at e
      exact (List.nodup_append.mp hndG).2.2 _ hMi _ (by simp) e
    have hxL : g.1[i] ≠ r.graph.L d := fun e => by
      rw [hgi] at e
      exact (List.nodup_append.mp hndG).2.2 _ hMi _ (by simp) e
    simp only [Prod.map, Function.comp]
    rw [hp1, hp2]
    exact (Record.sl_entry_prefix hI hS hFS hRR hRL hdc hg hst hFS.W_mem hz hxR hxL ex).2
  · rename_i hjW
    simp only [Record.slFi, renumberFace, List.zip_map] at ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    have hx : p.1 ∈ r.faces[j].1 := (List.of_mem_zip hp).1
    have hxR : p.1 ≠ r.graph.R d := fun e => hjW
      (huq (y := r.graph.R d) hj hFS.W_lt (by rw [hgj, ← e]; exact hx) (by rw [hW']; exact hRW))
    have hxL : p.1 ≠ r.graph.L d := fun e => hjW
      (huq (y := r.graph.L d) hj hFS.W_lt (by rw [hgj, ← e]; exact hx) (by rw [hW']; exact hFS.L_mem))
    have := (Record.sl_entry_prefix hI hS hFS hRR hRL hdc hg hst hmem hp hxR hxL []).1
    simpa [Prod.map] using this

end Start

end SymPlGH.Paper.Section14Record
