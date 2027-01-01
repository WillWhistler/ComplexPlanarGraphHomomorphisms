module

public import SymPlGH.Paper.Section14RecordMoveShadedMergedContent
public import SymPlGH.Paper.Section14RecordNormRecFaces

/-!
# The contents of the other faces after the shaded bigon with its forms (proof of Lemma 14.23, `Boxes`)

An entry of a face other than the two across the bigon reads, after the move, its old strings merged in neighbouring
blocks (`Record.sb_other_entry_coarse`): its items, re-keyed, are of the right shape and none is a side of a removed
crossing, whose sides all stand in the merged reading. So the old content of the face reads the reading of the face
after the move, and its old items, regrouped, have the letters of the new items (`Record.sbF_other_content`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

theorem forall₂_split_left {α β : Type} {R : α → β → Prop} : ∀ {L₁ L₂ : List α} {M : List β},
    List.Forall₂ R (L₁ ++ L₂) M → ∃ M₁ M₂, M = M₁ ++ M₂ ∧ List.Forall₂ R L₁ M₁ ∧ List.Forall₂ R L₂ M₂
  | [], _, M, h => ⟨[], M, rfl, .nil, h⟩
  | a :: L₁, L₂, _, .cons h hs => by
    obtain ⟨M₁, M₂, rfl, h₁, h₂⟩ := forall₂_split_left hs
    exact ⟨_ :: M₁, M₂, rfl, .cons h h₁, h₂⟩

theorem itemsWord_length_flatten (ws : WordProgram) {V : RItem → Word} : ∀ {L : List RItem} {its : List (List Item)},
    List.Forall₂ (fun (it : RItem) (l : List Item) => (itemsWord ws l).length = (V it).length) L its →
    (itemsWord ws its.flatten).length = (L.map V).flatten.length
  | _, _, .nil => by simp [itemsWord]
  | _, _, .cons h hs => by
    have ih := itemsWord_length_flatten ws hs
    simp only [itemsWord] at h ih ⊢
    simp only [List.flatten_cons, List.flatMap_append, List.length_append, List.map_cons, h, ih]

/-- **Groups with the letters of items, merged in neighbouring blocks, regroup along the blocks.** -/
theorem regroup_letters (ws : WordProgram) {V : RItem → Word} : ∀ (B : List (List Word)) (L : List RItem)
    (its : List (List Item)), L.map V = B.flatten →
    List.Forall₂ (fun (it : RItem) (l : List Item) => (itemsWord ws l).length = (V it).length) L its →
    ∃ its' : List (List Item), its'.flatten = its.flatten ∧
      List.Forall₂ (fun (w : Word) (l : List Item) => (itemsWord ws l).length = w.length) (B.map List.flatten) its'
  | [], L, its, h, hf => by
    have : L = [] := by simpa using h
    subst this
    cases hf
    exact ⟨[], rfl, .nil⟩
  | b :: B, L, its, h, hf => by
    rw [List.flatten_cons] at h
    obtain ⟨L₁, L₂, rfl, e₁, e₂⟩ := List.map_eq_append_iff.mp h
    obtain ⟨its₁, its₂, rfl, h₁, h₂⟩ := forall₂_split_left hf
    obtain ⟨its', e, h'⟩ := regroup_letters ws B L₂ its₂ e₂ h₂
    refine ⟨its₁.flatten :: its', by simp [e], .cons ?_ h'⟩
    rw [← e₁]
    exact itemsWord_length_flatten ws h₁

namespace Record

variable {K : RecordKit} {r : Record} (hI : RunInv K r) (d : ℕ) (h : SBShape r d)
include hI h

/-- **Items that the move leaves alone are left alone by the steps and are no sides of removed crossings.** -/
theorem sb_untouched_clean {S : List RItem} (hS : ∀ it ∈ S, r.SbUntouched d it) :
    NormStep.applyAll (r.sbParts d).steps S = S ∧ S.filter (fun it => decide (it.key ∉ r.sbStubKeys d)) = S := by
  have hf := Record.sb_pre_x hI d
  have hfy := Record.sb_pre_y hI d
  have hokx := Record.sb_norm_x hI d shadedKit₀ false
  have hbF : r.sbKeyBound ≤ 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length := by omega
  have hk : ∀ it ∈ S, it.key < r.sbKeyBound := fun it hit => by
    obtain ⟨t, ht, -, hit', -⟩ := hS it hit
    exact Record.tree_key_lt hI ht (RTree.key_mem_of_ritems_norm _ it hit')
  -- the steps leave the items alone
  have e₁ : NormStep.applyAll (r.sbParts d).steps S = S := by
    unfold SBParts.steps
    refine applyAll_of_free fun it hit x hx hr => ?_
    obtain ⟨t, -, -, -, hx', hy'⟩ := hS it hit
    have := hk it hit
    rcases List.mem_append.mp hx with hx | hx
    · rcases RTree.norm_reads _ ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length)
        (sb_pre_x_keys hI h).1 hf.2.1 x hx it.key hr with h₁ | h₁
      · exact hx' h₁
      · simp at h₁; omega
    · rcases RTree.norm_reads _ (r.sbParts d).nx.2.1 (sb_pre_y_keys hI h).1 hfy.2.1 x hx it.key hr with h₁ | h₁
      · exact hy' h₁
      · have := hokx.keys; omega
  -- no removed crossing
  have e₂ : S.filter (fun it => decide (it.key ∉ r.sbStubKeys d)) = S := by
    refine List.filter_eq_self.mpr fun it hit => ?_
    obtain ⟨t, -, -, -, hx', hy'⟩ := hS it hit
    have hdead : r.sbStubKeys d = ((RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg
        (r.sbParts d).vx.1.2).deadCross ++ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg
        (r.sbParts d).vy.1.2).deadCross).map Prod.fst := by
      unfold Record.sbStubKeys; rw [sb_stubs_dead]
    simp only [hdead, List.map_append, List.mem_append, not_or, decide_eq_true_eq]
    exact ⟨fun hm => hx' (RTree.mem_deadCross_keys hm), fun hm => hy' (RTree.mem_deadCross_keys hm)⟩
  exact ⟨e₁, e₂⟩

/-- **What the steps make of an entry of the right shape keeps no side of a removed crossing.** -/
theorem sb_entry_clean {l : List RItem} (hl : r.SbEntryOK d l) :
    (NormStep.applyAll (r.sbParts d).steps l).filter (fun it => decide (it.key ∉ r.sbStubKeys d)) =
      NormStep.applyAll (r.sbParts d).steps l := by
  obtain ⟨S, G, rfl, hS, hG⟩ := hl
  obtain ⟨a₁, a₂⟩ := sb_untouched_clean hI d h hS
  rw [NormStep.applyAll_append_items, List.filter_append, a₁, a₂]
  congr 1
  rcases hG with hG | ⟨c₁, c₂, hG⟩ | ⟨c₁, c₂, hG⟩
  · obtain ⟨b₁, b₂⟩ := sb_untouched_clean hI d h hG
    rw [b₁, b₂]
  · exact sb_x_run_clean hI d h hG
  · exact sb_y_run_clean hI d h hG

/-- **An item of an entry of the right shape with the key of a removed crossing is a side.** -/
theorem sb_entry_stub_side {l : List RItem} (hl : r.SbEntryOK d l) :
    ∀ x ∈ NormStep.stubs (r.sbParts d).steps, ∀ it ∈ l, it.key = x.1 → it.side.isSome = true := by
  have hknd := List.nodup_append.mp (sb_pre_keys_nodup hI d h)
  intro x hx it hit hkey
  rw [sb_stubs_dead] at hx
  have hxk : x.1 ∈ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2).keys ∨
      x.1 ∈ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2).keys := by
    rcases List.mem_append.mp hx with h' | h'
    · exact .inl (RTree.mem_deadCross_keys (List.mem_map_of_mem h'))
    · exact .inr (RTree.mem_deadCross_keys (List.mem_map_of_mem h'))
  obtain ⟨S, G, rfl, hS, hG⟩ := hl
  have untouched : ∀ it, r.SbUntouched d it → it.key = x.1 → False := by
    intro it hu' e'
    obtain ⟨t, -, -, -, h₁, h₂⟩ := hu'
    rcases hxk with h' | h'
    · exact h₁ (e' ▸ h')
    · exact h₂ (e' ▸ h')
  rcases List.mem_append.mp hit with h' | h'
  · exact absurd hkey (untouched it (hS it h'))
  rcases hG with hG | ⟨c₁, c₂, hG⟩ | ⟨c₁, c₂, hG⟩
  · exact absurd hkey (untouched it (hG it h'))
  · have hr := mem_ritems_of_delim hG it h'
    rcases List.mem_append.mp hx with hx' | hx'
    · exact RTree.dead_side _ hknd.1 x hx' it hr hkey
    · exact absurd (hkey ▸ RTree.key_mem_of_ritems_norm _ it hr) fun hm =>
        hknd.2.2 _ hm _ (RTree.mem_deadCross_keys (List.mem_map_of_mem hx')) rfl
  · have hr := mem_ritems_of_delim hG it h'
    rcases List.mem_append.mp hx with hx' | hx'
    · exact absurd (hkey ▸ RTree.key_mem_of_ritems_norm _ it hr) fun hm =>
        hknd.2.2 _ (RTree.mem_deadCross_keys (List.mem_map_of_mem hx')) _ hm rfl
    · exact RTree.dead_side _ hknd.2.1 x hx' it hr hkey

end Record

section Others

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c : D}

namespace Record

/-- **An entry of a face other than the two across the bigon, after the move, merges its old strings in neighbouring
blocks** (proof of Lemma 14.23, `Boxes`). -/
theorem sb_other_entry_coarse (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hp : st.pieces = [.face ds])
    (spot : LiftSpot st ds c) (hI : RunInv K r) (hs : StageInv K letters r) {d : ℕ} {e₀ : D} {pl : BBPlan D}
    (dat : BBData ((st.liftAt c).bbNorm e₀) pl) (inv₁ : StateInv Kt letters decs PM ((st.liftAt c).bbNorm e₀))
    (he : pl.e₁ = e₀) (he₀ : (e e₀).val = r.graph.sbE₁ d) (hS : SBShape r d) (hFS : SBFaceShape r d)
    (hdc : d < r.graph.count) (hFd : r.graph.F d < r.graph.count)
    (hRR : ∀ x < r.graph.count, r.graph.R x < r.graph.count ∧ r.graph.R (r.graph.R x) = x)
    (hblk : ∀ i (hi : i < (NormStep.stubs (r.sbParts d).steps).length),
      CloseBlock (NormStep.stubs (r.sbParts d).steps)[i]
        (((NormStep.stubs (r.sbParts d).steps).take i).map Prod.fst) (r.sbReading₀ d))
    {i : ℕ} (hi : i < r.faces.length) (hi₁ : i ≠ Section14Record.faceOf r (r.graph.sbQ d)) (hi₂ : i ≠ Section14Record.faceOf r (r.graph.sbP d))
    {l : List RItem} (hl : l ∈ (r.faces[i]).2.1) :
    Coarsens (l.map r.itemWord) ((NormStep.applyAll (r.sbParts d).steps (l.map (r.sbRR d))).map (r.sb d).itemWord) := by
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
  have hOK := sb_entry_ok hd hu hp spot hI hs dat inv₁ he he₀ hS hFS hdc hFd hRR hf hm hwhite (by omega) hQ hP hav
  have hco := sb_entry_coarse hI d hS hOK
  rw [sb_entry_clean hI d hS hOK] at hco
  -- no side of a removed crossing among the items of the face
  have hfil : ((f.2.1[k]).map (r.sbRR d)).filter (fun it => decide (it.key ∉ r.sbStubKeys d)) =
      (f.2.1[k]).map (r.sbRR d) := by
    refine List.filter_eq_self.mpr fun it hit => ?_
    simp only [decide_eq_true_eq]
    intro hmem
    obtain ⟨x, hx, hxk⟩ := List.mem_map.mp hmem
    have hside := sb_entry_stub_side hI d hS hOK x hx it hit hxk.symm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hit
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨A, B', C, hrd, -, -⟩ := hblk j hj
    -- the side in the merged reading
    obtain ⟨y, hy, hyks⟩ : ∃ y ∈ r.sbReading₀ d, y.keySide = (r.sbRR d a).keySide := by
      rcases hs : (r.sbRR d a).side with _ | s
      · rw [hs] at hside; simp at hside
      · cases s
        · refine ⟨nearI (NormStep.stubs (r.sbParts d).steps)[j], by rw [hrd]; simp, ?_⟩
          simp [RItem.keySide, nearI, hs, hxk]
        · refine ⟨farI (NormStep.stubs (r.sbParts d).steps)[j], by rw [hrd]; simp, ?_⟩
          simp [RItem.keySide, farI, hs, hxk]
    unfold Record.sbReading₀ Record.faceReading at hy
    simp only [List.mem_flatten, List.mem_reverse, List.mem_map] at hy
    obtain ⟨_, ⟨l', hl', rfl⟩, hy⟩ := hy
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
    exact apart a ha b (List.mem_flatten.mpr ⟨l', hl', hb⟩) hyks.symm
  rw [hfil] at hco
  refine hco.of_eq ?_ rfl
  rw [List.map_map]
  exact List.map_congr_left fun a ha => Record.sbV_rr hI d
    (List.mem_flatMap.mpr ⟨f, hf, List.mem_flatten.mpr ⟨_, List.getElem_mem _, ha⟩⟩)

end Record

end Others

theorem forall₂_imp_mem_sb {α β : Type} {R R' : α → β → Prop} :
    ∀ {L : List α} {M : List β}, List.Forall₂ R L M → (∀ a b, b ∈ M → R a b → R' a b) → List.Forall₂ R' L M
  | [], [], _, _ => .nil
  | _ :: _, _ :: _, .cons h hs, hi => .cons (hi _ _ List.mem_cons_self h)
      (forall₂_imp_mem_sb hs fun a b hb h' => hi a b (List.mem_cons_of_mem _ hb) h')

theorem forall₂_of_map_left_sb {α β γ : Type} {R : β → γ → Prop} {g : α → β} :
    ∀ {L : List α} {M : List γ}, List.Forall₂ R (L.map g) M → List.Forall₂ (fun a b => R (g a) b) L M
  | [], [], _ => .nil
  | _ :: _, _ :: _, .cons h hs => .cons h (forall₂_of_map_left_sb hs)

theorem coarsens_reverse {V W : RItem → Word} (F : List RItem → List RItem) :
    ∀ L : List (List RItem), (∀ l ∈ L, Coarsens (l.map V) ((F l).map W)) →
      Coarsens (L.reverse.flatten.map V) ((L.map F).reverse.flatten.map W)
  | [], _ => Coarsens.nil
  | l :: L, hL => by
    simp only [List.reverse_cons, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.map_append, List.map_cons]
    exact (coarsens_reverse F L fun l' hl' => hL l' (List.mem_cons_of_mem _ hl')).append (hL l List.mem_cons_self)

section Others₂

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c : D}

namespace Record

/-- An item after the move reads the same string with or without the forms. -/
theorem sbF_itemWord_sb (hI : RunInv K r) {d : ℕ} (hS : SBShape r d) {Kt₂ : OpenKit} {letters₂ : List ℕ}
    {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} (ops : KitFormOps K Kt₂ letters₂ bank Gen) :
    ∀ it ∈ (r.sb d).allItems, (r.sbF d ops).itemWord it = (r.sb d).itemWord it := by
  intro it hmem
  obtain ⟨t, ht, hit'⟩ := List.mem_flatMap.mp (sb_itemsOfTrees hI hS it hmem)
  have hn := (RTree.mem_ritems t (sb_trees_fine hI d t ht).1 it hit').2
  rw [Record.itemWord_eq, Record.itemWord_eq]
  obtain ⟨more, hm, -⟩ := sbF_program r d ops
  show wordOf (r.sbF d ops).program _ it = _
  rw [hm, wordOf_append _ hn]
  rfl

/-- **The content of a face other than the two across the bigon, after the shaded bigon with its forms** (proof of
Lemma 14.23, `Boxes`): its old items, regrouped as the normal forms merge them, have the letters of the items of the
face after the move, and it reads their strings. -/
theorem sbF_other_content (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hp : st.pieces = [.face ds])
    (spot : LiftSpot st ds c) (hI : RunInv K r) (hs : StageInv K letters r) {d : ℕ} {e₀ : D} {pl : BBPlan D}
    (dat : BBData ((st.liftAt c).bbNorm e₀) pl) (inv₁ : StateInv Kt letters decs PM ((st.liftAt c).bbNorm e₀))
    (he : pl.e₁ = e₀) (he₀ : (e e₀).val = r.graph.sbE₁ d) (hS : SBShape r d) (hFS : SBFaceShape r d)
    (hdc : d < r.graph.count) (hFd : r.graph.F d < r.graph.count)
    (hRR : ∀ x < r.graph.count, r.graph.R x < r.graph.count ∧ r.graph.R (r.graph.R x) = x)
    (hblk : ∀ i (hi : i < (NormStep.stubs (r.sbParts d).steps).length),
      CloseBlock (NormStep.stubs (r.sbParts d).steps)[i]
        (((NormStep.stubs (r.sbParts d).steps).take i).map Prod.fst) (r.sbReading₀ d))
    (hK : K.DetachedLocal) {Kt₂ : OpenKit} {letters₂ : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt₂ letters₂ bank Gen)
    {i : ℕ} (hi : i < r.faces.length) (hi₁ : i ≠ Section14Record.faceOf r (r.graph.sbQ d))
    (hi₂ : i ≠ Section14Record.faceOf r (r.graph.sbP d)) :
    (∃ its : List (List Item), (r.sbF d ops).exprLegs K (r.faces[i]).2.2 = some ([], its.flatten) ∧
      List.Forall₂ (fun (it : RItem) (l : List Item) => (itemsWord (r.sbF d ops).program l).length =
        ((r.sbF d ops).program.word it.node).length)
        (Record.faceReading (renumberFace (ubKeep r.graph d) ((r.faces[i]).1,
          (r.faces[i]).2.1.map fun e => NormStep.applyAll (r.sbParts d).steps (e.map (r.sbRR d)), (r.faces[i]).2.2)))
        its) ∧
    (nodeValue K (r.sbF d ops) (r.faces[i]).2.2).tgt =
      (Record.faceReading (renumberFace (ubKeep r.graph d) ((r.faces[i]).1,
        (r.faces[i]).2.1.map fun e => NormStep.applyAll (r.sbParts d).steps (e.map (r.sbRR d)), (r.faces[i]).2.2))).flatMap
        (r.sbF d ops).itemWord := by
  set f := r.faces[i] with hfdef
  have hf : f ∈ r.faces := List.getElem_mem hi
  set f' := renumberFace (ubKeep r.graph d) (f.1, f.2.1.map fun e => NormStep.applyAll (r.sbParts d).steps
    (e.map (r.sbRR d)), f.2.2) with hf'
  have hread : Record.faceReading f' = (f.2.1.map fun e => NormStep.applyAll (r.sbParts d).steps
      (e.map (r.sbRR d))).reverse.flatten := rfl
  -- the face after the move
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
  have hall : ∀ it ∈ Record.faceReading f', it ∈ (r.sb d).allItems := fun it hit =>
    List.mem_flatMap.mpr ⟨f', hf'mem, by simpa [Record.faceReading] using hit⟩
  have hiw := sbF_itemWord_sb hI hS ops
  -- the strings, merged
  have hco : Coarsens ((Record.faceReading f).map r.itemWord) ((Record.faceReading f').map (r.sb d).itemWord) := by
    rw [hread]
    exact coarsens_reverse _ _ fun l hl => sb_other_entry_coarse hd hu hp spot hI hs dat inv₁ he he₀ hS hFS hdc hFd
      hRR hblk hi hi₁ hi₂ hl
  have hmapF : (Record.faceReading f').map (r.sbF d ops).itemWord = (Record.faceReading f').map (r.sb d).itemWord :=
    List.map_congr_left fun it hit => hiw it (hall it hit)
  -- the record after the move extends the record
  have hext : r.Extends (r.sbF d ops) := by
    obtain ⟨m₁, h₁⟩ := (Record.sb_extends hI d).program
    obtain ⟨m₂, h₂, -⟩ := sbF_program r d ops
    obtain ⟨n, hn, -⟩ := sbF_exprs r d ops
    exact ⟨⟨m₁ ++ m₂, by rw [h₂, h₁, List.append_assoc]⟩, ⟨n, hn⟩⟩
  have hlt := content_lt hI hf
  obtain ⟨B, hB₁, hB₂⟩ := hco
  refine ⟨?_, ?_⟩
  · obtain ⟨its, hl, hF⟩ := hI.contentItems f hf
    have hon := itemsOn_of_wellTyped hI.typed _ _ hl
    obtain ⟨more, hmore⟩ := hext.program
    have hF' : List.Forall₂ (fun (it : RItem) (l : List Item) => (itemsWord (r.sbF d ops).program l).length =
        (r.itemWord it).length) (Record.faceReading f) its := by
      refine forall₂_imp_mem_sb hF fun it l hlm h' => ?_
      rw [hmore, itemsWord_append_prog _ _ _ fun x hx => hon x (by simp [List.mem_flatten.mpr ⟨l, hlm, hx⟩]), h',
        itemWord_length]
    obtain ⟨its', e₁, h₁⟩ := regroup_letters _ B _ its hB₁ hF'
    refine ⟨its', ?_, ?_⟩
    · rw [exprLegs_extend hK hext hI.backward hI.exprsBelow (itemsOn_of_wellTyped hI.typed) _ hlt, hl, e₁]
    · rw [← hB₂, ← hmapF] at h₁
      exact (forall₂_of_map_left_sb h₁).imp fun it _ h' => by rw [h', itemWord_length]
  · rw [nodeValue_extend hK hext hI.backward hI.exprsBelow _ hlt, hI.contentWord f hf, List.flatMap_def, hB₁,
      List.flatten_flatten, ← hB₂, ← hmapF, ← List.flatMap_def]

end Record

end Others₂

end SymPlGH.Paper.Section14Record
