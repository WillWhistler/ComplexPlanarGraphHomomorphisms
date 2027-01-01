module

public import SymPlGH.Paper.Section14RecordMoveShadedFacesClean

/-!
# The faces after the cleaning, in strip pairs (Lemma 14.9(a), proof of Lemma 14.23)

`CleanForm st st' ds₀` says that every inner white face of `st` (with the same darts, in the same order in `st'`) and
the outer face `ds₀` have a face form from `st` to `st'` (`FaceForm`), the outer face read with the rotated outer map
(`outerR`), and that the strip pairs, the summed legs, the letters and the pieces of `st'` are those of `st`. It is
reflexive and transitive; the removal of one ghost (`cleanForm_dropGhost`), of every ghost (`cleanForm_dropGhosts`)
and the wrapping of the ghost roots (`cleanForm_wrapRoot`) give it, so the cleaning after a move gives it
(`cleanForm_clean₃`):

* `white_clean₃_form`: each inner white face after the cleaning reads, at every labelling, the sum over the sides of
  some strip pairs of the state, read in the face and no longer summed, of the product of their cups and the map before,
  on the reading with those sides removed;
* `outer_clean₃_form`: the same for the outer face and the rotated outer map.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

theorem forall₂_map_of {α β : Type} {P : α → β → Prop} {f : α → β} :
    ∀ {l : List α}, (∀ a ∈ l, P a (f a)) → List.Forall₂ P l (l.map f)
  | [], _ => .nil
  | a :: _, h => .cons (h a List.mem_cons_self) (forall₂_map_of fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem forall₂_compose {α β γ : Type} {P : α → β → Prop} {Q : β → γ → Prop} {S : α → γ → Prop}
    (h : ∀ a b c, P a b → Q b c → S a c) :
    ∀ {l₁ : List α} {l₂ : List β} {l₃ : List γ}, List.Forall₂ P l₁ l₂ → List.Forall₂ Q l₂ l₃ → List.Forall₂ S l₁ l₃
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons h₁ t₁, .cons h₂ t₂ => .cons (h _ _ _ h₁ h₂) (forall₂_compose h t₁ t₂)

theorem forall₂_refl_of {α : Type} {P : α → α → Prop} : ∀ {l : List α}, (∀ a ∈ l, P a a) → List.Forall₂ P l l
  | [], _ => .nil
  | a :: _, h => .cons (h a List.mem_cons_self) (forall₂_refl_of fun b hb => h b (List.mem_cons_of_mem _ hb))

variable {D : Type} [Fintype D] [DecidableEq D]

/-- **The rotated outer map** of a state on the outer face `ds`: the outer map read on the reading of the face. -/
def outerR (st : OState D) (ds : List D) : List ℕ → ℂ :=
  rotMap st.outerMap 0 (legShift (st.deco.reading ds) ((st.deco.reading ds).idxOf (Sum.inr markOne) + 1))

/-- **The form of the faces across a cleaning**: every inner white face and the outer face `ds₀` have a face form, and
the strip pairs, summed legs, letters and pieces after are those before. -/
def CleanForm (Kt : OpenKit) (st st' : OState D) (ds₀ : List D) : Prop :=
  List.Forall₂ (fun w w' : WRec D => w'.ds = w.ds ∧ FaceForm Kt st st' w.ds w.R w'.R) st.whites st'.whites ∧
    FaceForm Kt st st' ds₀ (outerR st ds₀) (outerR st' ds₀) ∧ (∀ p, st'.HasStrip p → st.HasStrip p) ∧
    (∀ n ∈ st'.legs, n ∈ st.legs) ∧ st'.ltr = st.ltr ∧ st'.pieces = st.pieces

theorem CleanForm.refl (Kt : OpenKit) (st : OState D) (ds₀ : List D) : CleanForm Kt st st ds₀ :=
  ⟨forall₂_refl_of fun w _ => ⟨rfl, FaceForm.refl Kt st w.ds w.R⟩, FaceForm.refl Kt st ds₀ _, fun _ h => h,
    fun _ h => h, rfl, rfl⟩

theorem CleanForm.trans {Kt : OpenKit} {s₀ s₁ s₂ : OState D} {ds₀ : List D} (h₁ : CleanForm Kt s₀ s₁ ds₀)
    (h₂ : CleanForm Kt s₁ s₂ ds₀) : CleanForm Kt s₀ s₂ ds₀ := by
  obtain ⟨w₁, o₁, s₁', l₁, t₁, p₁⟩ := h₁
  obtain ⟨w₂, o₂, s₂', l₂, t₂, p₂⟩ := h₂
  refine ⟨forall₂_compose (fun a b c hab hbc => ⟨hbc.1.trans hab.1, ?_⟩) w₁ w₂, o₁.trans o₂ s₁' l₂ t₁,
    fun p h => s₁' p (s₂' p h), fun n h => l₁ n (l₂ n h), t₂.trans t₁, p₂.trans p₁⟩
  have hb := hbc.2
  rw [hab.1] at hb
  exact hab.2.trans hb s₁' l₂ t₁

/-- **Wrapping the ghost roots** changes no face. -/
theorem cleanForm_wrapRoot (Kt : OpenKit) (st : OState D) (ds₀ : List D) : CleanForm Kt st st.wrapRoot ds₀ :=
  ⟨forall₂_refl_of fun _ _ => ⟨rfl, FaceForm.of_eq rfl fun _ => rfl⟩, FaceForm.of_eq rfl fun _ => rfl,
    fun _ h => hasStrip_wrapRoot h, fun _ h => h, rfl, rfl⟩

section Step

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ} {st : OState D}
  (hu : UInv Kt letters decs PM st) {ds₀ : List D} (hp : st.pieces = [.face ds₀])

include hu hp in
/-- **The removal of the first ghost of the trees** gives the form of the faces. -/
theorem cleanForm_dropGhost₁ {pre post : List (VRec D)} {v : VRec D} (hv : st.verts = pre ++ v :: post)
    (hg : v.tree.hasGhost = true) (hgo : ghostOf st.verts = v.tree.theGhost) :
    CleanForm Kt st (st.dropGhost₁ Kt) ds₀ := by
  set g := v.tree.theGhost with hgdef
  have hgl : st.ghostLegs = g.legs := by unfold OState.ghostLegs; rw [hgo]
  have hY : st.ghostY = g.ghostWord := by unfold OState.ghostY; rw [hgo]
  have hvm := ghost_mem_verts hv
  have hgg : g.isGhost = true := CTree.theGhost_isGhost hg
  obtain ⟨hwf, hword, -⟩ := hu.tree_ok v hvm
  have hread := (CTree.nodesRead_iff st.ltr v.tree hwf).mp hword.symm
  obtain ⟨h₁, h₂⟩ := CTree.ghost_letters st.ltr hgg (CTree.nodesRead_theGhost hread)
  have hwfg := CTree.wf_theGhost hwf
  have hnd := ghost_legs_nodup hu hv hg
  have hstrip : ∀ p ∈ g.stripPairs, st.HasStrip p := fun p hp' =>
    Or.inl ⟨v, hvm, CTree.stripPairs_theGhost hp'⟩
  have hlegs : ∀ n ∈ g.legs, n ∉ (st.dropGhost₁ Kt).legs := fun n hn h => by
    change n ∈ st.legs.filter (fun n => !decide (n ∈ st.ghostLegs)) at h
    rw [hgl] at h
    simp [hn] at h
  have hfr : ∀ L ∈ st.whites.map (·.ds) ++ facePieces st.pieces, ∀ w ∈ L,
      ∀ n ∈ st.deco.fringeLegs (st.deco.right w), n ∉ g.legs := fun L hL w hw =>
    ghost_not_fringe hu hv hg _ (uinv_right_black hu hL hw)
  have hrd : ∀ L ∈ st.whites.map (·.ds) ++ facePieces st.pieces,
      (st.dropGhost₁ Kt).deco.reading L = (st.deco.reading L).filter (ghostKeep g.legs) := fun L hL => by
    rw [OState.dropGhost₁_deco, hgl]
    exact st.deco.dropSeg_reading (hfr L hL)
  obtain ⟨e, P, Q, -, -, hse, hPQ, hseg⟩ := uinv_ghost_locate hu hv hg
  have hcase : ∀ L ∈ st.whites.map (·.ds) ++ facePieces st.pieces,
      (∀ n ∈ itemLegs (st.deco.reading L), n ∉ g.legs) ∨ ∃ A B P Q : List Item,
        st.deco.reading L = A ++ (P ++ g.items ++ Q) ++ B ∧
          ∀ n ∈ itemLegs A ++ itemLegs B ++ (itemLegs P ++ itemLegs Q), n ∉ g.legs := fun L hL => by
    have split := face_split st hseg (uinv_face_nodup hu hL) (uinv_face_white hu hL) (hfr L hL)
    by_cases hq : st.S.right e ∈ L
    · obtain ⟨A, B, hrdL, hfAB⟩ := split.1 hq
      rw [hse] at hrdL
      exact Or.inr ⟨A, B, P, Q, hrdL, fun n hn => by
        rcases List.mem_append.mp hn with hn | hn
        · exact hfAB n hn
        · exact hPQ n hn⟩
    · exact Or.inl (split.2 hq)
  have hds : ds₀ ∈ st.whites.map (·.ds) ++ facePieces st.pieces :=
    List.mem_append_right _ (by rw [hp]; exact List.mem_singleton_self _)
  refine ⟨?_, ?_, fun _ h => hasStrip_dropGhost₁ Kt h, fun n h => (List.mem_filter.mp h).1, rfl, rfl⟩
  · refine forall₂_map_of fun w hw => ⟨rfl, ?_⟩
    have hL : w.ds ∈ st.whites.map (·.ds) ++ facePieces st.pieces := List.mem_append_left _ (List.mem_map_of_mem hw)
    refine faceForm_ghost hgg hwfg hnd h₁ h₂ hstrip hlegs (hrd w.ds hL) (fun ℓ => ?_) (hcase w.ds hL)
    show ghostCap Kt.dim st.ghostY st.ghostLegs (itemLegs (st.deco.reading w.ds)) w.R
      ((itemLegs ((st.dropGhost₁ Kt).deco.reading w.ds)).map ℓ) = _
    rw [hrd w.ds hL, hgl, hY]
  · refine faceForm_ghost hgg hwfg hnd h₁ h₂ hstrip hlegs (hrd ds₀ hds) (fun ℓ => ?_) (hcase ds₀ hds)
    unfold outerR
    show rotMap (st.ghostOuter Kt) 0 _ _ = _
    unfold OState.ghostOuter
    rw [hp]
    simp only [hgl, hY]
    rw [hrd ds₀ hds, rotMap_rotMap_cancel _ (legShift_le _ _)]

include hu hp in
/-- **The removal of the first ghost of the fringes of `e`** gives the form of the faces. -/
theorem cleanForm_dropFringe₁ {e : D} (he : e ∈ st.blacks.flatten) (hg : (st.fringes e).any fringeHasGhost = true) :
    CleanForm Kt st (st.dropFringe₁ Kt e) ds₀ := by
  set g := fringeGhost (st.fringes e) with hgdef
  have hgg : g.isGhost = true := fringeGhost_isGhost hg
  obtain ⟨sh, hwfg, hread⟩ := fringe_ghost_read hu he hg
  obtain ⟨h₁, h₂⟩ := CTree.ghost_letters st.ltr hgg hread
  have hnd := fringe_ghost_nodup hu he hg
  have hstrip : ∀ p ∈ g.stripPairs, st.HasStrip p := fun p hp' => by
    obtain ⟨f, hf, hpf⟩ := stripPairs_fringeGhost hp'
    exact Or.inr ⟨e, he, f, hf, hpf⟩
  have hlegs : ∀ n ∈ g.legs, n ∉ (st.dropFringe₁ Kt e).legs := fun n hn h => by
    change n ∈ st.legs.filter (fun n => !decide (n ∈ g.legs)) at h
    simp [hn] at h
  have hcase : ∀ L ∈ st.whites.map (·.ds) ++ facePieces st.pieces,
      (∀ n ∈ itemLegs (st.deco.reading L), n ∉ g.legs) ∨ ∃ A B P Q : List Item,
        st.deco.reading L = A ++ (P ++ g.items ++ Q) ++ B ∧
          ∀ n ∈ itemLegs A ++ itemLegs B ++ (itemLegs P ++ itemLegs Q), n ∉ g.legs := fun L hL => by
    by_cases hq : st.S.right e ∈ L
    · exact Or.inr (fringe_face_block hu he hg L hL hq)
    · exact Or.inl (fringe_face_free hu he hg L hL hq)
  have hds : ds₀ ∈ st.whites.map (·.ds) ++ facePieces st.pieces :=
    List.mem_append_right _ (by rw [hp]; exact List.mem_singleton_self _)
  refine ⟨?_, ?_, fun _ h => hasStrip_dropFringe₁ Kt h, fun n h => (List.mem_filter.mp h).1, rfl, rfl⟩
  · refine forall₂_map_of fun w hw => ⟨rfl, ?_⟩
    have hL : w.ds ∈ st.whites.map (·.ds) ++ facePieces st.pieces := List.mem_append_left _ (List.mem_map_of_mem hw)
    refine faceForm_ghost hgg hwfg hnd h₁ h₂ hstrip hlegs (dropFringe₁_reading hu he hg hL) (fun ℓ => ?_)
      (hcase w.ds hL)
    show ghostCap Kt.dim g.ghostWord g.legs (itemLegs (st.deco.reading w.ds)) w.R
      ((itemLegs ((st.dropFringe₁ Kt e).deco.reading w.ds)).map ℓ) = _
    rw [dropFringe₁_reading hu he hg hL]
  · refine faceForm_ghost hgg hwfg hnd h₁ h₂ hstrip hlegs (dropFringe₁_reading hu he hg hds) (fun ℓ => ?_)
      (hcase ds₀ hds)
    unfold outerR
    rw [dropFringe₁_reading hu he hg hds]
    show rotMap (st.ghostOuterAt Kt g.legs g.ghostWord) 0 _ _ = _
    unfold OState.ghostOuterAt
    rw [hp]
    exact rotMap_rotMap_cancel _ (legShift_le _ _) ℓ

include hu hp in
/-- **The removal of the first ghost** gives the form of the faces. -/
theorem cleanForm_dropGhost : CleanForm Kt st (st.dropGhost Kt) ds₀ := by
  unfold OState.dropGhost
  split
  · rename_i h
    obtain ⟨pre, post, v, hv, hg, -, hgo⟩ := ghostVerts_split (List.any_eq_true.mp h)
    exact cleanForm_dropGhost₁ hu hp hv hg hgo
  · cases hge : st.ghostEdge with
    | none => exact CleanForm.refl Kt st ds₀
    | some e =>
        obtain ⟨he, hg⟩ := ghostEdge_some hge
        exact cleanForm_dropFringe₁ hu hp he hg

end Step

section Iterate

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}

theorem cleanForm_iterate (laws : KitLaws Kt letters decs) {ds₀ : List D} :
    ∀ (n : ℕ) (st : OState D), UInv Kt letters decs PM st → st.pieces = [.face ds₀] →
      CleanForm Kt st ((OState.dropGhost Kt)^[n] st) ds₀
  | 0, st, _, _ => CleanForm.refl Kt st ds₀
  | n + 1, st, hu, hp => by
    rw [Function.iterate_succ_apply]
    exact (cleanForm_dropGhost hu hp).trans (cleanForm_iterate laws n _ (uinv_dropGhost laws hu hp).1
      (by rw [(dropGhost_kept Kt st).2.2.1]; exact hp))

/-- **The removal of every ghost** gives the form of the faces. -/
theorem cleanForm_dropGhosts (laws : KitLaws Kt letters decs) {st : OState D} (hu : UInv Kt letters decs PM st)
    {ds₀ : List D} (hp : st.pieces = [.face ds₀]) : CleanForm Kt st (st.dropGhosts Kt) ds₀ :=
  cleanForm_iterate laws _ st hu hp

/-- **The cleaning after a move** gives the form of the faces. -/
theorem cleanForm_clean₃ (laws : KitLaws Kt letters decs) {st : OState D} (hu : UInv Kt letters decs PM st)
    {ds₀ : List D} (hp : st.pieces = [.face ds₀]) : CleanForm Kt st (st.clean₃ Kt) ds₀ := by
  obtain ⟨hu₁, -⟩ := uinv_dropGhosts laws hu hp
  have hp₁ : (st.dropGhosts Kt).pieces = [.face ds₀] := by rw [dropGhosts_pieces]; exact hp
  exact ((cleanForm_dropGhosts laws hu hp).trans (cleanForm_wrapRoot Kt _ ds₀)).trans
    (cleanForm_dropGhosts laws (uinv_wrapRoot hu₁) hp₁)

/-- **The inner white faces after the cleaning** (in the same order, with the same darts): each reads, at every
labelling, the sum over the sides of some strip pairs of the state, read in the face and no longer summed after the
cleaning, of the product of their cups and the map before, on the reading with those sides removed. -/
theorem white_clean₃_form (laws : KitLaws Kt letters decs) {st : OState D} (hu : UInv Kt letters decs PM st)
    {ds₀ : List D} (hp : st.pieces = [.face ds₀]) :
    List.Forall₂ (fun w w' : WRec D => w'.ds = w.ds ∧ FaceForm Kt st (st.clean₃ Kt) w.ds w.R w'.R) st.whites
      (st.clean₃ Kt).whites :=
  (cleanForm_clean₃ laws hu hp).1

/-- **The outer face after the cleaning**: the rotated outer map reads, at every labelling, the sum over the sides of
some strip pairs of the state, read in the outer face and no longer summed after the cleaning, of the product of
their cups and the rotated outer map before, on the reading with those sides removed. -/
theorem outer_clean₃_form (laws : KitLaws Kt letters decs) {st : OState D} (hu : UInv Kt letters decs PM st)
    {ds₀ : List D} (hp : st.pieces = [.face ds₀]) :
    FaceForm Kt st (st.clean₃ Kt) ds₀ (outerR st ds₀) (outerR (st.clean₃ Kt) ds₀) :=
  (cleanForm_clean₃ laws hu hp).2.1

end Iterate

end SymPlGH.Decision.Even.Open
