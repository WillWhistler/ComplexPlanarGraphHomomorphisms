module

public import SymPlGH.Paper.Section14RecordMoveWBClearRelistStage

/-!
# The form set aside by a change of listing (proof of Theorem 14.10, `Clearing`)

When the face `fi` is listed from another dart (`Record.relistPlain`), its new content `n` is the old content rotated
by the letters of the items read first, and the stored form `fm` of the old content is set aside. The facts that let
the rotated content get its form later, across a node of the program for the dual of these letters, are collected in
`WrapGhost`: the old form is still sound, its map is referred to by no node as an argument, the nodes below it are distinct, is the map of no stored
form and no content, and the nodes below it lie below no other map and no other content; the node `n` rotates the old
content, whose items split at the items read first. The relisted record has them (`relistPlain_ghost`), and its
forms are sound with a form for every face but the relisted one (`relistPlain_formsSoundOff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- **The facts of a form set aside**: the form `fm` of the old content, the node `n` rotating that content by the
`kk` letters of the items `T₁`, the old content reading `T₁` then `T₂`. -/
structure WrapGhost (K : RecordKit) (Kt : OpenKit) (s : Record) (fm : BVForm) (n kk : ℕ) (T₁ T₂ : List Item) :
    Prop where
  sound : s.FormSoundAt K Kt fm
  free : fm.map ∉ s.exprs.flatMap ENode.argRefs
  belowNodup : (s.below (s.exprs.length + 1) fm.map).Nodup
  forms : ∀ g ∈ s.forms, g.map ≠ fm.map ∧ g.node ≠ n ∧
    ∀ x ∈ s.below (s.exprs.length + 1) g.map, x ∉ s.below (s.exprs.length + 1) fm.map
  faces : ∀ f ∈ s.faces, fm.map ≠ f.2.2 ∧
    (f.2.2 ≠ n → ∀ x ∈ s.below (s.exprs.length + 1) f.2.2, x ∉ s.below (s.exprs.length + 1) fm.map)
  node : s.exprs[n]? = some (.rotate fm.node kk)
  letters : (itemsWord s.program T₁).length = kk
  nodeLegs : s.exprLegs K fm.node = some ([], T₁ ++ T₂)
  mapLegs : ∃ S, s.exprLegs K fm.map = some (S, T₁ ++ T₂)
  ne : ∀ it ∈ T₁, it.word s.program ≠ []
  inProgram : ∀ it ∈ T₁ ++ T₂, it.InProgram s.program
  banks : OptBank (fun s b => K.bank s (K.wire b)) true fm.right ∧
    OptBank (fun s b => K.bank s (K.wire b)) false fm.left
  gen : K.gen (nodeValue K s fm.map).src (nodeValue K s fm.map).tgt (nodeValue K s fm.map).f

/-- A sound form stays sound when nodes are appended. -/
theorem Record.FormSoundAt.extend' {K : RecordKit} {Kt : OpenKit} {s s' : Record} (hO : OldExprs K s)
    (h : s.Extends s') {fm : BVForm} (hf : s.FormSoundAt K Kt fm) : s'.FormSoundAt K Kt fm := by
  obtain ⟨hn, hm, hs, hF⟩ := hf
  refine ⟨lt_of_lt_of_le hn h.length_le, lt_of_lt_of_le hm h.length_le, ?_⟩
  rw [nodeValue_extend hO.detached h hO.backward hO.below _ hn, nodeValue_extend hO.detached h hO.backward hO.below _ hm]
  exact ⟨hs, hF⟩

/-- Distinct members of a list whose images are disjoint pairwise have disjoint images. -/
theorem disjoint_of_nodup_flatMap {β : Type} {l : List ℕ} {g : ℕ → List β} (h : (l.flatMap g).Nodup) {a b : ℕ}
    (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) : ∀ x ∈ g a, x ∉ g b := by
  rw [List.nodup_flatMap] at h
  have : Std.Symm (fun x y => (g x).Disjoint (g y)) := ⟨fun _ _ hxy => hxy.symm⟩
  have := h.2.forall ha hb hab
  exact fun x hx hx' => this hx hx'

section Relist

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {r : Record} {fi j : ℕ}
  (hS : StageInv K letters r) (hK : K.DetachedLocal) (hfi : fi < r.faces.length)
  (hj : j ≤ (r.faceGet fi).2.1.length)

include hS hK hfi in
/-- **The relisted record has sound forms with a form for every face but the relisted one.** -/
theorem relistPlain_formsSoundOff (hF : r.FormsSound K Kt) :
    (r.relistPlain fi j).FormsSoundOff K Kt r.exprs.length := by
  have hO : OldExprs K r := ⟨hS.backward, hS.exprsBelow, hS.typed, hK⟩
  obtain ⟨h1, h2⟩ := (formsSound_iff K Kt r).mp hF
  refine ⟨fun fm hfm => (h1 fm (List.mem_of_mem_filter hfm)).extend' hO relistPlain_extends, fun f hf hne => ?_⟩
  rcases mem_relistPlain_faces hf with rfl | ⟨i, hi, hne', rfl⟩
  · exact absurd rfl hne
  · obtain ⟨g, hg, hgn⟩ := h2 _ (List.getElem_mem hi)
    refine ⟨g, List.mem_filter.mpr ⟨hg, ?_⟩, hgn⟩
    have hnd := hS.contentsFree.1
    simp only [decide_eq_true_eq, ne_eq]
    intro e
    apply hne'
    have h' : (r.faces.map fun f => f.2.2)[i]'(by simpa using hi) =
        (r.faces.map fun f => f.2.2)[fi]'(by simpa using hfi) := by
      simp only [List.getElem_map]; rw [← hgn, e, faceGet_eq hfi]
    exact (List.Nodup.getElem_inj_iff hnd).mp h'

include hS hK hfi hj in
/-- **The relisted record keeps the facts of the form set aside.** -/
theorem relistPlain_ghost {fm : BVForm} (hfm : fm ∈ r.forms) (hfn : fm.node = (r.faceGet fi).2.2)
    (hsound : r.FormSoundAt K Kt fm) :
    ∃ T₁ T₂, WrapGhost K Kt (r.relistPlain fi j) fm r.exprs.length (r.relistLetters fi j) T₁ T₂ ∧
      itemsWord r.program T₁ = (r.relistFront fi j).flatMap r.itemWord := by
  have hO : OldExprs K r := ⟨hS.backward, hS.exprsBelow, hS.typed, hK⟩
  have hmem := faceGet_mem hfi
  obtain ⟨TA, TB, hl, hlen, hne, hon, hwA, -, -⟩ := relistPlain_split hS hfi hj
  obtain ⟨hnl, hml⟩ := form_lt' hS hfm
  obtain ⟨h1, h2, h3⟩ := hS.mapsFree fm hfm
  obtain ⟨s1, s2, s3⟩ := hS.belowSep
  have hclt := relist_contents_lt hS
  refine ⟨TA, TB, ⟨hsound.extend' hO relistPlain_extends, ?_, ?_, fun g hg => ?_, fun f hf => ?_, ?_, hlen, ?_, ?_,
    hne, hon, ⟨fun b hb => (hS.formsInBanks fm hfm).1 b hb, fun b hb => (hS.formsInBanks fm hfm).2 b hb⟩, ?_⟩, hwA⟩
  · rw [relist_argRefs]
    intro h
    rcases List.mem_append.mp h with h | h
    · exact h1 h
    · exact h3 _ hmem (List.mem_singleton.mp h)
  · rw [relist_below_old hS hml]
    exact (List.nodup_flatMap.mp s2).1 _ (List.mem_map_of_mem hfm)
  · have hg' := List.mem_of_mem_filter hg
    have hgc : g.node ≠ (r.faceGet fi).2.2 := by simpa using (List.mem_filter.mp hg).2
    have hgfm : g.map ≠ fm.map := by
      intro e
      apply hgc
      rw [← hfn, List.inj_on_of_nodup_map hS.formsNodup.2 hg' hfm e]
    refine ⟨hgfm, by have := (form_lt' hS hg').1; omega, fun x hx hx' => ?_⟩
    rw [relist_below_old hS (form_lt' hS hg').2] at hx
    rw [relist_below_old hS hml] at hx'
    exact disjoint_of_nodup_flatMap s2 (List.mem_map_of_mem hg') (List.mem_map_of_mem hfm) hgfm x hx hx'
  · rcases mem_relistPlain_faces hf with rfl | ⟨i, hi, hne', rfl⟩
    · refine ⟨by simp only [Record.relistFace]; omega, fun h => absurd rfl h⟩
    · refine ⟨h3 _ (List.getElem_mem hi), fun hne x hx hx' => ?_⟩
      rw [relist_below_old hS (hclt _ (List.getElem_mem hi))] at hx
      rw [relist_below_old hS hml] at hx'
      refine s3 _ (List.getElem_mem hi) fm hfm ?_ x hx hx'
      rw [hfn, faceGet_eq hfi]
      intro e
      apply hne'
      have h' : (r.faces.map fun f => f.2.2)[i]'(by simpa using hi) =
          (r.faces.map fun f => f.2.2)[fi]'(by simpa using hfi) := by
        simp only [List.getElem_map]; exact e.symm
      exact (List.Nodup.getElem_inj_iff hS.contentsFree.1).mp h'
  · rw [relistPlain_exprs, hfn]; simp [Record.relistNode]
  · rw [relist_old_legs hS hK hnl, hfn, hl]
  · obtain ⟨src, tgt, e1, e2⟩ := hS.formItems fm hfm
    rw [hfn, hl] at e1
    cases e1
    exact ⟨src, by rw [relist_old_legs hS hK hml, e2]⟩
  · rw [relist_old_value hS hK hml]; exact hS.formsGen fm hfm

end Relist

end SymPlGH.Paper.Section14Record
