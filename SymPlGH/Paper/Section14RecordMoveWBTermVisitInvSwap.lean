module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvItemTyped

/-!
# The unshaded bigon on records: a content replaced with its form (proof of Lemma 14.23, `Boxes`)

A cup placed in a content and a rotation of a content both append nodes and replace the content of one face and its
form: the old content `c` and its map `m` become arguments of the new nodes, and the new content `c'` and map `m'` are
new nodes that nothing refers to (`Record.FaceSwap`). Such a replacement keeps each node referred to at most once as
an argument and once as a map (`FaceSwap.exprsLinear`), the contents free (`FaceSwap.contentsFree`), the maps of the
forms free (`FaceSwap.mapsFree`) and the forms of distinct nodes with distinct maps (`FaceSwap.formsNodup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- **The content of the face `fi` and its form `fm` replaced by the new nodes `new`**, with the new form `fm'`. -/
structure Record.FaceSwap (s s' : Record) (fi : ℕ) (fm fm' : BVForm) (new : List ENode) : Prop where
  program : ∃ more : WordProgram, s'.program = s.program ++ more
  exprs : s'.exprs = s.exprs ++ new
  forms : s'.forms = s.forms.map (fun h => if h.node = fm.node then fm' else h)
  faces : s'.faces = s.faces.modify fi (fun f => (f.1, f.2.1, fm'.node))
  face : fi < s.faces.length
  content : s.contentOf fi = fm.node
  mem : fm ∈ s.forms
  node_new : s.exprs.length ≤ fm'.node ∧ fm'.node < s'.exprs.length
  map_new : s.exprs.length ≤ fm'.map ∧ fm'.map < s'.exprs.length
  node_ne_map : fm'.node ≠ fm'.map
  argRefs : ∃ X : List ℕ, (new.flatMap ENode.argRefs).Perm (fm.node :: fm.map :: X) ∧ X.Nodup ∧
    (∀ x ∈ X, s.exprs.length ≤ x ∧ x ≠ fm'.node ∧ x ≠ fm'.map)
  mapRefs : new.flatMap ENode.mapRefs = []

theorem flatMap_refs_of_mapRefs : ∀ new : List ENode, new.flatMap ENode.mapRefs = [] →
    new.flatMap ENode.refs = new.flatMap ENode.argRefs
  | [], _ => rfl
  | e :: new, h => by
    simp only [List.flatMap_cons, List.append_eq_nil_iff] at h ⊢
    rw [flatMap_refs_of_mapRefs new h.2]
    congr 1
    cases e <;> simp_all [ENode.mapRefs, ENode.argRefs, ENode.refs]

theorem map_content_modify (l : List (List ℕ × List (List RItem) × ℕ)) (i c : ℕ) :
    (l.modify i (fun f => (f.1, f.2.1, c))).map (fun f => f.2.2) = (l.map fun f => f.2.2).set i c := by
  apply List.ext_getElem (by simp)
  intro j h₁ h₂
  simp only [List.getElem_map, List.getElem_modify, List.getElem_set]
  split <;> rfl

theorem set_mem_cases {α : Type} {l : List α} {i : ℕ} {b x : α} (h : x ∈ l.set i b) :
    x = b ∨ ∃ j, ∃ hj : j < l.length, j ≠ i ∧ l[j] = x := by
  obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.mp h
  rw [List.getElem_set] at e
  split at e
  · exact Or.inl e.symm
  · next hne => exact Or.inr ⟨j, by simpa using hj, Ne.symm hne, e⟩

theorem not_mem_set_of_nodup {α : Type} {l : List α} (hl : l.Nodup) {i : ℕ} (hi : i < l.length) {b : α}
    (hb : b ≠ l[i]) : l[i] ∉ l.set i b := by
  intro h
  rcases set_mem_cases h with e | ⟨j, hj, hne, e⟩
  · exact hb e.symm
  · exact hne ((List.Nodup.getElem_inj_iff hl).mp e)

theorem mem_forms_replace {fs : List BVForm} {c : ℕ} {g h : BVForm}
    (hh : h ∈ fs.map (fun x => if x.node = c then g else x)) : h = g ∨ (h ∈ fs ∧ h.node ≠ c) := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hh
  split
  · exact Or.inl rfl
  · next hne => exact Or.inr ⟨hx, hne⟩

namespace Record.FaceSwap

variable {s s' : Record} {fi : ℕ} {fm fm' : BVForm} {new : List ENode}

theorem extends_ (h : s.FaceSwap s' fi fm fm' new) : s.Extends s' := ⟨h.program, ⟨new, h.exprs⟩⟩

theorem content_mem (h : s.FaceSwap s' fi fm fm' new) : ∃ f ∈ s.faces, f.2.2 = fm.node := by
  refine ⟨s.faces[fi]'h.face, List.getElem_mem _, ?_⟩
  have := h.content
  simp only [Record.contentOf] at this
  rw [List.getD_eq_getElem _ _ h.face] at this
  exact this

theorem lt_of_argRefs (hBk : s.ExprsBackward) {c : ℕ} (hc : c ∈ s.exprs.flatMap ENode.argRefs) : c < s.exprs.length := by
  obtain ⟨e, he, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  exact lt_trans (hBk i hi c (argRefs_sub_refs _ c hc)) hi

/-- **Each node is still referred to at most once as an argument and once as a map.** -/
theorem exprsLinear (h : s.FaceSwap s' fi fm fm' new) (hL : s.ExprsLinear) (hBk : s.ExprsBackward)
    (hcf : s.ContentsFree) (hmf : fm.map ∉ s.exprs.flatMap ENode.argRefs)
    (hmc : ∀ f ∈ s.faces, fm.map ≠ f.2.2) (hlt : fm.node < s.exprs.length ∧ fm.map < s.exprs.length) :
    s'.ExprsLinear := by
  obtain ⟨X, hX, hXn, hXb⟩ := h.argRefs
  have hnc : fm.node ∉ s.exprs.flatMap ENode.refs := by
    obtain ⟨f, hf, e⟩ := h.content_mem
    rw [← e]; exact hcf.2 f hf
  have hnc' : fm.node ∉ s.exprs.flatMap ENode.argRefs := fun hm => hnc (by
    obtain ⟨x, hx, hm⟩ := List.mem_flatMap.mp hm
    exact List.mem_flatMap.mpr ⟨x, hx, argRefs_sub_refs x _ hm⟩)
  have hnm : fm.node ≠ fm.map := by
    obtain ⟨f, hf, e⟩ := h.content_mem
    intro e'; exact hmc f hf (e'.symm.trans e.symm)
  refine exprsLinear_extend h.exprs hL ?_ ?_ h.mapRefs
  · refine hX.nodup_iff.mpr ?_
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨fun hm => ?_, hXn⟩⟩
    · simp only [List.mem_cons, not_or]
      exact ⟨hnm, fun hm => by have := (hXb _ hm).1; omega⟩
    · have := (hXb _ hm).1; omega
  · intro c hc
    rcases List.mem_cons.mp (hX.subset hc) with rfl | hc
    · exact hnc'
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact hmf
      · intro hm
        have := lt_of_argRefs hBk hm
        have := (hXb c hc).1
        omega

/-- The nodes and maps of the forms and the contents lie below the old nodes. -/
structure OldBelow (s : Record) : Prop where
  forms : ∀ h ∈ s.forms, h.node < s.exprs.length ∧ h.map < s.exprs.length
  faces : ∀ f ∈ s.faces, f.2.2 < s.exprs.length

theorem refs_new (h : s.FaceSwap s' fi fm fm' new) {c : ℕ} (hc : c ∈ new.flatMap ENode.refs) :
    c = fm.node ∨ c = fm.map ∨ (s.exprs.length ≤ c ∧ c ≠ fm'.node ∧ c ≠ fm'.map) := by
  obtain ⟨X, hX, -, hXb⟩ := h.argRefs
  rw [flatMap_refs_of_mapRefs new h.mapRefs] at hc
  rcases List.mem_cons.mp (hX.subset hc) with e | hc
  · exact Or.inl e
  · rcases List.mem_cons.mp hc with e | hc
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (hXb c hc))

theorem lt_of_refs (hBk : s.ExprsBackward) {c : ℕ} (hc : c ∈ s.exprs.flatMap ENode.refs) : c < s.exprs.length := by
  obtain ⟨e, he, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  exact lt_trans (hBk i hi c hc) hi

/-- **The contents stay free.** -/
theorem contentsFree (h : s.FaceSwap s' fi fm fm' new) (hO : OldBelow s) (hBk : s.ExprsBackward)
    (hcf : s.ContentsFree) (hmc : ∀ f ∈ s.faces, fm.map ≠ f.2.2) : s'.ContentsFree := by
  have hfi := h.face
  have hcon : (s.faces.map fun f => f.2.2)[fi]'(by simpa using hfi) = fm.node := by
    have := h.content
    simp only [Record.contentOf] at this
    rw [List.getD_eq_getElem _ _ hfi] at this
    simpa using this
  have hL : s'.faces.map (fun f => f.2.2) = (s.faces.map fun f => f.2.2).set fi fm'.node := by
    rw [h.faces, map_content_modify]
  have hnot : fm'.node ∉ s.faces.map fun f => f.2.2 := by
    intro hm
    obtain ⟨f, hf, e⟩ := List.mem_map.mp hm
    have := hO.faces f hf
    have := h.node_new.1
    omega
  refine ⟨by rw [hL]; exact hcf.1.set hnot, fun f hf hm => ?_⟩
  have hc : f.2.2 ∈ (s.faces.map fun f => f.2.2).set fi fm'.node := by
    rw [← hL]; exact List.mem_map.mpr ⟨f, hf, rfl⟩
  have hnode : f.2.2 ≠ fm.node := by
    intro e
    rw [e, ← hcon] at hc
    refine not_mem_set_of_nodup hcf.1 (by simpa using hfi) ?_ hc
    rw [hcon]
    have := h.node_new.1
    have := (hO.forms fm h.mem).1
    omega
  rw [h.exprs, List.flatMap_append, List.mem_append] at hm
  rcases set_mem_cases hc with e | ⟨j, hj, -, e⟩
  · rcases hm with hm | hm
    · have := lt_of_refs hBk hm
      have := h.node_new.1
      omega
    · rcases h.refs_new hm with e' | e' | ⟨-, e', -⟩
      · rw [e] at e'
        have := h.node_new.1
        have := (hO.forms fm h.mem).1
        omega
      · rw [e] at e'
        have := h.node_new.1
        have := (hO.forms fm h.mem).2
        omega
      · exact e' e
  · have hfj : s.faces[j]'(by simpa using hj) ∈ s.faces := List.getElem_mem _
    have e₂ : f.2.2 = (s.faces[j]'(by simpa using hj)).2.2 := by rw [← e]; simp
    rcases hm with hm | hm
    · exact hcf.2 _ hfj (e₂ ▸ hm)
    · rcases h.refs_new hm with e' | e' | ⟨hge, -, -⟩
      · exact hnode e'
      · exact hmc _ hfj (e'.symm.trans e₂)
      · have := hO.faces _ hfj
        omega

/-- The contents after the replacement: the new content, or an old content of another face. -/
theorem content_cases (h : s.FaceSwap s' fi fm fm' new) (hcf : s.ContentsFree) {f : List ℕ × List (List RItem) × ℕ}
    (hf : f ∈ s'.faces) : f.2.2 = fm'.node ∨ ∃ g ∈ s.faces, g.2.2 = f.2.2 ∧ g.2.2 ≠ fm.node := by
  have hfi := h.face
  have hL : s'.faces.map (fun f => f.2.2) = (s.faces.map fun f => f.2.2).set fi fm'.node := by
    rw [h.faces, map_content_modify]
  have hc : f.2.2 ∈ (s.faces.map fun f => f.2.2).set fi fm'.node := by
    rw [← hL]; exact List.mem_map.mpr ⟨f, hf, rfl⟩
  rcases set_mem_cases hc with e | ⟨j, hj, hne, e⟩
  · exact Or.inl e
  · right
    have hj' : j < s.faces.length := by simpa using hj
    refine ⟨s.faces[j], List.getElem_mem _, by rw [← e]; simp, fun e' => hne ?_⟩
    have hcon : s.faces[fi].2.2 = fm.node := by
      have := h.content
      simp only [Record.contentOf] at this
      rwa [List.getD_eq_getElem _ _ hfi] at this
    have := (List.Nodup.getElem_inj_iff hcf.1 (i := j) (j := fi) (hi := hj) (hj := by simpa using hfi)).mp
      (by simp [e', hcon])
    exact this

/-- **The maps of the forms stay free**, when the new form's map is referred to by no node. -/
theorem mapsFree (h : s.FaceSwap s' fi fm fm' new) (hO : OldBelow s) (hBk : s.ExprsBackward)
    (hcf : s.ContentsFree)
    (hmf : ∀ fm ∈ s.forms, fm.map ∉ s.exprs.flatMap ENode.argRefs ∧
      (fm.map ∈ s.exprs.flatMap ENode.mapRefs → ∃ b, s.exprs[fm.node]? = some (.apply fm.map b)) ∧
      ∀ f ∈ s.faces, fm.map ≠ f.2.2)
    (hnd : (s.forms.map BVForm.node).Nodup ∧ (s.forms.map BVForm.map).Nodup) :
    ∀ g ∈ s'.forms, g.map ∉ s'.exprs.flatMap ENode.argRefs ∧
      (g.map ∈ s'.exprs.flatMap ENode.mapRefs → ∃ b, s'.exprs[g.node]? = some (.apply g.map b)) ∧
      ∀ f ∈ s'.faces, g.map ≠ f.2.2 := by
  have hargs : s'.exprs.flatMap ENode.argRefs = s.exprs.flatMap ENode.argRefs ++ new.flatMap ENode.argRefs := by
    rw [h.exprs, List.flatMap_append]
  have hmaps : s'.exprs.flatMap ENode.mapRefs = s.exprs.flatMap ENode.mapRefs := by
    rw [h.exprs, List.flatMap_append, h.mapRefs, List.append_nil]
  have hnewref : ∀ c ∈ new.flatMap ENode.argRefs, c ∈ new.flatMap ENode.refs := fun c hc => by
    rw [flatMap_refs_of_mapRefs new h.mapRefs]; exact hc
  have hlt_map : ∀ c ∈ s.exprs.flatMap ENode.mapRefs, c < s.exprs.length := fun c hc => by
    obtain ⟨e, he, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    refine lt_trans (hBk i hi c ?_) hi
    cases hx : s.exprs[i] <;> simp_all [ENode.mapRefs, ENode.refs]
  have hm₀ := (hO.forms fm h.mem)
  intro g hg
  rw [h.forms] at hg
  rcases mem_forms_replace hg with rfl | ⟨hg, hgn⟩
  · refine ⟨fun hm => ?_, fun hm => ?_, fun f hf e => ?_⟩
    · rw [hargs, List.mem_append] at hm
      rcases hm with hm | hm
      · have := lt_of_argRefs hBk hm; have := h.map_new.1; omega
      · rcases h.refs_new (hnewref _ hm) with e | e | ⟨-, -, e⟩
        · have := h.map_new.1; omega
        · have := h.map_new.1; omega
        · exact e rfl
    · rw [hmaps] at hm
      have := hlt_map _ hm; have := h.map_new.1; omega
    · rcases h.content_cases hcf hf with e' | ⟨f₀, hf₀, e', -⟩
      · exact h.node_ne_map (e'.symm.trans e.symm)
      · have := hO.faces f₀ hf₀; have := h.map_new.1; omega
  · obtain ⟨a₁, a₂, a₃⟩ := hmf g hg
    have hgm : g.map ≠ fm.map := by
      intro e
      have := List.inj_on_of_nodup_map hnd.2 hg h.mem e
      exact hgn (this ▸ rfl)
    have hgc : g.map ≠ fm.node := by
      obtain ⟨f, hf, e⟩ := h.content_mem
      rw [← e]; exact a₃ f hf
    refine ⟨fun hm => ?_, fun hm => ?_, fun f hf e => ?_⟩
    · rw [hargs, List.mem_append] at hm
      rcases hm with hm | hm
      · exact a₁ hm
      · rcases h.refs_new (hnewref _ hm) with e | e | ⟨hge, -, -⟩
        · exact hgc e
        · exact hgm e
        · have := (hO.forms g hg).2; omega
    · rw [hmaps] at hm
      obtain ⟨b, hb⟩ := a₂ hm
      refine ⟨b, ?_⟩
      rw [h.exprs, List.getElem?_append_left (hO.forms g hg).1]
      exact hb
    · rcases h.content_cases hcf hf with e' | ⟨f₀, hf₀, e', -⟩
      · have := h.node_new.1; have := (hO.forms g hg).2; omega
      · exact a₃ f₀ hf₀ (e.trans e'.symm)

/-- **The forms stay of distinct nodes with distinct maps.** -/
theorem formsNodup (h : s.FaceSwap s' fi fm fm' new) (hO : OldBelow s)
    (hnd : (s.forms.map BVForm.node).Nodup ∧ (s.forms.map BVForm.map).Nodup) :
    (s'.forms.map BVForm.node).Nodup ∧ (s'.forms.map BVForm.map).Nodup := by
  rw [h.forms, List.map_map, List.map_map]
  have key : ∀ (F : BVForm → ℕ), (s.forms.map F).Nodup → (∀ g ∈ s.forms, F g < s.exprs.length) →
      s.exprs.length ≤ F fm' → (∀ g ∈ s.forms, g.node ≠ fm.node → F g ≠ F fm) →
      (s.forms.map (F ∘ fun x => if x.node = fm.node then fm' else x)).Nodup := by
    intro F hF hlt hge hne
    refine List.Nodup.map_on ?_ (List.Nodup.of_map _ hF)
    intro x hx y hy e
    simp only [Function.comp_apply] at e
    by_cases hxn : x.node = fm.node <;> by_cases hyn : y.node = fm.node <;> simp only [hxn, hyn, if_true,
      if_false] at e
    · exact (List.inj_on_of_nodup_map hnd.1 hx hy (hxn.trans hyn.symm))
    · have := hlt y hy; omega
    · have := hlt x hx; omega
    · exact List.inj_on_of_nodup_map hF hx hy e
  exact ⟨key BVForm.node hnd.1 (fun g hg => (hO.forms g hg).1) h.node_new.1 (fun g _ hg => hg),
    key BVForm.map hnd.2 (fun g hg => (hO.forms g hg).2) h.map_new.1 fun g hg hgn e =>
      hgn (List.inj_on_of_nodup_map hnd.2 hg h.mem e ▸ rfl)⟩

end Record.FaceSwap

end SymPlGH.Paper.Section14Record
