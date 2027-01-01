module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvItems
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvSwap

/-!
# The unshaded bigon on records: a content replaced by an applied form (Theorem 14.10, `The content`)

The emitted vector on the disk is `G` applied to a base vector: its nodes refer to the map `J` of the old form once,
as an argument, to fresh nodes, and to the new map `G` once, as the map of the application; the old content is
dropped (`Record.ApplySwap`). Such a replacement keeps the expressions linear and backward, the contents and the maps
of the forms free, and the forms of distinct nodes with distinct maps.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

theorem ENode.refs_eq_vi (e : ENode) : e.refs = e.argRefs ++ e.mapRefs := by
  cases e <;> rfl

/-- **The content of the face `fi` and its form `fm` replaced by the nodes `new`, ending in an application**, with
the new form `fm'`: the new nodes refer to the old map once as an argument and to fresh nodes, and to the new map
once, as the map of the application at the new node. -/
structure Record.ApplySwap (s s' : Record) (fi : ℕ) (fm fm' : BVForm) (new : List ENode) : Prop where
  program : ∃ more : WordProgram, s'.program = s.program ++ more
  exprs : s'.exprs = s.exprs ++ new
  forms : s'.forms = s.forms.map (fun h => if h.node = fm.node then fm' else h)
  faces : s'.faces = s.faces.modify fi (fun f => (f.1, f.2.1, fm'.node))
  face : fi < s.faces.length
  content : (s.faces.getD fi ([], [], 0)).2.2 = fm.node
  mem : fm ∈ s.forms
  node_new : s.exprs.length ≤ fm'.node ∧ fm'.node < s'.exprs.length
  map_new : s.exprs.length ≤ fm'.map ∧ fm'.map < s'.exprs.length
  node_ne_map : fm'.node ≠ fm'.map
  argRefs : ∃ X : List ℕ, (new.flatMap ENode.argRefs).Perm (fm.map :: X) ∧ X.Nodup ∧
    (∀ x ∈ X, s.exprs.length ≤ x ∧ x ≠ fm'.node ∧ x ≠ fm'.map)
  mapRefs : new.flatMap ENode.mapRefs = [fm'.map]
  applied : ∃ b, s'.exprs[fm'.node]? = some (.apply fm'.map b)

namespace Record.ApplySwap

variable {s s' : Record} {fi : ℕ} {fm fm' : BVForm} {new : List ENode}

theorem applyExtends (h : s.ApplySwap s' fi fm fm' new) : s.Extends s' := ⟨h.program, ⟨new, h.exprs⟩⟩

theorem lt_of_mapRefs (hBk : s.ExprsBackward) {c : ℕ} (hc : c ∈ s.exprs.flatMap ENode.mapRefs) : c < s.exprs.length := by
  obtain ⟨e, he, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  exact lt_trans (hBk i hi c (by rw [ENode.refs_eq_vi]; exact List.mem_append_right _ hc)) hi

theorem new_refs (h : s.ApplySwap s' fi fm fm' new) {c : ℕ} (hc : c ∈ new.flatMap ENode.refs) :
    c = fm.map ∨ (s.exprs.length ≤ c ∧ c ≠ fm'.node) := by
  obtain ⟨X, hX, -, hXb⟩ := h.argRefs
  obtain ⟨e, he, hc⟩ := List.mem_flatMap.mp hc
  rw [ENode.refs_eq_vi, List.mem_append] at hc
  rcases hc with hc | hc
  · rcases List.mem_cons.mp (hX.subset (List.mem_flatMap.mpr ⟨e, he, hc⟩)) with rfl | hc
    · exact Or.inl rfl
    · exact Or.inr ⟨(hXb c hc).1, (hXb c hc).2.1⟩
  · have := h.mapRefs ▸ List.mem_flatMap.mpr ⟨e, he, hc⟩
    simp only [List.mem_singleton] at this
    subst this
    exact Or.inr ⟨h.map_new.1, h.node_ne_map.symm⟩

/-- **The expressions stay linear.** -/
theorem applyLinear (h : s.ApplySwap s' fi fm fm' new) (hL : s.ExprsLinear) (hBk : s.ExprsBackward)
    (hmf : fm.map ∉ s.exprs.flatMap ENode.argRefs) (hlt : fm.map < s.exprs.length) : s'.ExprsLinear := by
  obtain ⟨X, hX, hXn, hXb⟩ := h.argRefs
  intro j
  rw [h.exprs, List.flatMap_append, List.flatMap_append, List.count_append, List.count_append, h.mapRefs]
  have hnd : (new.flatMap ENode.argRefs).Nodup := hX.nodup_iff.mpr (List.nodup_cons.mpr
    ⟨fun hm => by have := (hXb _ hm).1; omega, hXn⟩)
  constructor
  · by_cases hj : j ∈ new.flatMap ENode.argRefs
    · have h0 : (s.exprs.flatMap ENode.argRefs).count j = 0 := by
        refine List.count_eq_zero.mpr fun hm => ?_
        rcases List.mem_cons.mp (hX.subset hj) with rfl | hj'
        · exact hmf hm
        · have := FaceSwap.lt_of_argRefs hBk hm; have := (hXb j hj').1; omega
      have h1 := List.nodup_iff_count_le_one.mp hnd j
      omega
    · have h0 : (new.flatMap ENode.argRefs).count j = 0 := List.count_eq_zero.mpr hj
      have h1 := (hL j).1
      omega
  · by_cases hj : j = fm'.map
    · subst hj
      have h0 : (s.exprs.flatMap ENode.mapRefs).count fm'.map = 0 := by
        refine List.count_eq_zero.mpr fun hm => ?_
        have := lt_of_mapRefs hBk hm; have := h.map_new.1; omega
      simp [h0]
    · have h1 := (hL j).2
      simp [List.count_cons, Ne.symm hj, h1]

/-- **The expressions still refer backwards.** -/
theorem applyBackward (h : s.ApplySwap s' fi fm fm' new) (hBk : s.ExprsBackward)
    (hnew : ∀ k (hk : k < new.length), ∀ c ∈ new[k].refs, c < s.exprs.length + k) : s'.ExprsBackward := by
  refine exprsBackward_extend h.applyExtends hBk fun i hi hle c hc => ?_
  have hk : i - s.exprs.length < new.length := by rw [h.exprs, List.length_append] at hi; omega
  have e : s'.exprs[i] = new[i - s.exprs.length] := by
    simp only [h.exprs]; rw [List.getElem_append_right (by omega)]
  rw [e] at hc
  have := hnew _ hk c hc
  omega

/-- **The contents stay free.** -/
theorem applyContentsFree (h : s.ApplySwap s' fi fm fm' new) (hO : FaceSwap.OldBelow s) (hBk : s.ExprsBackward)
    (hcf : s.ContentsFree) (hmc : ∀ f ∈ s.faces, fm.map ≠ f.2.2) : s'.ContentsFree := by
  have hfi := h.face
  have hL : s'.faces.map (fun f => f.2.2) = (s.faces.map fun f => f.2.2).set fi fm'.node := by
    rw [h.faces, map_content_modify]
  have hnot : fm'.node ∉ s.faces.map fun f => f.2.2 := by
    intro hm
    obtain ⟨f, hf, e⟩ := List.mem_map.mp hm
    have := hO.faces f hf; have := h.node_new.1; omega
  refine ⟨by rw [hL]; exact hcf.1.set hnot, fun f hf hm => ?_⟩
  have hc : f.2.2 ∈ (s.faces.map fun f => f.2.2).set fi fm'.node := by
    rw [← hL]; exact List.mem_map.mpr ⟨f, hf, rfl⟩
  rw [h.exprs, List.flatMap_append, List.mem_append] at hm
  rcases set_mem_cases hc with e | ⟨j, hj, -, e⟩
  · rw [e] at hm
    rcases hm with hm | hm
    · have := FaceSwap.lt_of_refs hBk hm; have := h.node_new.1; omega
    · rcases h.new_refs hm with e' | ⟨-, e'⟩
      · have := (hO.forms fm h.mem).2; have := h.node_new.1; omega
      · exact e' rfl
  · have hj' : j < s.faces.length := by simpa using hj
    have hg : s.faces[j] ∈ s.faces := List.getElem_mem _
    have e' : f.2.2 = s.faces[j].2.2 := by rw [← e]; simp
    rw [e'] at hm
    rcases hm with hm | hm
    · exact hcf.2 _ hg hm
    · rcases h.new_refs hm with e'' | ⟨hge, -⟩
      · exact hmc _ hg e''.symm
      · have := hO.faces _ hg; omega

/-- **The maps of the forms stay free**, the new map being the map of the application at the new node. -/
theorem applyMapsFree (h : s.ApplySwap s' fi fm fm' new) (hO : FaceSwap.OldBelow s) (hBk : s.ExprsBackward)
    (hmf : ∀ fm ∈ s.forms, fm.map ∉ s.exprs.flatMap ENode.argRefs ∧
      (fm.map ∈ s.exprs.flatMap ENode.mapRefs → ∃ b, s.exprs[fm.node]? = some (.apply fm.map b)) ∧
      ∀ f ∈ s.faces, fm.map ≠ f.2.2)
    (hnd : (s.forms.map BVForm.node).Nodup ∧ (s.forms.map BVForm.map).Nodup) :
    ∀ g ∈ s'.forms, g.map ∉ s'.exprs.flatMap ENode.argRefs ∧
      (g.map ∈ s'.exprs.flatMap ENode.mapRefs → ∃ b, s'.exprs[g.node]? = some (.apply g.map b)) ∧
      ∀ f ∈ s'.faces, g.map ≠ f.2.2 := by
  obtain ⟨X, hX, -, hXb⟩ := h.argRefs
  have hargs : s'.exprs.flatMap ENode.argRefs = s.exprs.flatMap ENode.argRefs ++ new.flatMap ENode.argRefs := by
    rw [h.exprs, List.flatMap_append]
  have hmaps : s'.exprs.flatMap ENode.mapRefs = s.exprs.flatMap ENode.mapRefs ++ [fm'.map] := by
    rw [h.exprs, List.flatMap_append, h.mapRefs]
  have hfaces : ∀ f ∈ s'.faces, f.2.2 = fm'.node ∨ ∃ g ∈ s.faces, g.2.2 = f.2.2 := by
    intro f hf
    have hc : f.2.2 ∈ (s.faces.map fun f => f.2.2).set fi fm'.node := by
      rw [← map_content_modify, ← h.faces]; exact List.mem_map.mpr ⟨f, hf, rfl⟩
    rcases set_mem_cases hc with e | ⟨j, hj, -, e⟩
    · exact Or.inl e
    · exact Or.inr ⟨s.faces[j]'(by simpa using hj), List.getElem_mem _, by rw [← e]; simp⟩
  intro g hg
  rw [h.forms] at hg
  rcases mem_forms_replace hg with rfl | ⟨hg, hgn⟩
  · refine ⟨fun hm => ?_, fun _ => h.applied, fun f hf e => ?_⟩
    · rw [hargs, List.mem_append] at hm
      rcases hm with hm | hm
      · have := FaceSwap.lt_of_argRefs hBk hm; have := h.map_new.1; omega
      · rcases List.mem_cons.mp (hX.subset hm) with e | hm
        · have := (hO.forms fm h.mem).2; have := h.map_new.1; omega
        · exact (hXb _ hm).2.2 rfl
    · rcases hfaces f hf with e' | ⟨g', hg', e'⟩
      · exact h.node_ne_map (e'.symm.trans e.symm)
      · have := hO.faces g' hg'; have := h.map_new.1; omega
  · have hne : g.map ≠ fm.map := fun e => hgn (List.inj_on_of_nodup_map hnd.2 hg h.mem e ▸ rfl)
    have hglt := (hO.forms g hg).2
    obtain ⟨m₁, m₂, m₃⟩ := hmf g hg
    refine ⟨fun hm => ?_, fun hm => ?_, fun f hf e => ?_⟩
    · rw [hargs, List.mem_append] at hm
      rcases hm with hm | hm
      · exact m₁ hm
      · rcases List.mem_cons.mp (hX.subset hm) with e | hm
        · exact hne e
        · have := (hXb _ hm).1; omega
    · rw [hmaps, List.mem_append] at hm
      rcases hm with hm | hm
      · obtain ⟨b, hb⟩ := m₂ hm
        refine ⟨b, ?_⟩
        rw [h.exprs, List.getElem?_append_left (hO.forms g hg).1]; exact hb
      · simp only [List.mem_singleton] at hm; have := h.map_new.1; omega
    · rcases hfaces f hf with e' | ⟨g', hg', e'⟩
      · have := h.node_new.1; omega
      · exact m₃ g' hg' (e.trans e'.symm)

/-- **The forms stay of distinct nodes with distinct maps.** -/
theorem applyFormsNodup (h : s.ApplySwap s' fi fm fm' new) (hO : FaceSwap.OldBelow s)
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

end Record.ApplySwap

end SymPlGH.Paper.Section14Record
