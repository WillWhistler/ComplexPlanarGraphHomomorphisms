module

public import SymPlGH.Paper.Section14RecordMoveM2InvRunBelowSep
public import SymPlGH.Paper.Section14RecordMoveWBBareSpec
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitRot

/-!
# The content of one face replaced by appended nodes (proof of Lemma 14.23)

A record `r'` whose program and expressions extend those of `r`, with the same graph, trees, stretches and darts and
readings of the faces, in which the content `fm.node` of one face and its form `fm` are replaced by the node and the
form `fm'` of appended nodes, keeps the invariants of the run but those of the contents and the soundness of the
forms (`runInvCore_replace`), when the appended nodes refer backwards to distinct nodes, of the old ones only to
`fm.node` and `fm.map`, to none as a map and to no fixed tensor, are typed, do not refer to `fm'.node` nor to
`fm'.map` as an argument, and the nodes below `fm'.node` and `fm'.map` are distinct new nodes followed by those below
`fm.node` and `fm.map`. The rotation of a content and the closing of the cups of the contraction are such
replacements.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {K : RecordKit} {r r' : Record}

/-- The references of a node are its arguments and its map. -/
theorem refs_sub_argRefs_mapRefs (e : ENode) : ∀ c ∈ e.refs, c ∈ e.argRefs ∨ c ∈ e.mapRefs := by
  intro c hc
  cases e <;> simp_all [ENode.argRefs, ENode.refs, ENode.mapRefs] <;> tauto

theorem mem_refs_of_old (hBk : r.ExprsBackward) {c : ℕ} (hc : c ∈ r.exprs.flatMap ENode.refs) :
    c < r.exprs.length := lt_of_mem_refs hBk hc

/-- Replacing the members of a property, of which there is at most one, by a fresh value keeps a list distinct. -/
theorem nodup_map_ite_m2r {α : Type} {l : List α} {P : α → Bool} (f : α → ℕ) (a : ℕ) (hP : (l.filter P).length ≤ 1)
    (hnd : (l.map f).Nodup) (ha : a ∉ l.map f) : (l.map fun x => if P x then a else f x).Nodup := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.map_cons] at ha
    have ha1 : a ≠ f x := fun h => ha (h ▸ List.mem_cons_self)
    have ha2 : a ∉ l.map f := fun h => ha (List.mem_cons_of_mem _ h)
    rw [List.filter_cons] at hP
    have hP' : (l.filter P).length ≤ 1 := by split at hP <;> (try simp only [List.length_cons] at hP) <;> omega
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih hP' hnd.2 ha2⟩
    obtain ⟨y, hy, e⟩ := List.mem_map.mp hm
    by_cases hx : P x = true
    · have hy' : P y = false := by
        by_contra hc
        rw [if_pos hx, List.length_cons] at hP
        have : 0 < (l.filter P).length := List.length_pos_of_mem (List.mem_filter.mpr ⟨hy, by simpa using hc⟩)
        omega
      rw [if_pos hx, if_neg (by simp [hy'])] at e
      exact ha2 (by rw [← e]; exact List.mem_map_of_mem hy)
    · rw [if_neg hx] at e
      split at e
      · exact ha1 e
      · exact hnd.1 (by rw [← e]; exact List.mem_map_of_mem hy)

/-- Every list with distinct values of `f` has at most one member of value `v`. -/
theorem filter_eq_length_le {α : Type} {l : List α} (f : α → ℕ) (v : ℕ) (hnd : (l.map f).Nodup) :
    (l.filter fun x => decide (f x = v)).length ≤ 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    rw [List.filter_cons]
    split
    · rename_i hx
      have : (l.filter fun x => decide (f x = v)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy hy'
        simp only [decide_eq_true_eq] at hx hy'
        exact hnd.1 y hy (hy'.trans hx.symm)
      simp [this]
    · exact ih hnd.2

section Replace

variable {Kt : OpenKit} {fm fm' : BVForm} {new : List ENode}

set_option maxHeartbeats 1600000 in
/-- **The content of one face and its form replaced by appended nodes**: the record keeps the invariants of the run
but those of the contents, and its forms are sound. -/
theorem runInvCore_replace (hI : RunInvCore K r) (hFS : r.FormsSound K Kt) (hK : K.DetachedLocal)
    (hfm : fm ∈ r.forms) (hface : ∃ f ∈ r.faces, f.2.2 = fm.node)
    (hprog : ∃ more, r'.program = r.program ++ more) (hB' : Backward r'.program)
    (hne' : ∀ p < r'.program.length, r'.program.word p ≠ [])
    (hex : r'.exprs = r.exprs ++ new) (hg : r'.graph = r.graph) (hvt : r'.vertexTrees = r.vertexTrees)
    (hst : r'.stretches = r.stretches)
    (hfaces : r'.faces = r.faces.map fun f => if f.2.2 = fm.node then (f.1, f.2.1, fm'.node) else f)
    (hforms : r'.forms = r.forms.map fun g => if g.node = fm.node then fm' else g)
    (hnb : ∀ e ∈ new, e.NodesBelow r'.program.length)
    (hbk : ∀ i (hi : i < new.length), ∀ x ∈ (new[i]).refs, x < r.exprs.length + i)
    (hargs : (new.flatMap ENode.argRefs).Nodup)
    (hargs' : ∀ x ∈ new.flatMap ENode.argRefs, x < r.exprs.length → x = fm.node ∨ x = fm.map)
    (hmaps : new.flatMap ENode.mapRefs = [])
    (hfix : ∀ e ∈ new, match e with
      | .fixed _ s g => (legWord r'.program s).length + (legWord r'.program g).length ≤ K.arity
      | .fixedMap _ s g => (legWord r'.program s).length + (legWord r'.program g).length ≤ K.arity
      | _ => True)
    (hc' : r.exprs.length ≤ fm'.node) (hm' : r.exprs.length ≤ fm'.map) (hcm : fm'.node ≠ fm'.map)
    (hc'r : fm'.node ∉ new.flatMap ENode.refs) (hm'r : fm'.map ∉ new.flatMap ENode.argRefs)
    (hbelow : ∃ X Y, r'.below (r'.exprs.length + 1) fm'.node = X ++ r.below (r.exprs.length + 1) fm.node ∧
      r'.below (r'.exprs.length + 1) fm'.map = Y ++ r.below (r.exprs.length + 1) fm.map ∧
      X.Nodup ∧ Y.Nodup ∧ (∀ x ∈ X, r.exprs.length ≤ x) ∧ (∀ y ∈ Y, r.exprs.length ≤ y) ∧ ∀ x ∈ X, x ∉ Y)
    (htyped : r'.WellTyped K) (hET : r'.ExprTyped K)
    (hlegs' : ∃ src tgt, r'.exprLegs K fm'.node = some ([], tgt) ∧ r'.exprLegs K fm'.map = some (src, tgt))
    (hsound' : r'.FormSoundAt K Kt fm')
    (hbank' : (∀ N, fm'.right = some N → K.bank true (K.wire N)) ∧ ∀ N, fm'.left = some N → K.bank false (K.wire N))
    (hgen' : K.gen (nodeValue K r' fm'.map).src (nodeValue K r' fm'.map).tgt (nodeValue K r' fm'.map).f) :
    RunInvCore K r' ∧ r'.FormsSound K Kt := by
  set n := r.exprs.length with hn
  have hE : r.Extends r' := ⟨hprog, ⟨new, hex⟩⟩
  have hO : OldExprs K r := ⟨hI.backward, hI.exprsBelow, hI.typed, hK⟩
  have hlen : r'.exprs.length = n + new.length := by rw [hex, List.length_append]
  obtain ⟨hfn, hfmap⟩ := form_lt hI hfm
  obtain ⟨W, hW, hWc⟩ := hface
  have hcont : ∀ f ∈ r.faces, f.2.2 < n := fun f hf => by
    obtain ⟨tgt, hl⟩ := hI.contentLegs f hf
    exact lt_of_exprLegs_some hl
  have hc'lt : fm'.node < r'.exprs.length := hsound'.1
  have hm'lt : fm'.map < r'.exprs.length := hsound'.2.1
  -- the forms
  have hfuniq : ∀ g ∈ r.forms, g.node = fm.node → g = fm := fun g hg e =>
    List.inj_on_of_nodup_map hI.formsNodup.1 hg hfm e
  have hcuniq : ∀ f ∈ r.faces, f.2.2 = fm.node → f = W := fun f hf e =>
    List.inj_on_of_nodup_map hI.contentsFree.1 hf hW (e.trans hWc.symm)
  have hmem_forms : ∀ g' ∈ r'.forms, g' = fm' ∨ (g' ∈ r.forms ∧ g'.node ≠ fm.node) := by
    intro g' hg'
    rw [hforms, List.mem_map] at hg'
    obtain ⟨g, hg, rfl⟩ := hg'
    split
    · exact Or.inl rfl
    · rename_i hne; exact Or.inr ⟨hg, hne⟩
  have hmem_faces : ∀ f' ∈ r'.faces, ∃ f ∈ r.faces, f'.1 = f.1 ∧ f'.2.1 = f.2.1 ∧
      ((f.2.2 = fm.node ∧ f'.2.2 = fm'.node) ∨ (f.2.2 ≠ fm.node ∧ f'.2.2 = f.2.2)) := by
    intro f' hf'
    rw [hfaces, List.mem_map] at hf'
    obtain ⟨f, hf, rfl⟩ := hf'
    refine ⟨f, hf, ?_⟩
    split
    · rename_i h; exact ⟨rfl, rfl, Or.inl ⟨h, rfl⟩⟩
    · rename_i h; exact ⟨rfl, rfl, Or.inr ⟨h, rfl⟩⟩
  have hshape : r'.faces.map (fun f => (f.1, f.2.1)) = r.faces.map (fun f => (f.1, f.2.1)) := by
    rw [hfaces, List.map_map]
    refine List.map_congr_left fun f _ => ?_
    simp only [Function.comp_apply]
    split <;> rfl
  have hallItems : r'.allItems = r.allItems := by
    have e1 : r'.allItems = (r'.faces.map fun f => (f.1, f.2.1)).flatMap fun x => x.2.flatten := by
      unfold Record.allItems; rw [List.flatMap_map]
    have e2 : r.allItems = (r.faces.map fun f => (f.1, f.2.1)).flatMap fun x => x.2.flatten := by
      unfold Record.allItems; rw [List.flatMap_map]
    rw [e1, e2, hshape]
  have hrtrees : r'.rtrees = r.rtrees := by unfold Record.rtrees; rw [hvt, hst]
  have htrees : r'.trees = r.trees := by unfold Record.trees; rw [hvt, hst]
  have hdarts : r'.faces.flatMap Prod.fst = r.faces.flatMap Prod.fst := by
    have e1 : r'.faces.flatMap Prod.fst = (r'.faces.map fun f => (f.1, f.2.1)).flatMap Prod.fst := by
      rw [List.flatMap_map]
    have e2 : r.faces.flatMap Prod.fst = (r.faces.map fun f => (f.1, f.2.1)).flatMap Prod.fst := by
      rw [List.flatMap_map]
    rw [e1, e2, hshape]
  have hzip : ∀ f' ∈ r'.faces, ∃ f ∈ r.faces, f'.1 = f.1 ∧ f'.2.1 = f.2.1 := fun f' hf' => by
    obtain ⟨f, hf, h1, h2, -⟩ := hmem_faces f' hf'
    exact ⟨f, hf, h1, h2⟩
  -- values and items of old nodes
  have hval : ∀ j < n, nodeValue K r' j = nodeValue K r j := fun j hj =>
    nodeValue_extend hK hE hI.backward hI.exprsBelow j hj
  have hlegs : ∀ j < n, r'.exprLegs K j = r.exprLegs K j := fun j hj =>
    exprLegs_extend hK hE hI.backward hI.exprsBelow (itemsOn_of_wellTyped hI.typed) j hj
  have hold_refs : ∀ x ∈ r.exprs.flatMap ENode.refs, x < n := fun x hx => lt_of_mem_refs hI.exprBackward hx
  have hold_args : ∀ x ∈ r.exprs.flatMap ENode.argRefs, x < n := fun x hx => by
    obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hx
    exact hold_refs x (List.mem_flatMap.mpr ⟨e, he, argRefs_sub_refs e x hx⟩)
  have hold_maps : ∀ x ∈ r.exprs.flatMap ENode.mapRefs, x < n := fun x hx => by
    obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hx
    refine hold_refs x (List.mem_flatMap.mpr ⟨e, he, ?_⟩)
    cases e <;> simp_all [ENode.mapRefs, ENode.refs]
  have hnew_refs : ∀ x ∈ new.flatMap ENode.refs, x ∈ new.flatMap ENode.argRefs := fun x hx => by
    obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hx
    rcases refs_sub_argRefs_mapRefs e x hx with h | h
    · exact List.mem_flatMap.mpr ⟨e, he, h⟩
    · exfalso
      have : x ∈ new.flatMap ENode.mapRefs := List.mem_flatMap.mpr ⟨e, he, h⟩
      rw [hmaps] at this; simp at this
  have hBk' : r'.ExprsBackward := exprsBackward_extend hE hI.exprBackward fun i hi hold c hc => by
    have hi' : i - n < new.length := by omega
    have e : r'.exprs[i] = new[i - n] := by
      simp only [hex]; rw [List.getElem_append_right (by omega)]
    rw [e] at hc
    have := hbk (i - n) hi' c hc
    omega
  -- the old map is no content, the old content no argument
  have hmap_ne : ∀ f ∈ r.faces, fm.map ≠ f.2.2 := (hI.mapsFree fm hfm).2.2
  have hfm_free : fm.node ∉ r.exprs.flatMap ENode.refs := hWc ▸ hI.contentsFree.2 W hW
  refine ⟨⟨hB', ?_, ?_, ?_, ?_, htyped, ?_, ?_, hBk', ?_, ?_, ?_, ?_, ?_, hne', ?_, ?_, ?_, ?_, ?_, hET, ?_, ?_, ?_, ?_,
    ?_⟩, ?_⟩
  · obtain ⟨h1, h2⟩ := hI.normal
    exact ⟨hvt ▸ h1, hst ▸ h2⟩
  · intro t ht
    rw [htrees] at ht
    obtain ⟨more, hm⟩ := hprog
    exact RTree.nodesBelow_mono (by rw [hm, List.length_append]; omega) t (hI.treesBelow t ht)
  · intro t ht
    rw [htrees] at ht
    obtain ⟨more, hm⟩ := hprog
    rw [hm]
    exact RTree.readoutsFit_append _ _ hI.backward t (hI.treesBelow t ht) (hI.fit t ht)
  · obtain ⟨h1, h2⟩ := hI.keyed
    refine ⟨by rw [hallItems]; exact h1, fun i hi => ?_⟩
    rw [hallItems] at hi
    have e1 : r'.crossingKeys = r.crossingKeys := by unfold Record.crossingKeys; rw [htrees]
    have e2 : r'.readoutKeys = r.readoutKeys := by unfold Record.readoutKeys; rw [htrees]
    rw [e1, e2]; exact h2 i hi
  · intro e he
    rw [hex, List.mem_append] at he
    rcases he with he | he
    · obtain ⟨more, hm⟩ := hprog
      exact ENode.nodesBelow_mono (by rw [hm, List.length_append]; omega) e (hI.exprsBelow e he)
    · exact hnb e he
  · refine exprsLinear_extend hex hI.exprLinear hargs (fun c hc hold => ?_) hmaps
    have hlt := hold_args c hold
    rcases hargs' c hc hlt with rfl | rfl
    · exact hfm_free (List.mem_flatMap.mpr (by
        obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hold
        exact ⟨e, he, argRefs_sub_refs e _ hx⟩))
    · exact (hI.mapsFree fm hfm).1 hold
  · refine ⟨?_, fun f' hf' hc => ?_⟩
    · rw [hfaces, List.map_map]
      have := nodup_map_ite_m2r (l := r.faces) (P := fun f => decide (f.2.2 = fm.node))
        (fun f : List ℕ × List (List RItem) × ℕ => f.2.2) fm'.node
        (filter_eq_length_le (fun f : List ℕ × List (List RItem) × ℕ => f.2.2) fm.node hI.contentsFree.1) hI.contentsFree.1 (fun hm => by
          obtain ⟨f, hf, e⟩ := List.mem_map.mp hm
          have := hcont f hf; omega)
      refine (List.map_congr_left fun f _ => ?_) ▸ this
      simp only [Function.comp_apply]
      split <;> simp_all
    · rw [hex, List.flatMap_append, List.mem_append] at hc
      obtain ⟨f, hf, -, -, hcase⟩ := hmem_faces f' hf'
      rcases hcase with ⟨_, e⟩ | ⟨hne, e⟩
      · rw [e] at hc
        rcases hc with hc | hc
        · have := hold_refs _ hc; omega
        · exact hc'r hc
      · rw [e] at hc
        rcases hc with hc | hc
        · exact hI.contentsFree.2 f hf hc
        · have ha := hnew_refs _ hc
          rcases hargs' _ ha (hcont f hf) with h | h
          · exact hne h
          · exact hmap_ne f hf h.symm
  · intro f' hf'
    obtain ⟨f, hf, -, -, hcase⟩ := hmem_faces f' hf'
    rcases hcase with ⟨_, e⟩ | ⟨_, e⟩
    · obtain ⟨src, tgt, h1, -⟩ := hlegs'
      exact ⟨tgt, e ▸ h1⟩
    · obtain ⟨tgt, h1⟩ := hI.contentLegs f hf
      exact ⟨tgt, by rw [e, hlegs _ (hcont f hf), h1]⟩
  · rw [hst, hg]; exact hI.stretchesKeyed
  · obtain ⟨h1, h2, h3⟩ := hI.facesNodup
    refine ⟨by rw [hdarts]; exact h1, fun f' hf' i hi => ?_, fun f' hf' => ?_⟩
    · obtain ⟨f, hf, e1, -⟩ := hzip f' hf'
      rw [hg]; exact h2 f hf i (e1 ▸ hi)
    · obtain ⟨f, hf, e1, e2⟩ := hzip f' hf'
      rw [e1, e2]; exact h3 f hf
  · rw [hrtrees]; exact hI.keysNodup
  · intro g' hg'
    rcases hmem_forms g' hg' with rfl | ⟨hg, -⟩
    · exact hlegs'
    · obtain ⟨src, tgt, h1, h2⟩ := hI.formItems g' hg
      obtain ⟨l1, l2⟩ := form_lt hI hg
      exact ⟨src, tgt, by rw [hlegs _ l1, h1], by rw [hlegs _ l2, h2]⟩
  · intro g' hg'
    have hnot_args_new : ∀ g ∈ r.forms, g.node ≠ fm.node → g.map ∉ new.flatMap ENode.argRefs := by
      intro g hg hne hx
      rcases hargs' _ hx (form_lt hI hg).2 with h | h
      · exact (hI.mapsFree g hg).2.2 W hW (h.trans hWc.symm)
      · exact hne (by
          have := List.inj_on_of_nodup_map hI.formsNodup.2 hg hfm h
          rw [this])
    rcases hmem_forms g' hg' with rfl | ⟨hg, hne⟩
    · refine ⟨fun hx => ?_, fun hx => ?_, fun f' hf' => ?_⟩
      · rw [hex, List.flatMap_append, List.mem_append] at hx
        rcases hx with hx | hx
        · have := hold_args _ hx; omega
        · exact hm'r hx
      · exfalso
        rw [hex, List.flatMap_append, hmaps, List.append_nil] at hx
        have := hold_maps _ hx; omega
      · obtain ⟨f, hf, -, -, hcase⟩ := hmem_faces f' hf'
        rcases hcase with ⟨_, e⟩ | ⟨_, e⟩
        · rw [e]; exact fun h => hcm h.symm
        · rw [e]; have := hcont f hf; omega
    · obtain ⟨m1, m2, m3⟩ := hI.mapsFree g' hg
      have hgl := form_lt hI hg
      refine ⟨fun hx => ?_, fun hx => ?_, fun f' hf' => ?_⟩
      · rw [hex, List.flatMap_append, List.mem_append] at hx
        rcases hx with hx | hx
        · exact m1 hx
        · exact hnot_args_new g' hg hne hx
      · rw [hex, List.flatMap_append, hmaps, List.append_nil] at hx
        obtain ⟨b, hb⟩ := m2 hx
        refine ⟨b, ?_⟩
        rw [hex, List.getElem?_append_left hgl.1]; exact hb
      · obtain ⟨f, hf, -, -, hcase⟩ := hmem_faces f' hf'
        rcases hcase with ⟨_, e⟩ | ⟨_, e⟩
        · rw [e]; omega
        · rw [e]; exact m3 f hf
  · refine ⟨?_, ?_⟩
    · rw [hforms, List.map_map]
      have := nodup_map_ite_m2r (l := r.forms) (P := fun g => decide (g.node = fm.node)) BVForm.node fm'.node
        (filter_eq_length_le BVForm.node fm.node hI.formsNodup.1) hI.formsNodup.1 (fun hm => by
          obtain ⟨g, hg, e⟩ := List.mem_map.mp hm
          have := (form_lt hI hg).1; omega)
      refine (List.map_congr_left fun g _ => ?_) ▸ this
      simp only [Function.comp_apply]
      split <;> simp_all
    · rw [hforms, List.map_map]
      have := nodup_map_ite_m2r (l := r.forms) (P := fun g => decide (g.node = fm.node)) BVForm.map fm'.map
        (filter_eq_length_le BVForm.node fm.node hI.formsNodup.1) hI.formsNodup.2 (fun hm => by
          obtain ⟨g, hg, e⟩ := List.mem_map.mp hm
          have := (form_lt hI hg).2; omega)
      refine (List.map_congr_left fun g _ => ?_) ▸ this
      simp only [Function.comp_apply]
      split <;> simp_all
  · intro g' hg'
    rcases hmem_forms g' hg' with rfl | ⟨hg, -⟩
    · exact hbank'
    · exact hI.formsInBanks g' hg
  · intro g' hg'
    rcases hmem_forms g' hg' with rfl | ⟨hg, -⟩
    · exact hgen'
    · rw [hval _ (form_lt hI hg).2]; exact hI.formsGen g' hg
  · intro f' hf' a ha
    obtain ⟨f, hf, e1, e2⟩ := hzip f' hf'
    rw [e1, e2] at ha
    have hs : r'.stretchItems = r.stretchItems := by funext i; unfold Record.stretchItems; rw [hst]
    rw [hs, hg]
    exact hI.entriesStart f hf a ha
  · intro it hit
    rw [hallItems] at hit
    rw [hrtrees]; exact hI.itemsOfTrees it hit
  · exact fixedArity_extend hE hI.exprsBelow hI.fixedArity hex hfix
  · rw [hst, hg]; exact hI.stretchesShaded
  · -- the nodes below the contents and the maps
    obtain ⟨X, Y, eX, eY, ndX, ndY, hX, hY, hXY⟩ := hbelow
    have hold := hI.belowSep
    have bold : ∀ j < n, r'.below (r'.exprs.length + 1) j = r.below (n + 1) j := fun j hj => by
      rw [below_stable r' hBk' j (r'.exprs.length + 1) (n + 1) (by omega) (by omega)]
      exact below_extend_eq hex hI.exprBackward _ j hj
    have hBlt : ∀ j < n, ∀ x ∈ r.below (n + 1) j, x < n :=
      fun j hj x hx => below_lt_length r hI.exprBackward _ j hj x hx
    have honeF := filter_eq_length_le (fun f : List ℕ × List (List RItem) × ℕ => f.2.2) fm.node hI.contentsFree.1
    have honeM := filter_eq_length_le BVForm.node fm.node hI.formsNodup.1
    refine ⟨?_, ?_, fun f' hf' g' hg' hne x hx hx' => ?_⟩
    · have e : (r'.faces.map fun f => f.2.2).flatMap (r'.below (r'.exprs.length + 1)) =
          r.faces.flatMap fun f => (if decide (f.2.2 = fm.node) then X else []) ++ r.below (n + 1) f.2.2 := by
        rw [hfaces, List.map_map, List.flatMap_map]
        refine List.flatMap_congr fun f hf => ?_
        simp only [Function.comp_apply]
        by_cases h : f.2.2 = fm.node
        · simp only [h, ↓reduceIte, decide_true]; rw [eX]
        · simp only [h, ↓reduceIte, decide_false, Bool.false_eq_true, List.nil_append]
          exact bold _ (hcont f hf)
      rw [e]
      refine nodup_front ndX hold.1 hX (fun y hy => ?_) fun κ => ?_
      · obtain ⟨c, hc, hy⟩ := List.mem_flatMap.mp hy
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hc
        exact hBlt _ (hcont f hf) y hy
      · rw [List.flatMap_map]
        exact count_flatMap_front _ X _ κ r.faces honeF
    · have e : (r'.forms.map BVForm.map).flatMap (r'.below (r'.exprs.length + 1)) =
          r.forms.flatMap fun g => (if decide (g.node = fm.node) then Y else []) ++ r.below (n + 1) g.map := by
        rw [hforms, List.map_map, List.flatMap_map]
        refine List.flatMap_congr fun g hg => ?_
        simp only [Function.comp_apply]
        by_cases h : g.node = fm.node
        · simp only [h, ↓reduceIte, decide_true]; rw [eY, hfuniq g hg h]
        · simp only [h, ↓reduceIte, decide_false, Bool.false_eq_true, List.nil_append]
          exact bold _ (form_lt hI hg).2
      rw [e]
      refine nodup_front ndY hold.2.1 hY (fun y hy => ?_) fun κ => ?_
      · obtain ⟨c, hc, hy⟩ := List.mem_flatMap.mp hy
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc
        exact hBlt _ (form_lt hI hg).2 y hy
      · rw [List.flatMap_map]
        exact count_flatMap_front _ Y _ κ r.forms honeM
    · obtain ⟨f, hf, -, -, hcase⟩ := hmem_faces f' hf'
      rcases hmem_forms g' hg' with rfl | ⟨hg, hgne⟩
      · rw [eY] at hx'
        rcases hcase with ⟨_, e⟩ | ⟨hfne, e⟩
        · exact hne e.symm
        · rw [e, bold _ (hcont f hf)] at hx
          rcases List.mem_append.mp hx' with hx' | hx'
          · have := hY x hx'; have := hBlt _ (hcont f hf) x hx; omega
          · exact hold.2.2 f hf fm hfm (fun h => hfne h.symm) x hx hx'
      · rw [bold _ (form_lt hI hg).2] at hx'
        rcases hcase with ⟨hfc, e⟩ | ⟨hfne, e⟩
        · rw [e, eX] at hx
          rcases List.mem_append.mp hx with hx | hx
          · have := hX x hx; have := hBlt _ (form_lt hI hg).2 x hx'; omega
          · exact hold.2.2 f hf g' hg (by rw [hfc]; exact hgne) x (hfc ▸ hx) hx'
        · rw [e, bold _ (hcont f hf)] at hx
          exact hold.2.2 f hf g' hg (by rw [← e]; exact hne) x hx hx'
  · -- the forms are sound
    have hFS₀ := (formsSound_iff K Kt r).mp hFS
    refine (formsSound_iff K Kt r').mpr ⟨fun g' hg' => ?_, fun f' hf' => ?_⟩
    · rcases hmem_forms g' hg' with rfl | ⟨hg, -⟩
      · exact hsound'
      · obtain ⟨hn₁, hm₁, hs₁, hf₁⟩ := hFS₀.1 g' hg
        refine ⟨by omega, by omega, ?_⟩
        rw [hval _ hn₁, hval _ hm₁]
        exact ⟨hs₁, hf₁⟩
    · obtain ⟨f, hf, -, -, hcase⟩ := hmem_faces f' hf'
      rcases hcase with ⟨_, e⟩ | ⟨hfne, e⟩
      · refine ⟨fm', ?_, e.symm⟩
        rw [hforms, List.mem_map]
        exact ⟨fm, hfm, by simp⟩
      · obtain ⟨g, hg, hgn⟩ := hFS₀.2 f hf
        refine ⟨g, ?_, by rw [e, hgn]⟩
        rw [hforms, List.mem_map]
        exact ⟨g, hg, by rw [if_neg (by rw [hgn]; exact hfne)]⟩

end Replace

end SymPlGH.Paper.Section14Record
