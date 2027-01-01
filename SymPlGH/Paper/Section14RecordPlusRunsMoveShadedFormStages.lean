module

public import SymPlGH.Paper.Section14RecordPlusRunsFormMergeChain
public import SymPlGH.Paper.Section14RecordMoveShadedForms

/-!
# The steps of the merged content of the shaded bigon on the runs of the forms (Lemma 14.9(a), Lemma 14.23)

Each step of the pipeline of the merged content (`Record.sbPipe`) on the content of one face (a node written to the
program, a rotation `Record.rotFace`, a placed cup `Record.cupFace`, a closing `Record.sbClose`) is a stage on the
form of that content (`SbStage`): the face gets the form of the step, the forms below the expressions stay below, every
other form is kept or names a new node, the contents of the other faces keep their forms, and on the expansions of a
later record `R` the runs of the old map against its node give those of the new map against the new node, with the
same codes, and no shared leaf in the new node leaves none in the old one. Stages compose (`SbStage.trans`), so the
rotations past a list of items (`Record.rotItems`), the nested cups of the pieces of a string (`Record.sbCupsP`), the
wrapping of a content (`Record.sbWrapF`) and the closings of the removed crossings (`Record.sbCloses`) are stages.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

variable (Cat K) in
/-- **A stage on the form of the content of the face `fi`** (see the head of the file). -/
structure SbStage (s s' : Record) (fi : ℕ) (fm f' : BVForm) : Prop where
  ext : s.Extends s'
  form : s'.formOfNode (s'.contentOf fi) = some f'
  below : Record.FormsBelow s'
  faces : s'.faces.length = s.faces.length
  grow : f'.node = fm.node ∨ s.exprs.length ≤ f'.node
  forms : ∀ h ∈ s'.forms, h ∈ s.forms ∨ s.exprs.length ≤ h.node
  other : ∀ fj, fj ≠ fi → s.contentOf fj ≠ fm.node → s.contentOf fj < s.exprs.length →
    s'.contentOf fj = s.contentOf fj ∧ s'.formOfNode (s'.contentOf fj) = s.formOfNode (s.contentOf fj)
  runs : ∀ R : Record, s'.Extends R → Record.ExpOK Cat K R → Record.RotRunsAt Cat K R →
    (Record.NoShOcc Cat K R (Record.nodeTagged Cat K R f'.node) →
      Record.NoShOcc Cat K R (Record.nodeTagged Cat K R fm.node)) ∧
    (Record.FormAtX Cat K R fm.map fm.node → Record.TgtNodesAt K R fm.node →
      Record.NoShOcc Cat K R (Record.nodeTagged Cat K R f'.node) →
      Record.FormAtX Cat K R f'.map f'.node ∧ Record.TgtNodesAt K R f'.node ∧
        codesAt (Record.nodeTagged Cat K R f'.map) 0 = codesAt (Record.nodeTagged Cat K R fm.map) 0)

namespace SbStage

theorem refl {s : Record} {fi : ℕ} {fm : BVForm} (hfo : s.formOfNode (s.contentOf fi) = some fm)
    (hB : Record.FormsBelow s) : SbStage Cat K s s fi fm fm :=
  ⟨Record.extends_refl_mg s, hfo, hB, rfl, .inl rfl, fun h hh => .inl hh, fun _ _ _ _ => ⟨rfl, rfl⟩,
    fun _ _ _ _ => ⟨id, fun X hT _ => ⟨X, hT, rfl⟩⟩⟩

theorem trans {s s' s'' : Record} {fi : ℕ} {fm f' f'' : BVForm} (h₁ : SbStage Cat K s s' fi fm f')
    (h₂ : SbStage Cat K s' s'' fi f' f'') : SbStage Cat K s s'' fi fm f'' := by
  have hl := h₁.ext.length_le
  have hn' : f'.node < s'.exprs.length := (h₁.below f' (List.mem_of_find?_eq_some h₁.form)).1
  refine ⟨h₁.ext.trans_mg h₂.ext, h₂.form, h₂.below, by rw [h₂.faces, h₁.faces], ?_, ?_, ?_, ?_⟩
  · rcases h₂.grow with h | h
    · rw [h]; exact h₁.grow
    · exact .inr (le_trans hl h)
  · intro h hh
    rcases h₂.forms h hh with hh' | hh'
    · rcases h₁.forms h hh' with h3 | h3
      · exact .inl h3
      · exact .inr h3
    · exact .inr (le_trans hl hh')
  · intro fj hj hne hlt
    obtain ⟨c₁, e₁⟩ := h₁.other fj hj hne hlt
    have hne' : s'.contentOf fj ≠ f'.node := by
      rw [c₁]
      rcases h₁.grow with h | h
      · rw [h]; exact hne
      · omega
    obtain ⟨c₂, e₂⟩ := h₂.other fj hj hne' (by rw [c₁]; omega)
    exact ⟨c₂.trans c₁, e₂.trans e₁⟩
  · intro R hR hE RA
    obtain ⟨n₂, x₂⟩ := h₂.runs R hR hE RA
    obtain ⟨n₁, x₁⟩ := h₁.runs R (h₂.ext.trans_mg hR) hE RA
    refine ⟨fun h => n₁ (n₂ h), fun X hT hsh => ?_⟩
    obtain ⟨X', hT', c'⟩ := x₁ X hT (n₂ hsh)
    obtain ⟨X'', hT'', c''⟩ := x₂ X' hT' hsh
    exact ⟨X'', hT'', c''.trans c'⟩

end SbStage

/-! ## A node written to the program -/

theorem sbStage_pushWord {s : Record} {fi : ℕ} {fm : BVForm} (hfo : s.formOfNode (s.contentOf fi) = some fm)
    (hB : Record.FormsBelow s) (n : WordNode ℕ ℕ) : SbStage Cat K s (s.pushWord n) fi fm fm :=
  ⟨⟨⟨[n], rfl⟩, ⟨[], (List.append_nil _).symm⟩⟩, hfo, hB, rfl, .inl rfl, fun h hh => .inl hh,
    fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ => ⟨id, fun X hT _ => ⟨X, hT, rfl⟩⟩⟩

/-! ## A rotation -/

section Rot

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

theorem rotFace_fields (s : Record) {fi : ℕ} {fm : BVForm} (hfo : s.formOfNode (s.contentOf fi) = some fm)
    (p k : ℕ) :
    (s.rotFace ops fi p k).program = s.program ∧
      (s.rotFace ops fi p k).exprs = s.exprs ++ rotateNodes ops s fm p k ∧
      (s.rotFace ops fi p k).faces = s.faces.modify fi (fun f => (f.1, f.2.1, s.exprs.length + 4)) ∧
      (s.rotFace ops fi p k).forms =
        s.forms.map (fun h => if h.node = fm.node then rotateForm ops s fm p else h) := by
  have e : s.rotFace ops fi p k = ((s.pushExprs (rotateNodes ops s fm p k)).setContent fi
      (s.exprs.length + 4)).setForm fm.node (rotateForm ops s fm p) := by
    unfold Record.rotFace; rw [hfo]
  rw [e]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Record.setForm, Record.setContent, Record.pushExprs_exprs, Record.pushExprs_program, Record.pushExprs_faces,
      Record.pushExprs_forms]

theorem rotFace_contentOf (s : Record) {fi : ℕ} {fm : BVForm} (hfo : s.formOfNode (s.contentOf fi) = some fm)
    (hfi : fi < s.faces.length) (p k : ℕ) (fj : ℕ) :
    (s.rotFace ops fi p k).contentOf fj = if fj = fi then s.exprs.length + 4 else s.contentOf fj := by
  obtain ⟨-, -, hf, -⟩ := rotFace_fields ops s hfo p k
  simp only [Record.contentOf, hf]
  split
  · subst fj; exact Record.contentOf_modify_self_mg _ hfi _
  · exact contentOf_modify_ne_mg _ (by assumption) _

/-- **A rotation of the content of the face `fi` across the string of `p` is a stage.** -/
theorem sbStage_rotFace (s : Record) {fi : ℕ} {fm : BVForm} (hfi : fi < s.faces.length)
    (hfo : s.formOfNode (s.contentOf fi) = some fm) (hB : Record.FormsBelow s) (p k : ℕ) :
    SbStage Cat K s (s.rotFace ops fi p k) fi fm (rotateForm ops s fm p) := by
  obtain ⟨hp, hx, hf, hfs⟩ := rotFace_fields ops s hfo p k
  have hc := rotFace_contentOf ops s hfo hfi p k
  have hm : fm ∈ s.forms := List.mem_of_find?_eq_some hfo
  obtain ⟨hn, hmp⟩ := hB fm hm
  have hlen : (s.rotFace ops fi p k).exprs.length = s.exprs.length + 5 := by
    rw [hx, List.length_append]; simp [rotateNodes]
  have hext : s.Extends (s.rotFace ops fi p k) := ⟨⟨[], by rw [hp, List.append_nil]⟩, ⟨_, hx⟩⟩
  refine ⟨hext, ?_, ?_, by rw [hf, List.length_modify], .inr (by simp [rotateForm]), ?_, ?_, ?_⟩
  · simp only [Record.formOfNode, hc, hfs, if_true]
    exact find?_map_ite_new rfl (fun h hh => by have := (hB h hh).1; simp [rotateForm]; omega) ⟨fm, hm, rfl⟩
  · intro h hh
    rw [hfs] at hh
    obtain ⟨h₀, hh₀, rfl⟩ := List.mem_map.mp hh
    rw [hlen]
    split
    · simp [rotateForm]
    · have := hB h₀ hh₀; omega
  · intro h hh
    rw [hfs] at hh
    obtain ⟨h₀, hh₀, rfl⟩ := List.mem_map.mp hh
    split
    · exact .inr (by simp [rotateForm])
    · exact .inl hh₀
  · intro fj hj hne hlt
    have hcj : (s.rotFace ops fi p k).contentOf fj = s.contentOf fj := by rw [hc, if_neg hj]
    refine ⟨hcj, ?_⟩
    rw [hcj]
    simp only [Record.formOfNode, hfs]
    exact find?_map_ite_old hne (by simp only [rotateForm]; omega)
  · intro R hR hE RA
    have hx' : ∀ i (e : ENode), (rotateNodes ops s fm p k)[i]? = some e → R.exprs[s.exprs.length + i]? = some e := by
      intro i e h
      refine Record.Extends.getElem?_mg hR ?_
      rw [hx, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact h
    have h4 : R.exprs[s.exprs.length + 4]? = some (.rotate fm.node k) := hx' 4 _ rfl
    refine ⟨fun hsh => Record.noShOcc_of_rotate hE h4 (by omega) hsh, fun X hT hsh => ?_⟩
    obtain ⟨X', hcd, hT', -⟩ := Record.formAtX_rotNodes ops hE RA hx' hmp hn X hT hsh
    exact ⟨X', hT', hcd⟩

/-- **A rotation of the content of the face `fi` past one item is a stage.** -/
theorem sbStage_rotItemFace (s : Record) {fi : ℕ} {fm : BVForm} (hfi : fi < s.faces.length)
    (hfo : s.formOfNode (s.contentOf fi) = some fm) (hB : Record.FormsBelow s) (it : Item) :
    ∃ f', SbStage Cat K s (s.rotItemFace ops fi it) fi fm f' := by
  cases it with
  | node p b =>
    cases b
    · exact ⟨_, (sbStage_pushWord hfo hB (.dual p)).trans
        (sbStage_rotFace ops (s.pushWord (.dual p)) hfi hfo hB _ _)⟩
    · exact ⟨_, sbStage_rotFace ops s hfi hfo hB _ _⟩
  | wire a => exact ⟨_, (sbStage_pushWord hfo hB (.letter a.1 (!a.2))).trans
      (sbStage_rotFace ops (s.pushWord (.letter a.1 (!a.2))) hfi hfo hB _ _)⟩

/-- **The rotations of the content of the face `fi` past a list of items are a stage.** -/
theorem sbStage_rotItems {fi : ℕ} : ∀ (its : List Item) (s : Record) {fm : BVForm}, fi < s.faces.length →
    s.formOfNode (s.contentOf fi) = some fm → Record.FormsBelow s →
    ∃ f', SbStage Cat K s (Record.rotItems ops fi its s) fi fm f'
  | [], s, _, _, hfo, hB => ⟨_, SbStage.refl hfo hB⟩
  | it :: its, s, _, hfi, hfo, hB => by
    obtain ⟨f₁, h₁⟩ := sbStage_rotItemFace (Cat := Cat) (K := K) ops s hfi hfo hB it
    obtain ⟨f₂, h₂⟩ := sbStage_rotItems its _ (by rw [h₁.faces]; exact hfi) h₁.form h₁.below
    exact ⟨f₂, h₁.trans h₂⟩

end Rot

/-! ## A placed cup -/

theorem tgtNodesAt_of_nodes_sb {R : Record} (hT : R.WellTyped K) {c : ℕ} {s t : List Item}
    (hl : R.exprLegs K c = some (s, t)) (ht : ∀ it ∈ t, ∃ i b, it = Item.node i b) : Record.TgtNodesAt K R c := by
  intro s' t' h it hit
  rw [hl] at h; cases h
  have hc : c < R.exprs.length := lt_of_exprLegs_some hl
  obtain ⟨s'', t'', hl', -, -, hin⟩ := hT c hc
  rw [hl] at hl'; cases hl'
  obtain ⟨i, b, rfl⟩ := ht it hit
  have := hin _ (List.mem_append_right _ hit)
  simp only [Item.InProgram] at this
  simp [itemIsNode, this]

theorem tgtNodesAt_nodes_sb {R : Record} {c : ℕ} (h : Record.TgtNodesAt K R c) {s t : List Item}
    (hl : R.exprLegs K c = some (s, t)) : ∀ it ∈ t, ∃ i b, it = Item.node i b := by
  intro it hit
  have := h s t hl it hit
  cases it with
  | node i b => exact ⟨i, b, rfl⟩
  | wire a => simp [itemIsNode] at this

theorem cupFace_fields (s : Record) {fi : ℕ} {fm : BVForm} (hfo : s.formOfNode (s.contentOf fi) = some fm)
    (q pos : ℕ) :
    (s.cupFace q fi pos).program = s.program ∧
      (s.cupFace q fi pos).exprs = s.exprs ++ [.placeCup q fm.map pos, .placeCup q fm.node pos] ∧
      (s.cupFace q fi pos).faces = s.faces.modify fi (fun f => (f.1, f.2.1, s.exprs.length + 1)) ∧
      (s.cupFace q fi pos).forms =
        s.forms.map (fun h => if h.node = fm.node then ⟨s.exprs.length + 1, fm.right, fm.left, s.exprs.length⟩
          else h) := by
  have e : s.cupFace q fi pos = ((s.pushExprs [.placeCup q fm.map pos, .placeCup q fm.node pos]).setContent fi
      (s.exprs.length + 1)).setForm fm.node ⟨s.exprs.length + 1, fm.right, fm.left, s.exprs.length⟩ := by
    unfold Record.cupFace; rw [hfo]
  rw [e]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Record.setForm, Record.setContent, Record.pushExprs_exprs, Record.pushExprs_program, Record.pushExprs_faces,
      Record.pushExprs_forms]

/-- **A cup placed in the content of the face `fi` is a stage.** -/
theorem sbStage_cupFace (s : Record) {fi : ℕ} {fm : BVForm} (hfi : fi < s.faces.length)
    (hfo : s.formOfNode (s.contentOf fi) = some fm) (hB : Record.FormsBelow s) (q pos : ℕ) :
    ∃ f', SbStage Cat K s (s.cupFace q fi pos) fi fm f' := by
  obtain ⟨hp, hx, hf, hfs⟩ := cupFace_fields s hfo q pos
  have hm : fm ∈ s.forms := List.mem_of_find?_eq_some hfo
  obtain ⟨hn, hmp⟩ := hB fm hm
  have hc : ∀ fj, (s.cupFace q fi pos).contentOf fj = if fj = fi then s.exprs.length + 1 else s.contentOf fj := by
    intro fj
    simp only [Record.contentOf, hf]
    split
    · subst fj; exact Record.contentOf_modify_self_mg _ hfi _
    · exact contentOf_modify_ne_mg _ (by assumption) _
  have hlen : (s.cupFace q fi pos).exprs.length = s.exprs.length + 2 := by rw [hx, List.length_append]; rfl
  set f' : BVForm := ⟨s.exprs.length + 1, fm.right, fm.left, s.exprs.length⟩ with hf'
  refine ⟨f', ⟨⟨⟨[], by rw [hp, List.append_nil]⟩, ⟨_, hx⟩⟩, ?_, ?_, by rw [hf, List.length_modify],
    .inr (by simp [hf']), ?_, ?_, ?_⟩⟩
  · simp only [Record.formOfNode, hc, hfs, if_true]
    exact find?_map_ite_new rfl (fun h hh => by have := (hB h hh).1; simp [hf']; omega) ⟨fm, hm, rfl⟩
  · intro h hh
    rw [hfs] at hh
    obtain ⟨h₀, hh₀, rfl⟩ := List.mem_map.mp hh
    rw [hlen]
    split
    · simp [hf']
    · have := hB h₀ hh₀; omega
  · intro h hh
    rw [hfs] at hh
    obtain ⟨h₀, hh₀, rfl⟩ := List.mem_map.mp hh
    split
    · exact .inr (by simp [hf'])
    · exact .inl hh₀
  · intro fj hj hne hlt
    have hcj : (s.cupFace q fi pos).contentOf fj = s.contentOf fj := by rw [hc, if_neg hj]
    refine ⟨hcj, ?_⟩
    rw [hcj]
    simp only [Record.formOfNode, hfs]
    exact find?_map_ite_old hne (by simp only [hf']; omega)
  · intro R hR hE _
    have h0 : R.exprs[s.exprs.length]? = some (.placeCup q fm.map pos) := by
      refine Record.Extends.getElem?_mg hR ?_
      rw [hx, List.getElem?_append_right (by omega), Nat.sub_self]; rfl
    have h1 : R.exprs[s.exprs.length + 1]? = some (.placeCup q fm.node pos) := by
      refine Record.Extends.getElem?_mg hR ?_
      rw [hx, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; rfl
    have hsh₀ : Record.NoShOcc Cat K R (Record.nodeTagged Cat K R (s.exprs.length + 1)) →
        Record.NoShOcc Cat K R (Record.nodeTagged Cat K R fm.node) := by
      intro hsh
      obtain ⟨sa, ta, hl, -⟩ := hE.typed fm.node (by have := hR.length_le; rw [hlen] at this; omega)
      obtain ⟨c₁, c₂, hs, -⟩ := exprLegs_placeCup_of hE.typed h1 (by omega) hl
      have := hsh
      rw [nodeTagged_placeCup hE h1 (by omega) hl hs] at this
      exact this.comp_left
    refine ⟨hsh₀, fun X hT hsh => ?_⟩
    have X' := formAtX_placeCup hE h0 h1 (by omega) (by omega) X hsh
    obtain ⟨⟨sa, ta, hlm, hlc⟩, -⟩ := id X
    obtain ⟨c₁, c₂, hs, hl'⟩ := exprLegs_placeCup_of hE.typed h1 (by omega) hlc
    have hcodes : codesAt (Record.nodeTagged Cat K R s.exprs.length) 0 =
        codesAt (Record.nodeTagged Cat K R fm.map) 0 := by
      rw [nodeTagged_placeCup hE h0 (by omega) hlm hs, codesAt_comp,
        codesAt_nil_of_noTable (cupStepM_leaves_noTable Cat R.program _ _ _), List.append_nil]
    refine ⟨X', tgtNodesAt_of_nodes_sb hE.typed hl' fun it hit => ?_, hcodes⟩
    have e1 := (splitItems_spec' R.program _ ta _ hs).1
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with (hit | hit | hit) | hit
    · exact tgtNodesAt_nodes_sb hT hlc it (by rw [e1]; exact List.mem_append_left _ hit)
    · exact ⟨_, _, hit⟩
    · exact ⟨_, _, hit⟩
    · exact tgtNodesAt_nodes_sb hT hlc it (by rw [e1]; exact List.mem_append_right _ hit)

/-- **The nested cups of the pieces of a string are a stage.** -/
theorem sbStage_sbCupsP {fi : ℕ} (ws : WordProgram) : ∀ (l : List ℕ) (pos : ℕ) (s : Record) {fm : BVForm},
    fi < s.faces.length → s.formOfNode (s.contentOf fi) = some fm → Record.FormsBelow s →
    ∃ f', SbStage Cat K s (Record.sbCupsP fi ws l pos s) fi fm f'
  | [], _, s, _, _, hfo, hB => ⟨_, SbStage.refl hfo hB⟩
  | q :: l, pos, s, _, hfi, hfo, hB => by
    obtain ⟨f₁, h₁⟩ := sbStage_cupFace (Cat := Cat) (K := K) s hfi hfo hB q pos
    obtain ⟨f₂, h₂⟩ := sbStage_sbCupsP ws l _ _ (by rw [h₁.faces]; exact hfi) h₁.form h₁.below
    exact ⟨f₂, h₁.trans h₂⟩

section Wrap

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **The wrapping of the content of the face `fi` in the cups of a string is a stage.** -/
theorem sbStage_sbWrapF (s : Record) {fi : ℕ} {fm : BVForm} (hfi : fi < s.faces.length)
    (hfo : s.formOfNode (s.contentOf fi) = some fm) (hB : Record.FormsBelow s) (pn : List ℕ) :
    ∀ o : Option ℕ, ∃ f', SbStage Cat K s (Record.sbWrapF ops fi pn o s) fi fm f'
  | none => ⟨_, SbStage.refl hfo hB⟩
  | some q => by
    obtain ⟨f₁, h₁⟩ := sbStage_sbCupsP (Cat := Cat) (K := K) s.program pn 0 s hfi hfo hB
    obtain ⟨f₂, h₂⟩ := sbStage_rotItems (Cat := Cat) (K := K) ops [.node q false] _ (by rw [h₁.faces]; exact hfi)
      h₁.form h₁.below
    exact ⟨f₂, h₁.trans h₂⟩

end Wrap

/-! ## A closing -/

theorem sbClose_eq_mgClose (s : Record) (fi pos p : ℕ) (dual : Bool) :
    s.sbClose fi pos p dual = s.mgClose fi pos p dual := rfl

/-- **A closing of the content of the face `fi` is a stage.** -/
theorem sbStage_sbClose (s : Record) {fi : ℕ} {fm : BVForm} (hfi : fi < s.faces.length)
    (hfo : s.formOfNode (s.contentOf fi) = some fm) (hB : Record.FormsBelow s) (pos p : ℕ) (dual : Bool) :
    ∃ f', SbStage Cat K s (s.sbClose fi pos p dual) fi fm f' := by
  rw [sbClose_eq_mgClose]
  obtain ⟨f', hf', hB', hge, H⟩ := Record.closeStage (Cat := Cat) (K := K) s hfi hfo hB pos p dual
  have hu := Record.mgClose_unfold s hfo pos p dual
  have hm : fm ∈ s.forms := List.mem_of_find?_eq_some hfo
  obtain ⟨hn, -⟩ := hB fm hm
  refine ⟨f', Record.mgClose_extends s fi pos p dual, hf', hB', by rw [hu]; simp, .inr hge, ?_, ?_, ?_⟩
  · intro h hh
    rw [hu] at hh
    obtain ⟨h₀, hh₀, rfl⟩ := List.mem_map.mp hh
    split
    · exact .inr (by simp)
    · exact .inl hh₀
  · intro fj hj hne hlt
    exact Record.formOfNode_mgClose_other s hfo pos p dual hj hne hlt
  · intro R hR hE _
    exact H R hR hE

/-- **The closings of the removed crossings are a stage.** -/
theorem sbStage_sbCloses (ws : WordProgram) {fi : ℕ} : ∀ (l : List (ℕ × ℕ × Bool)) (its : List RItem) (s : Record)
    {fm : BVForm}, fi < s.faces.length → s.formOfNode (s.contentOf fi) = some fm → Record.FormsBelow s →
    ∃ f', SbStage Cat K s (Record.sbCloses ws fi l its s) fi fm f'
  | [], _, s, _, _, hfo, hB => ⟨_, SbStage.refl hfo hB⟩
  | (key, p, inv) :: rest, its, s, _, hfi, hfo, hB => by
    obtain ⟨f₁, h₁⟩ := sbStage_sbClose (Cat := Cat) (K := K) s hfi hfo hB
      (sbItemsLen ws (its.takeWhile fun it => decide (it.key ≠ key))) p (!inv)
    obtain ⟨f₂, h₂⟩ := sbStage_sbCloses ws rest _ _ (by rw [h₁.faces]; exact hfi) h₁.form h₁.below
    exact ⟨f₂, h₁.trans h₂⟩

end SymPlGH.Paper.Section14Record
