module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeReading
public import SymPlGH.Paper.Section14RecordPushExprs
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeStepsFaces

/-!
# The nodes that the steps of the merged content write (Theorem 14.10, `The diagram`)

Each step of the content of the merged face (`Record.mgContent`) appends nodes to the expressions and points the
face at the last one: a rotation of the content `c` of a face by the letters of a nonempty list of items writes a node
`rotate c k` (`Record.rotBy_out`, nothing for the empty list), the juxtaposition writes `juxt cB cD`
(`Record.mgJuxt_out`), a closing writes `close c pos p₀` (`Record.mgClose_out`). The record is extended, the other
faces keep their contents, and the forms of the new content and of the other old contents are still found.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

namespace Record

theorem extends_refl_mg (s : Record) : s.Extends s := ⟨⟨[], by simp⟩, ⟨[], by simp⟩⟩

theorem Extends.trans_mg {a b c : Record} (h₁ : a.Extends b) (h₂ : b.Extends c) : a.Extends c := by
  obtain ⟨m₁, e₁⟩ := h₁.program
  obtain ⟨m₂, e₂⟩ := h₂.program
  obtain ⟨n₁, f₁⟩ := h₁.exprs
  obtain ⟨n₂, f₂⟩ := h₂.exprs
  exact ⟨⟨m₁ ++ m₂, by rw [e₂, e₁, List.append_assoc]⟩, ⟨n₁ ++ n₂, by rw [f₂, f₁, List.append_assoc]⟩⟩

theorem Extends.getElem?_mg {a b : Record} (h : a.Extends b) {j : ℕ} {e : ENode} (hj : a.exprs[j]? = some e) :
    b.exprs[j]? = some e := by
  obtain ⟨n, hn⟩ := h.exprs
  rw [hn, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1]; exact hj

theorem pushExprs_forms_mg : ∀ (s : Record) (es : List ENode), (s.pushExprs es).forms = s.forms
  | _, [] => rfl
  | s, e :: es => pushExprs_forms_mg (s.pushExpr e) es

/-- **A stored form of the node `c`.** -/
def HasForm (s : Record) (c : ℕ) : Prop := ∃ h ∈ s.forms, h.node = c

theorem formOfNode_of_hasForm {s : Record} {c : ℕ} (h : s.HasForm c) :
    ∃ fm, s.formOfNode c = some fm ∧ fm.node = c := by
  obtain ⟨g, hg, rfl⟩ := h
  unfold Record.formOfNode
  cases hf : s.forms.find? (fun fm => decide (fm.node = g.node)) with
  | none => exact absurd (List.find?_eq_none.mp hf g hg) (by simp)
  | some fm => exact ⟨fm, rfl, by simpa using List.find?_some hf⟩

theorem hasForm_of_formOfNode {s : Record} {c : ℕ} {fm : BVForm} (h : s.formOfNode c = some fm) :
    s.HasForm c ∧ fm.node = c := by
  have hn : fm.node = c := by simpa using List.find?_some h
  exact ⟨⟨fm, List.mem_of_find?_eq_some h, hn⟩, hn⟩

theorem contentOf_modify_self_mg (faces : List (List ℕ × List (List RItem) × ℕ)) {fi : ℕ} (hfi : fi < faces.length)
    (c : ℕ) : ((faces.modify fi fun f => (f.1, f.2.1, c)).getD fi ([], [], 0)).2.2 = c := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hfi]

theorem hasForm_map_ite {l : List BVForm} {a d : ℕ} {x : BVForm} (h : ∃ g ∈ l, g.node = d) (hd : d ≠ a) :
    ∃ g ∈ l.map (fun h => if h.node = a then x else h), g.node = d := by
  obtain ⟨g, hg, rfl⟩ := h
  exact ⟨g, List.mem_map.mpr ⟨g, hg, by simp [hd]⟩, rfl⟩

theorem hasForm_map_ite_self {l : List BVForm} {a : ℕ} {x : BVForm} (h : ∃ g ∈ l, g.node = a) :
    ∃ g ∈ l.map (fun h => if h.node = a then x else h), g.node = x.node := by
  obtain ⟨g, hg, hga⟩ := h
  exact ⟨x, List.mem_map.mpr ⟨g, hg, by simp [hga]⟩, rfl⟩

/-- **The outcome of a rotation step** of the face `fi` with content `c`: the record is extended, the face gets the
content `c'`, the other faces keep theirs, the forms of `c'` and of the other old nodes are found, and either the list
is empty and nothing changes, or `c'` is a new node `rotate c k` for the letters `k` of the list. -/
structure RotStepOut (s s' : Record) (fi c : ℕ) (l : List (ℕ × Bool)) (c' : ℕ) : Prop where
  ext : s.Extends s'
  facesLen : s'.faces.length = s.faces.length
  content : s'.contentOf fi = c'
  other : ∀ fj, fj ≠ fi → s'.contentOf fj = s.contentOf fj
  form : s'.HasForm c'
  forms : ∀ d, d ≠ c → s.HasForm d → s'.HasForm d
  lt : c' < s'.exprs.length
  node : (l = [] ∧ c' = c ∧ s' = s) ∨
    (l ≠ [] ∧ c < c' ∧ s.exprs.length ≤ c' ∧ s'.exprs[c']? = some (.rotate c (itemsString s.program l).length))

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **The nodes of a rotation step** (`Record.rotBy`). -/
theorem rotBy_out (s : Record) {fi : ℕ} (hfi : fi < s.faces.length) {fm : BVForm}
    (hfo : s.formOfNode (s.contentOf fi) = some fm) (hc : s.contentOf fi < s.exprs.length) (l : List (ℕ × Bool)) :
    ∃ c', RotStepOut s (s.rotBy ops fi l) fi (s.contentOf fi) l c' := by
  obtain ⟨hhf, hn⟩ := hasForm_of_formOfNode hfo
  rcases eq_or_ne l [] with rfl | hl
  · have e : s.rotBy ops fi [] = s := by
      unfold Record.rotBy; simp [Record.dualPairs, pushAll]
    rw [e]
    exact ⟨_, ⟨extends_refl_mg s, rfl, rfl, fun _ _ => rfl, hhf, fun _ _ h => h, hc, Or.inl ⟨rfl, rfl, rfl⟩⟩⟩
  · obtain ⟨x, xs, hx⟩ : ∃ x xs, Record.dualPairs l = x :: xs := by
      obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil hl
      exact List.exists_cons_of_ne_nil (by simp [Record.dualPairs])
    obtain ⟨more, hmore⟩ := pushAll_grow s.program (Record.dualPairs l)
    obtain ⟨p, ws, hpa⟩ : ∃ p ws, pushAll s.program (Record.dualPairs l) = (some p, ws) :=
      ⟨_, _, by rw [hx]; rfl⟩
    rw [hpa] at hmore
    simp only at hmore
    set s₀ : Record := { s with program := ws } with hs₀
    have hfo₀ : s₀.formOfNode (s₀.contentOf fi) = some fm := hfo
    have e : s.rotBy ops fi l = ((s₀.pushExprs (rotateNodes ops s₀ fm p (itemsString s.program l).length)).setContent
        fi (s.exprs.length + 4)).setForm fm.node (rotateForm ops s₀ fm p) := by
      unfold Record.rotBy; rw [hpa]; simp only
      unfold Record.rotFace; rw [hfo₀]
    rw [e]
    have hx' : ((s₀.pushExprs (rotateNodes ops s₀ fm p (itemsString s.program l).length)).setContent
        fi (s.exprs.length + 4)).setForm fm.node (rotateForm ops s₀ fm p) =
        ({ s with
          program := ws
          exprs := s.exprs ++ rotateNodes ops s₀ fm p (itemsString s.program l).length
          faces := s.faces.modify fi (fun f => (f.1, f.2.1, s.exprs.length + 4))
          forms := s.forms.map (fun h => if h.node = fm.node then rotateForm ops s₀ fm p else h) } : Record) := by
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := pushExprs_fields_m2r s₀ (rotateNodes ops s₀ fm p (itemsString s.program l).length)
      simp only [Record.setForm, Record.setContent, Record.pushExprs_exprs, h₄]
      cases s; rfl
    rw [hx']
    refine ⟨s.exprs.length + 4, ⟨⟨⟨more, hmore⟩, ⟨_, rfl⟩⟩, by simp, ?_, fun fj hj => ?_, ?_, fun d hd h => ?_, ?_,
      Or.inr ⟨hl, by omega, by omega, ?_⟩⟩⟩
    · exact contentOf_modify_self_mg _ hfi _
    · exact contentOf_modify_ne_mg _ hj _
    · exact hasForm_map_ite_self (a := fm.node) ⟨fm, List.mem_of_find?_eq_some hfo, rfl⟩
    · exact hasForm_map_ite h (by rw [hn]; exact hd)
    · simp [rotateNodes]
    · simp [rotateNodes, hn]

/-- **The outcome of the juxtaposition**: the record is extended, the face `fB` gets the new node `juxt cB cD`, the
other faces keep their contents, and its form is found. -/
structure JuxtOut (s s' : Record) (fB cB cD c' : ℕ) : Prop where
  ext : s.Extends s'
  facesLen : s'.faces.length = s.faces.length
  content : s'.contentOf fB = c'
  other : ∀ fj, fj ≠ fB → s'.contentOf fj = s.contentOf fj
  form : s'.HasForm c'
  lt : c' < s'.exprs.length
  ltB : cB < c'
  ltD : cD < c'
  new : s.exprs.length ≤ c'
  node : s'.exprs[c']? = some (.juxt cB cD)

/-- **The nodes of the juxtaposition** (`Record.mgJuxt`). -/
theorem mgJuxt_out (s : Record) {fB fD : ℕ} (hfB : fB < s.faces.length) {f₁ f₂ : BVForm}
    (h₁ : s.formOfNode (s.contentOf fB) = some f₁) (h₂ : s.formOfNode (s.contentOf fD) = some f₂)
    (hcB : s.contentOf fB < s.exprs.length) (hcD : s.contentOf fD < s.exprs.length)
    (hne : s.contentOf fB ≠ s.contentOf fD) :
    ∃ c', JuxtOut s (s.mgJuxt ops fB fD) fB (s.contentOf fB) (s.contentOf fD) c' := by
  obtain ⟨hf₁, hn₁⟩ := hasForm_of_formOfNode h₁
  obtain ⟨hf₂, hn₂⟩ := hasForm_of_formOfNode h₂
  have hm₁ : f₁ ∈ s.forms := List.mem_of_find?_eq_some h₁
  unfold Record.mgJuxt
  rw [h₁, h₂]
  simp only
  set R := ops.gatherR f₁.right f₁.left f₂.right f₂.left
  set L := ops.gatherL f₁.right f₁.left f₂.right f₂.left
  set src := optWires R L
  set tgt := optWires f₁.right f₁.left ++ optWires f₂.right f₂.left
  set s₁ : Record := { s with program := s.program ++ mgWireNodes K (src ++ tgt) }
  set es : List ENode := [.fixedMap (ops.gatherTag f₁.right f₁.left f₂.right f₂.left)
      ((List.range src.length).map (s.program.length + ·))
      ((List.range tgt.length).map (s.program.length + src.length + ·))] ++
    juxtNodes (s.exprs.length + 1) f₁ f₂ s.exprs.length (ops.gatherConst f₁.right f₁.left f₂.right f₂.left)
  have hex : (s₁.pushExprs es).exprs = s.exprs ++ es := Record.pushExprs_exprs s₁ es
  have hfa : (s₁.pushExprs es).faces = s.faces := (pushExprs_fields_m2r s₁ es).2.2.2.1
  have hpr : (s₁.pushExprs es).program = s.program ++ mgWireNodes K (src ++ tgt) :=
    (pushExprs_fields_m2r s₁ es).2.2.2.2.1
  have hes4 : es[4]? = some (.juxt f₁.node f₂.node) := rfl
  have hfo : (s₁.pushExprs es).forms = s.forms := pushExprs_forms_mg s₁ es
  refine ⟨s.exprs.length + 4, ⟨⟨⟨_, hpr⟩, ⟨es, hex⟩⟩, by simp [hfa], ?_, fun fj hj => ?_, ?_, ?_, by omega,
    by omega, by omega, ?_⟩⟩
  · show (((s₁.pushExprs es).faces.modify fB _).getD fB _).2.2 = _
    rw [hfa]; exact contentOf_modify_self_mg _ hfB _
  · show (((s₁.pushExprs es).faces.modify fB _).getD fj _).2.2 = _
    rw [hfa]; exact contentOf_modify_ne_mg _ hj _
  · refine ⟨⟨s.exprs.length + 4, R, L, s.exprs.length + 3⟩, ?_, rfl⟩
    show _ ∈ ((s₁.pushExprs es).forms.filter _).map _
    rw [hfo]
    refine List.mem_map.mpr ⟨f₁, List.mem_filter.mpr ⟨hm₁, ?_⟩, by simp⟩
    simp [hn₁, hn₂, hne]
  · show s.exprs.length + 4 < (s₁.pushExprs es).exprs.length
    rw [hex]; simp [es, juxtNodes]
  · show (s₁.pushExprs es).exprs[s.exprs.length + 4]? = _
    rw [hex, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, hes4, hn₁, hn₂]

/-- **The outcome of a closing** of the face `fi` with content `c` at the letter `pos`: the record is extended
(the program by a dual of `p` for the inverse passage), the face gets the new node `close c pos p₀`, the other faces
keep their contents, and the form of the new content is found. -/
structure CloseOut (s s' : Record) (fi c pos p : ℕ) (c' : ℕ) : Prop where
  ext : s.Extends s'
  facesLen : s'.faces.length = s.faces.length
  content : s'.contentOf fi = c'
  form : s'.HasForm c'
  lt : c' < s'.exprs.length
  ltC : c < c'
  new : s.exprs.length ≤ c'
  node : ∃ p₀, (p < s.program.length → p₀ < s'.program.length) ∧ s'.exprs[c']? = some (.close c pos p₀)

/-- **The nodes of a closing** (`Record.mgClose`). -/
theorem mgClose_out (s : Record) {fi : ℕ} (hfi : fi < s.faces.length) {fm : BVForm}
    (hfo : s.formOfNode (s.contentOf fi) = some fm) (hc : s.contentOf fi < s.exprs.length) (pos p : ℕ) (inv : Bool) :
    ∃ c', CloseOut s (s.mgClose fi pos p inv) fi (s.contentOf fi) pos p c' := by
  obtain ⟨hhf, hn⟩ := hasForm_of_formOfNode hfo
  have hm : fm ∈ s.forms := List.mem_of_find?_eq_some hfo
  set more : WordProgram := if inv then [.dual p] else [] with hmore
  set p₀ := if inv then s.program.length else p with hp₀
  set s₀ : Record := { s with program := s.program ++ more } with hs₀
  have hr₀ : (if inv then ({ s with program := s.program ++ [.dual p] } : Record) else s) = s₀ := by
    cases inv <;> simp [hs₀, hmore]
  have hfo₀ : s₀.formOfNode (s₀.contentOf fi) = some fm := hfo
  have e : s.mgClose fi pos p inv = ((s₀.pushExprs [.close fm.map pos p₀, .close fm.node pos p₀]).setContent fi
      (s.exprs.length + 1)).setForm fm.node ⟨s.exprs.length + 1, fm.right, fm.left, s.exprs.length⟩ := by
    unfold Record.mgClose
    simp only
    rw [hr₀, hfo₀]
  rw [e]
  have hex : (s₀.pushExprs [.close fm.map pos p₀, .close fm.node pos p₀]).exprs =
      s.exprs ++ [.close fm.map pos p₀, .close fm.node pos p₀] := Record.pushExprs_exprs s₀ _
  obtain ⟨-, -, -, hfa, hpr, -⟩ := pushExprs_fields_m2r s₀ [.close fm.map pos p₀, .close fm.node pos p₀]
  have hfo' : (s₀.pushExprs [.close fm.map pos p₀, .close fm.node pos p₀]).forms = s.forms :=
    pushExprs_forms_mg s₀ _
  refine ⟨s.exprs.length + 1, ⟨⟨⟨more, ?_⟩, ⟨_, hex⟩⟩, ?_, ?_, ?_, ?_, by omega, by omega, p₀, fun hp => ?_, ?_⟩⟩
  · simp only [Record.setForm, Record.setContent]; rw [hpr]
  · simp only [Record.setForm, Record.setContent, List.length_modify]; rw [hfa]
  · simp only [Record.setForm, Record.setContent, Record.contentOf]; rw [hfa]
    exact contentOf_modify_self_mg _ hfi _
  · simp only [Record.setForm, Record.setContent, Record.HasForm]; rw [hfo']
    exact hasForm_map_ite_self ⟨fm, hm, rfl⟩
  · simp only [Record.setForm, Record.setContent]; rw [hex]; simp
  · simp only [Record.setForm, Record.setContent]; rw [hpr]
    cases inv <;> simp [hp₀, hmore, hs₀]; omega
  · simp only [Record.setForm, Record.setContent]; rw [hex, hn]; simp

/-- **A closing extends the record**, whether or not a form is found for the content. -/
theorem mgClose_extends (s : Record) (fi pos p : ℕ) (inv : Bool) : s.Extends (s.mgClose fi pos p inv) := by
  set s₀ : Record := if inv then ({ s with program := s.program ++ [.dual p] } : Record) else s with hs₀
  have h₀ : s.Extends s₀ := by
    cases inv
    · exact extends_refl_mg s
    · exact ⟨⟨[.dual p], rfl⟩, ⟨[], by simp [hs₀]⟩⟩
  unfold Record.mgClose
  simp only
  rw [← hs₀]
  split
  · exact h₀.trans_mg ⟨⟨[], by
      simp only [Record.setForm, Record.setContent, List.append_nil]
      exact (pushExprs_fields_m2r _ _).2.2.2.2.1⟩, ⟨_, by
      simp only [Record.setForm, Record.setContent]; exact Record.pushExprs_exprs _ _⟩⟩
  · exact h₀

end Record

end SymPlGH.Paper.Section14Record
