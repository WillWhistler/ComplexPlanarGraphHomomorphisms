module

public import SymPlGH.Paper.Section14RecordPlusRunsFormMergeSteps

/-!
# The forms of the contents through the steps of the merged content

Each step of `Record.mgContent` (a rotation `Record.rotBy`, the juxtaposition `Record.mgJuxt`, a closing
`Record.mgClose`) gives the face it acts on the form of the step (`formOfNode_rotBy_self`, `formOfNode_mgJuxt_self`,
`formOfNode_mgClose_self`) and keeps the form of the content of every other face (`formOfNode_rotBy_other` and its
companions), when the nodes and the maps of the forms lie below the expressions (`Record.FormsBelow`), which every step
keeps.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-! ## Finding a form in a list of forms after a step -/

theorem find?_map_ite_new {l : List BVForm} {a n : ℕ} {x : BVForm} (hx : x.node = n)
    (hnew : ∀ h ∈ l, h.node ≠ n) (ha : ∃ h ∈ l, h.node = a) :
    (l.map fun h => if h.node = a then x else h).find? (fun h => decide (h.node = n)) = some x := by
  induction l with
  | nil => obtain ⟨h, hh, -⟩ := ha; cases hh
  | cons y l ih =>
    by_cases hy : y.node = a
    · simp [hy, hx]
    · have hyn : ¬ y.node = n := hnew y (by simp)
      have ha' : ∃ h ∈ l, h.node = a := by
        obtain ⟨h, hh, he⟩ := ha
        rcases List.mem_cons.mp hh with rfl | hh
        · exact absurd he hy
        · exact ⟨h, hh, he⟩
      simp only [List.map_cons, hy, ite_false, List.find?_cons, hyn, decide_false]
      exact ih (fun h hh => hnew h (List.mem_cons_of_mem _ hh)) ha'

theorem find?_map_ite_old {l : List BVForm} {a n : ℕ} {x : BVForm} (hna : n ≠ a) (hxn : x.node ≠ n) :
    (l.map fun h => if h.node = a then x else h).find? (fun h => decide (h.node = n)) =
      l.find? (fun h => decide (h.node = n)) := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    by_cases hy : y.node = a
    · have han : ¬ a = n := fun h => hna h.symm
      simp only [List.map_cons, hy, ite_true, List.find?_cons, hxn, decide_false, han]
      exact ih
    · simp only [List.map_cons, hy, ite_false, List.find?_cons]
      split
      · rfl
      · exact ih

theorem find?_filter_ne {l : List BVForm} {b n : ℕ} (hnb : n ≠ b) :
    (l.filter fun h => decide (h.node ≠ b)).find? (fun h => decide (h.node = n)) =
      l.find? (fun h => decide (h.node = n)) := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    by_cases hy : y.node = b
    · simp only [List.filter_cons, hy, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
      have hbn : ¬ b = n := fun h => hnb h.symm
      simp only [List.find?_cons, hy, hbn, decide_false]
      exact ih
    · simp only [List.filter_cons, ne_eq, hy, not_false_eq_true, decide_true, ite_true, List.find?_cons]
      split
      · rfl
      · exact ih

namespace Record

/-- **The nodes and the maps of the forms lie below the expressions.** -/
def FormsBelow (s : Record) : Prop := ∀ h ∈ s.forms, h.node < s.exprs.length ∧ h.map < s.exprs.length

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

theorem rotBy_nil (s : Record) (fi : ℕ) : s.rotBy ops fi [] = s := by
  unfold Record.rotBy; simp [Record.dualPairs, pushAll]

/-! ## A rotation -/

/-- **A rotation gives the face the rotated form.** -/
theorem formOfNode_rotBy_self (s : Record) {fi : ℕ} {fm : BVForm} (hfi : fi < s.faces.length)
    (hfo : s.formOfNode (s.contentOf fi) = some fm) (hB : FormsBelow s) {l : List (ℕ × Bool)} (hl : l ≠ []) :
    ∃ p ws, pushAll s.program (Record.dualPairs l) = (some p, ws) ∧ s.rotBy ops fi l =
      ({ s with
        program := ws
        exprs := s.exprs ++ rotateNodes ops { s with program := ws } fm p (itemsString s.program l).length
        faces := s.faces.modify fi (fun f => (f.1, f.2.1, s.exprs.length + 4))
        forms := s.forms.map (fun h => if h.node = fm.node then rotateForm ops { s with program := ws } fm p else h) } :
          Record) ∧
      (s.rotBy ops fi l).formOfNode ((s.rotBy ops fi l).contentOf fi) =
        some (rotateForm ops { s with program := ws } fm p) ∧
      FormsBelow (s.rotBy ops fi l) := by
  obtain ⟨p, ws, hpa, he⟩ := rotBy_eq ops s hfo hl
  refine ⟨p, ws, hpa, he, ?_, ?_⟩ <;> rw [he]
  · simp only [Record.formOfNode, Record.contentOf]
    simp only [contentOf_modify_self_mg _ hfi]
    exact find?_map_ite_new rfl (fun h hh => by have := (hB h hh).1; omega)
      ⟨fm, List.mem_of_find?_eq_some hfo, rfl⟩
  · intro h hh
    simp only [List.mem_map] at hh
    obtain ⟨h₀, hh₀, rfl⟩ := hh
    simp only [List.length_append, rotateNodes, List.length_cons, List.length_nil]
    split
    · simp [rotateForm]
    · have := hB h₀ hh₀; omega

/-- **A rotation keeps the forms of the contents of the other faces.** -/
theorem formOfNode_rotBy_other (s : Record) {fi : ℕ} {fm : BVForm} (hfo : s.formOfNode (s.contentOf fi) = some fm)
    (l : List (ℕ × Bool)) {fj : ℕ} (hj : fj ≠ fi) (hne : s.contentOf fj ≠ fm.node)
    (hlt : s.contentOf fj < s.exprs.length) :
    (s.rotBy ops fi l).contentOf fj = s.contentOf fj ∧
      (s.rotBy ops fi l).formOfNode ((s.rotBy ops fi l).contentOf fj) = s.formOfNode (s.contentOf fj) := by
  rcases eq_or_ne l [] with rfl | hl
  · rw [rotBy_nil]; exact ⟨rfl, rfl⟩
  obtain ⟨p, ws, -, he⟩ := rotBy_eq ops s hfo hl
  have hc : (s.rotBy ops fi l).contentOf fj = s.contentOf fj := by
    rw [he]; simp only [Record.contentOf]; exact contentOf_modify_ne_mg _ hj _
  refine ⟨hc, ?_⟩
  rw [hc, he]
  simp only [Record.formOfNode]
  exact find?_map_ite_old hne (by simp only [rotateForm]; omega)

theorem formsBelow_rotBy (s : Record) {fi : ℕ} {fm : BVForm} (hfi : fi < s.faces.length)
    (hfo : s.formOfNode (s.contentOf fi) = some fm) (hB : FormsBelow s) (l : List (ℕ × Bool)) :
    FormsBelow (s.rotBy ops fi l) := by
  rcases eq_or_ne l [] with rfl | hl
  · rw [rotBy_nil]; exact hB
  · obtain ⟨-, -, -, -, -, h⟩ := formOfNode_rotBy_self ops s hfi hfo hB hl; exact h

/-! ## The juxtaposition -/

/-- **The juxtaposition gives the face beyond the form of the juxtaposition.** -/
theorem formOfNode_mgJuxt_self (s : Record) {fB fD : ℕ} {f₁ f₂ : BVForm} (hfB : fB < s.faces.length)
    (h₁ : s.formOfNode (s.contentOf fB) = some f₁) (h₂ : s.formOfNode (s.contentOf fD) = some f₂)
    (hne : f₁.node ≠ f₂.node) (hB : FormsBelow s) :
    (s.mgJuxt ops fB fD).formOfNode ((s.mgJuxt ops fB fD).contentOf fB) =
      some ⟨s.exprs.length + 4, ops.gatherR f₁.right f₁.left f₂.right f₂.left,
        ops.gatherL f₁.right f₁.left f₂.right f₂.left, s.exprs.length + 3⟩ ∧
      FormsBelow (s.mgJuxt ops fB fD) := by
  rw [mgJuxt_eq ops s h₁ h₂]
  refine ⟨?_, ?_⟩
  · simp only [Record.formOfNode, Record.contentOf]
    simp only [contentOf_modify_self_mg _ hfB]
    refine find?_map_ite_new rfl (fun h hh => ?_) ⟨f₁, List.mem_filter.mpr ⟨List.mem_of_find?_eq_some h₁, ?_⟩, rfl⟩
    · have := (hB h (List.mem_filter.mp hh).1).1; omega
    · simpa using hne
  · intro h hh
    simp only [List.mem_map] at hh
    obtain ⟨h₀, hh₀, rfl⟩ := hh
    have hm₀ := (List.mem_filter.mp hh₀).1
    simp only [List.length_append, juxtNodes, List.length_cons, List.length_nil, List.length_singleton]
    split
    · simp only; omega
    · have := hB h₀ hm₀; omega

/-- **The juxtaposition keeps the forms of the contents of the other faces.** -/
theorem formOfNode_mgJuxt_other (s : Record) {fB fD : ℕ} {f₁ f₂ : BVForm}
    (h₁ : s.formOfNode (s.contentOf fB) = some f₁) (h₂ : s.formOfNode (s.contentOf fD) = some f₂) {fj : ℕ}
    (hj : fj ≠ fB) (hne₁ : s.contentOf fj ≠ f₁.node) (hne₂ : s.contentOf fj ≠ f₂.node)
    (hlt : s.contentOf fj < s.exprs.length) :
    (s.mgJuxt ops fB fD).contentOf fj = s.contentOf fj ∧
      (s.mgJuxt ops fB fD).formOfNode ((s.mgJuxt ops fB fD).contentOf fj) = s.formOfNode (s.contentOf fj) := by
  have hc : (s.mgJuxt ops fB fD).contentOf fj = s.contentOf fj := by
    rw [mgJuxt_eq ops s h₁ h₂]; simp only [Record.contentOf]; exact contentOf_modify_ne_mg _ hj _
  refine ⟨hc, ?_⟩
  rw [hc, mgJuxt_eq ops s h₁ h₂]
  simp only [Record.formOfNode]
  rw [find?_map_ite_old hne₁ (by simp only; omega), find?_filter_ne hne₂]

/-! ## A closing -/

/-- **A closing gives the face the closed form.** -/
theorem formOfNode_mgClose_self (s : Record) {fi : ℕ} {fm : BVForm} (hfi : fi < s.faces.length)
    (hfo : s.formOfNode (s.contentOf fi) = some fm) (hB : FormsBelow s) (pos p : ℕ) (inv : Bool) :
    (s.mgClose fi pos p inv).formOfNode ((s.mgClose fi pos p inv).contentOf fi) =
      some ⟨s.exprs.length + 1, fm.right, fm.left, s.exprs.length⟩ ∧ FormsBelow (s.mgClose fi pos p inv) := by
  rw [mgClose_unfold s hfo pos p inv]
  refine ⟨?_, ?_⟩
  · simp only [Record.formOfNode, Record.contentOf]
    simp only [contentOf_modify_self_mg _ hfi]
    exact find?_map_ite_new rfl (fun h hh => by have := (hB h hh).1; omega)
      ⟨fm, List.mem_of_find?_eq_some hfo, rfl⟩
  · intro h hh
    simp only [List.mem_map] at hh
    obtain ⟨h₀, hh₀, rfl⟩ := hh
    simp only [List.length_append, List.length_cons, List.length_nil]
    split
    · simp only; omega
    · have := hB h₀ hh₀; omega

/-- **A closing keeps the forms of the contents of the other faces.** -/
theorem formOfNode_mgClose_other (s : Record) {fi : ℕ} {fm : BVForm} (hfo : s.formOfNode (s.contentOf fi) = some fm)
    (pos p : ℕ) (inv : Bool) {fj : ℕ} (hj : fj ≠ fi) (hne : s.contentOf fj ≠ fm.node)
    (hlt : s.contentOf fj < s.exprs.length) :
    (s.mgClose fi pos p inv).contentOf fj = s.contentOf fj ∧
      (s.mgClose fi pos p inv).formOfNode ((s.mgClose fi pos p inv).contentOf fj) = s.formOfNode (s.contentOf fj) := by
  have hc : (s.mgClose fi pos p inv).contentOf fj = s.contentOf fj := by
    rw [mgClose_unfold s hfo pos p inv]; simp only [Record.contentOf]; exact contentOf_modify_ne_mg _ hj _
  refine ⟨hc, ?_⟩
  rw [hc, mgClose_unfold s hfo pos p inv]
  simp only [Record.formOfNode]
  exact find?_map_ite_old hne (by simp only; omega)

end Record

end SymPlGH.Paper.Section14Record
