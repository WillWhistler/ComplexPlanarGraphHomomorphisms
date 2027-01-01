module

public import SymPlGH.Paper.Section14RecordMoveShadedFormsCount

/-!
# Two faces with their forms under the operations of the merged content (proof of Lemma 14.23, `Boxes`)

The merged content of the shaded bigon is written on a record holding two faces with their stored forms. An
operation on the content of one face (a rotation past items, a cup) replaces its form by a form of a new node and
keeps the earlier values, so the other face keeps its form, found for it, with the invariants of a rotated face
(`FaceRot.keep_map`, `rotItems_keep`, `cupFace_keep`, `sbWrap_keep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

theorem find?_eq_some_of_unique {α : Type} {p : α → Bool} {l : List α} {g : α} (hg : g ∈ l) (hp : p g = true)
    (hu : ∀ x ∈ l, p x = true → x = g) : l.find? p = some g := by
  induction l with
  | nil => simp at hg
  | cons a l ih =>
    rw [List.find?_cons]
    by_cases ha : p a = true
    · rw [ha]; exact congrArg some (hu a List.mem_cons_self ha)
    · simp only [Bool.not_eq_true] at ha
      rw [ha]
      rcases List.mem_cons.mp hg with rfl | hg
      · rw [hp] at ha; exact absurd ha (by decide)
      · exact ih hg fun x hx => hu x (List.mem_cons_of_mem _ hx)

theorem Record.FormSoundAt.of_values {r r' : Record} {f : BVForm} (h : r.FormSoundAt K Kt f)
    (hlen : r.exprs.length ≤ r'.exprs.length)
    (hv : ∀ i < r.exprs.length, nodeValue K r' i = nodeValue K r i) : r'.FormSoundAt K Kt f := by
  obtain ⟨hn, hm, hs, hf⟩ := h
  refine ⟨by omega, by omega, ?_⟩
  rw [hv _ hn, hv _ hm]
  exact ⟨hs, hf⟩

theorem contentOf_modify_ne (r : Record) {fi fj : ℕ} (h : fi ≠ fj)
    (φ : List ℕ × List (List RItem) × ℕ → List ℕ × List (List RItem) × ℕ) :
    ({ r with faces := r.faces.modify fi φ } : Record).contentOf fj = r.contentOf fj := by
  unfold Record.contentOf
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_modify]
  simp [h]

/-- **The other face keeps its form** under an operation on one face that replaces the form of its content by the
form of a new node and keeps the earlier values. -/
theorem FaceRot.keep_map {s s' : Record} {fi fj : ℕ} {g gnew fm new : BVForm}
    (h : FaceRot K Kt letters bank s fj g) (h' : FaceRot K Kt letters bank s' fi gnew) (hij : fi ≠ fj)
    (huniq : ∀ x ∈ s.forms, x.node = g.node → x = g) (hfm : fm.node ≠ g.node) (hnew : s.exprs.length ≤ new.node)
    {φ : List ℕ × List (List RItem) × ℕ → List ℕ × List (List RItem) × ℕ} (hfaces : s'.faces = s.faces.modify fi φ)
    (hforms : s'.forms = s.forms.map (fun x => if x.node = fm.node then new else x))
    (hlen : s.exprs.length ≤ s'.exprs.length) (hv : ∀ i < s.exprs.length, nodeValue K s' i = nodeValue K s i) :
    FaceRot K Kt letters bank s' fj g ∧ ∀ x ∈ s'.forms, x.node = g.node → x = g := by
  have hnode : g.node = s.contentOf fj := by have := List.find?_some h.form; simpa using this
  have hgn := h.nodes g h.mem
  have hcont : s'.contentOf fj = s.contentOf fj := by
    have e : s' = { s' with faces := s.faces.modify fi φ } := by rw [← hfaces]
    rw [e]
    have := contentOf_modify_ne ({ s' with faces := s.faces } : Record) hij φ
    exact this
  have hgmem : g ∈ s'.forms := by
    rw [hforms]; exact List.mem_map.mpr ⟨g, h.mem, by rw [_root_.if_neg (Ne.symm hfm)]⟩
  have huniq' : ∀ x ∈ s'.forms, x.node = g.node → x = g := by
    intro x hx hxn
    rw [hforms] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    split at hxn
    · omega
    · rw [_root_.if_neg (by assumption)]; exact huniq y hy hxn
  refine ⟨⟨h'.backward, h'.below, h'.on, ?_, ?_, hgmem, h'.nodes, h.sound.of_values hlen hv,
    h.right, h.left, ?_⟩, huniq'⟩
  · rw [hfaces, List.length_modify]; exact h.face
  · unfold Record.formOfNode
    rw [hcont]
    refine find?_eq_some_of_unique hgmem (by simp [hnode]) fun x hx hp => huniq' x hx (by simpa [hnode] using hp)
  · rw [hv _ h.sound.2.1, hv _ hgn]
    exact h.mapTgt

/-- **The other face keeps its form under rotations of one face past items.** -/
theorem rotItems_keep (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (M : MapClosure K.A.dim letters Gen) {fi fj : ℕ} (hij : fi ≠ fj)
    (g : BVForm) :
    ∀ (its : List Item) (s : Record) (fm : BVForm), FaceRot K Kt letters bank s fi fm →
      FaceRot K Kt letters bank s fj g → (∀ x ∈ s.forms, x.node = g.node → x = g) → fm.node ≠ g.node →
      (∀ it ∈ its, it.InProgram s.program) → (∀ it ∈ its, ∀ a, it = .wire a → a.1 ∈ letters) →
      (∃ R, (nodeValue K s fm.node).tgt = itemsWord s.program its ++ R) →
      FaceRot K Kt letters bank (Record.rotItems ops fi its s) fj g ∧
        ∀ x ∈ (Record.rotItems ops fi its s).forms, x.node = g.node → x = g
  | [], s, _, _, hg, hu, _, _, _, _ => ⟨hg, hu⟩
  | it :: its, s, fm, hr, hg, hu, hne, hin, hwire, ⟨R, hv⟩ => by
    have hin₀ : it.InProgram s.program := hin it List.mem_cons_self
    have hw₀ : ∀ a, it = .wire a → a.1 ∈ letters := hwire it List.mem_cons_self
    have hv₀ : (nodeValue K s fm.node).tgt = it.word s.program ++ (itemsWord s.program its ++ R) := by
      rw [hv]; simp [itemsWord, List.append_assoc]
    have hJ₀ : (nodeValue K s fm.map).tgt = it.word s.program ++ (itemsWord s.program its ++ R) := by
      rw [hr.mapTgt, hv₀]
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, ⟨more, hmore, h₇⟩, h₈, h₉, h₁₀⟩ :=
      Record.rotItemFace_spec hK hdim PL ops M hr.backward hr.below hr.on hr.face hr.form hr.mem hr.nodes hr.sound
        hr.right hr.left hin₀ hw₀ hv₀ hJ₀
    have hmt := Record.rotItemFace_mapTgt hK hdim PL ops M hr.backward hr.below hr.on hr.face hr.form hr.mem hr.nodes
      hr.sound hr.right hr.left hin₀ hw₀ hv₀ hJ₀
    obtain ⟨pB, pE, pO, -, -⟩ := Record.rotItemFace_prog ops hr.backward hr.below hr.on fi hin₀ hw₀
    set s₁ := s.rotItemFace ops fi it with hs₁
    set g₁ := rotItemForm ops s.exprs.length fm (it.word s.program) with hg₁
    have hnode : fm.node = s.contentOf fi := by have := List.find?_some hr.form; simpa using this
    have hgm : g₁ ∈ s₁.forms := by
      rw [h₈]; exact List.mem_map.mpr ⟨fm, hr.mem, by simp⟩
    have hr₁ : FaceRot K Kt letters bank s₁ fi g₁ := by
      refine ⟨pB, pE, pO, by rw [h₉, List.length_modify]; exact hr.face, by rw [h₁]; exact h₂, hgm, ?_, h₃,
        optBank_rotWire ops (onWord_item_dual hr.on hin₀ hw₀) hr.right,
        optBank_rotWire ops (onWord_item_dual hr.on hin₀ hw₀) hr.left, hmt⟩
      intro h hh
      rw [h₈] at hh
      obtain ⟨h', hh', rfl⟩ := List.mem_map.mp hh
      have := hr.nodes h' hh'
      split <;> simp [hg₁, rotItemForm] <;> omega
    obtain ⟨hg₁', hu₁⟩ := FaceRot.keep_map hg hr₁ hij hu hne (by simp [hg₁, rotItemForm]) h₉ h₈ (by omega) h₅
    have hin₁ : ∀ it' ∈ its, it'.InProgram s₁.program := fun it' h' => by
      rw [h₇]; exact (hin it' (List.mem_cons_of_mem _ h')).append more
    have hws : itemsWord s₁.program its = itemsWord s.program its := by
      rw [h₇]; exact itemsWord_append_prog _ _ _ fun it' h' => hin it' (List.mem_cons_of_mem _ h')
    have hv₁ : (nodeValue K s₁ g₁.node).tgt = itemsWord s₁.program its ++ (R ++ it.word s.program) := by
      show (nodeValue K s₁ (s.exprs.length + 4)).tgt = _
      rw [h₄, ← hnode]
      simp only [NVal.rotateOut]
      rw [hv₀, List.drop_left, List.take_left, hws, List.append_assoc]
    have hgn := hg.nodes g hg.mem
    exact rotItems_keep hK hdim PL ops M hij g its s₁ g₁ hr₁ hg₁' hu₁
      (by show s.exprs.length + 4 ≠ g.node; omega) hin₁ (fun it' h' => hwire it' (List.mem_cons_of_mem _ h'))
      ⟨R ++ it.word s.program, hv₁⟩

/-- **A cup placed in a content with a sound form keeps the invariants of a rotated face** (`FaceRot`). -/
theorem cupFace_faceRot_sb (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters) {r : Record} {fi : ℕ}
    {fm : BVForm} (hr : FaceRot K Kt letters bank r fi fm) {P pos : ℕ} (hP : P < r.program.length)
    (hpos : pos ≤ (nodeValue K r fm.node).tgt.length) :
    FaceRot K Kt letters bank (r.cupFace P fi pos) fi ⟨r.exprs.length + 1, fm.right, fm.left, r.exprs.length⟩ ∧
      (r.cupFace P fi pos).contentOf fi = r.exprs.length + 1 ∧
      nodeValue K (r.cupFace P fi pos) (r.exprs.length + 1) =
        NVal.insertOut pos (NVal.cupOf (r.program.word P)) (nodeValue K r fm.node) ∧
      (∀ i < r.exprs.length, nodeValue K (r.cupFace P fi pos) i = nodeValue K r i) ∧
      (r.cupFace P fi pos).exprs = r.exprs ++ [.placeCup P fm.map pos, .placeCup P fm.node pos] ∧
      (r.cupFace P fi pos).program = r.program ∧
      (r.cupFace P fi pos).faces = r.faces.modify fi (fun f => (f.1, f.2.1, r.exprs.length + 1)) ∧
      (r.cupFace P fi pos).forms =
        r.forms.map (fun h => if h.node = fm.node then ⟨r.exprs.length + 1, fm.right, fm.left, r.exprs.length⟩ else h) := by
  have hnode : fm.node = r.contentOf fi := by have := List.find?_some hr.form; simpa using this
  have hlen : ((nodeValue K r fm.node).tgt.take pos).length = pos := by
    rw [List.length_take]; exact Nat.min_eq_left hpos
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ :=
    Record.cupFace_spec hdim PL hr.face hr.form hr.mem hr.nodes hr.sound (hr.on P hP) hlen
      (List.take_append_drop _ _).symm hr.mapTgt
  rw [← hnode] at h₄
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, h₃, hr.right, hr.left, ?_⟩, h₁, h₄, h₆, h₇, h₈, h₁₀, h₉⟩
  · rw [h₈]; exact hr.backward
  · intro e he
    rw [h₈]
    rw [h₇] at he
    rcases List.mem_append.mp he with he | he
    · exact hr.below e he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> exact hP
  · rw [h₈]; exact hr.on
  · rw [h₁₀, List.length_modify]; exact hr.face
  · rw [h₁]; exact h₂
  · rw [h₉]; exact List.mem_map.mpr ⟨fm, hr.mem, by simp⟩
  · intro h hh
    rw [h₉] at hh
    obtain ⟨h', hh', rfl⟩ := List.mem_map.mp hh
    rw [h₇]
    have := hr.nodes h' hh'
    split <;> simp <;> omega
  · show (nodeValue K _ (r.exprs.length)).tgt = (nodeValue K _ (r.exprs.length + 1)).tgt
    rw [h₄, h₅]
    simp only [NVal.insertOut, hr.mapTgt]

/-- **The other face keeps its form under a cup placed in one face.** -/
theorem cupFace_keep (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters) {r : Record} {fi fj : ℕ} (hij : fi ≠ fj)
    {fm g : BVForm} (hr : FaceRot K Kt letters bank r fi fm) (hg : FaceRot K Kt letters bank r fj g)
    (hu : ∀ x ∈ r.forms, x.node = g.node → x = g) (hne : fm.node ≠ g.node) {P pos : ℕ} (hP : P < r.program.length)
    (hpos : pos ≤ (nodeValue K r fm.node).tgt.length) :
    FaceRot K Kt letters bank (r.cupFace P fi pos) fj g ∧
      ∀ x ∈ (r.cupFace P fi pos).forms, x.node = g.node → x = g := by
  obtain ⟨h₀, -, -, h₆, h₇, -, h₁₀, h₉⟩ := cupFace_faceRot_sb hdim PL hr hP hpos
  exact FaceRot.keep_map hg h₀ hij hu hne (by simp) h₁₀ h₉ (by rw [h₇]; simp) h₆

end SymPlGH.Paper.Section14Record
