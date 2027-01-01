module

public import SymPlGH.Paper.Section14RecordContentGStateInit
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvFaceSteps
public import SymPlGH.Paper.Section14RecordMoveWLPInvFormsJuxt

/-!
# The words of the items of a content (proof of Lemma 14.23, `Boxes`)

`Record.FaceW s fi W`: the content of the face `fi` has a form found for it, and its target items and those of its
map are, group by group, items spelling the words of the list `W`. Every operation on the contents keeps the
invariants of the expressions (`Record.GState`) and moves the groups: a rotation by an item spelling the first groups
moves them to the end (`FaceW.rotItemFace`, `FaceW.rotItems`), a cup placed after some groups inserts two groups
(`FaceW.cupFace`), a juxtaposition puts the groups of one content before those of the other (`FaceW.juxt`), and a
closing against a string spelt by two neighbouring groups takes them out (`FaceW.sbClose`); the other faces are
untouched (`FaceW.frame`). Groups may be merged (`FaceW.coarsen`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The items of the content of the face `fi` in groups spelling the words `W`.** -/
def Record.FaceW (K : RecordKit) (s : Record) (fi : ℕ) (W : List Word) : Prop :=
  ∃ fm, s.formOfNode (s.contentOf fi) = some fm ∧ ∃ (S : List Item) (G : List (List Item)),
    s.exprLegs K fm.node = some ([], G.flatten) ∧ s.exprLegs K fm.map = some (S, G.flatten) ∧
    W = G.map (itemsWord s.program) ∧ ∀ l ∈ G, ∀ x ∈ l, x.InProgram s.program ∧ x.word s.program ≠ []

theorem map_itemsWord_append_prog {ws more : WordProgram} {G : List (List Item)}
    (h : ∀ l ∈ G, ∀ x ∈ l, x.InProgram ws) : G.map (itemsWord (ws ++ more)) = G.map (itemsWord ws) :=
  List.map_congr_left fun l hl => itemsWord_append_prog _ _ _ fun x hx => h l hl x hx

theorem itemsWord_flatten_map (ws : WordProgram) (G : List (List Item)) :
    itemsWord ws G.flatten = (G.map (itemsWord ws)).flatten := Record.FaceAt.itemsWord_flatten ws G

theorem itemsWord_single (ws : WordProgram) (x : Item) : itemsWord ws [x] = x.word ws := by
  simp [itemsWord]

theorem item_word_ne' {ws : WordProgram} (hne : ∀ p < ws.length, ws.word p ≠ []) {x : Item} (hx : x.InProgram ws) :
    x.word ws ≠ [] := by
  cases x with
  | node p b =>
    have := hne p hx
    cases b <;> simp [Item.word, WordNode.dualWord, this]
  | wire a => simp [Item.word]

namespace Record.FaceW

variable {s : Record}

/-- A content read along a reading reads the words of its items. -/
theorem of_faceAt {fi : ℕ} {L : List RItem} {W : RItem → Word} (h : s.FaceAt K fi L W) :
    s.FaceW K fi (L.map W) := by
  obtain ⟨fm, hfo, S, G, hc, hm, hF, hG⟩ := h
  refine ⟨fm, hfo, S, G, hc, hm, ?_, hG⟩
  clear hc hm hG hfo
  induction hF with
  | nil => rfl
  | cons h _ ih => simp [h, ih]

/-- **A rotation by an item spelling the first groups moves them to the end.** -/
theorem rotItemFace (hg : s.GState K Kt letters bank Gen) (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim)
    (PL : PassLaws Kt letters) (ops : KitFormOps K Kt letters bank Gen) (hrot : ops.rotInv = true)
    (M : MapClosure K.A.dim letters Gen) (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) {fi : ℕ}
    (hfi : fi < s.faces.length) {A B : List Word} (h : s.FaceW K fi (A ++ B)) {it : Item}
    (hin : it.InProgram s.program) (hwire : ∀ a, it = .wire a → a.1 ∈ letters) (hw : it.word s.program = A.flatten) :
    (s.rotItemFace ops fi it).GState K Kt letters bank Gen ∧ (s.rotItemFace ops fi it).FaceW K fi (B ++ A) ∧
      (s.rotItemFace ops fi it).exprs.length = s.exprs.length + 5 ∧
      (∃ more : WordProgram, more.length ≤ 1 ∧ (s.rotItemFace ops fi it).program = s.program ++ more) ∧
      s.FaceStep (s.rotItemFace ops fi it) fi := by
  obtain ⟨fm, hfo, S, G, hc, hm, hW, hG⟩ := h
  obtain ⟨GA, GB, rfl, hA, hB⟩ := List.map_eq_append_iff.mp hW.symm
  have hc' : s.exprLegs K fm.node = some ([], GA.flatten ++ GB.flatten) := by rw [hc, List.flatten_append]
  have hm' : s.exprLegs K fm.map = some (S, GA.flatten ++ GB.flatten) := by rw [hm, List.flatten_append]
  have hw' : itemsWord s.program GA.flatten = it.word s.program := by rw [hw, itemsWord_flatten_map, hA]
  have hT₁ : ∀ x ∈ GA.flatten, x.word s.program ≠ [] := by
    intro x hx
    obtain ⟨l, hl, hx⟩ := List.mem_flatten.mp hx
    exact (hG l (List.mem_append_left _ hl) x hx).2
  obtain ⟨h₁, h₂, h₃, ⟨S', h₄⟩, h₅, ⟨more, hmore, h₆⟩, h₇⟩ := hg.rotItemFace_step hK hdim PL ops hrot M hbl hfi hfo
    hin hwire hc' hm' hw' hT₁
  obtain ⟨_, _, _, _, hsw, -⟩ := rotItemFace_swap ops hfi hfo it
  have hin' : ∀ l ∈ GA ++ GB, ∀ x ∈ l, x.InProgram s.program := fun l hl x hx => (hG l hl x hx).1
  refine ⟨h₁, ⟨_, h₂, S', GB ++ GA, ?_, ?_, ?_, ?_⟩, h₅, ⟨more, hmore, h₆⟩, Record.FaceStep.of_swap hsw⟩
  · simp only [rotItemForm]; rw [h₃, List.flatten_append]
  · simp only [rotItemForm]; rw [h₄, List.flatten_append]
  · rw [h₆, map_itemsWord_append_prog (fun l hl => hin' l (by simp at hl ⊢; tauto)), List.map_append, hA, hB]
  · rw [h₆]
    intro l hl
    exact items_append_prog hG l (by simp at hl ⊢; tauto)

/-- **The rotations by items spelling the first blocks of groups move them to the end.** -/
theorem rotItems (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (hrot : ops.rotInv = true) (M : MapClosure K.A.dim letters Gen)
    (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) {fi : ℕ} :
    ∀ (xs : List (List Word)) (its : List Item) (s : Record) (L : List Word), s.GState K Kt letters bank Gen →
      fi < s.faces.length → s.FaceW K fi (xs.flatten ++ L) →
      List.Forall₂ (fun x it => it.InProgram s.program ∧ (∀ a, it = .wire a → a.1 ∈ letters) ∧
        it.word s.program = x.flatten) xs its →
      (Record.rotItems ops fi its s).GState K Kt letters bank Gen ∧
        (Record.rotItems ops fi its s).FaceW K fi (L ++ xs.flatten) ∧
        (Record.rotItems ops fi its s).exprs.length = s.exprs.length + 5 * its.length ∧
        (∃ more : WordProgram, more.length ≤ its.length ∧ (Record.rotItems ops fi its s).program = s.program ++ more) ∧
        s.FaceStep (Record.rotItems ops fi its s) fi
  | [], [], s, L, hg, hfi, h, .nil => by
    refine ⟨hg, by simpa [Record.rotItems] using h, by simp [Record.rotItems], ⟨[], by simp, by simp [Record.rotItems]⟩,
      Record.FaceStep.refl s fi hfi⟩
  | x :: xs, it :: its, s, L, hg, hfi, h, .cons ⟨hin, hwire, hw⟩ hr => by
    have h' : s.FaceW K fi (x ++ (xs.flatten ++ L)) := by simpa using h
    obtain ⟨g₁, f₁, l₁, ⟨more, hmore, hp⟩, hst₁⟩ := rotItemFace hg hK hdim PL ops hrot M hbl hfi h' hin hwire hw
    have hfi₁ : fi < (s.rotItemFace ops fi it).faces.length := by rw [hst₁.faces]; simpa using hfi
    have hr' : List.Forall₂ (fun y jt => jt.InProgram (s.rotItemFace ops fi it).program ∧
        (∀ a, jt = .wire a → a.1 ∈ letters) ∧ jt.word (s.rotItemFace ops fi it).program = y.flatten) xs its := by
      refine hr.imp fun y jt ⟨a, b, c⟩ => ⟨?_, b, ?_⟩
      · rw [hp]; exact a.append more
      · rw [hp, Item.word_append _ _ jt a]; exact c
    obtain ⟨g₂, f₂, l₂, ⟨more₂, hmore₂, hp₂⟩, hst₂⟩ := rotItems hK hdim PL ops hrot M hbl xs its
      (s.rotItemFace ops fi it) (L ++ x) g₁ hfi₁ (by simpa using f₁) hr'
    have hrw : Record.rotItems ops fi (it :: its) s = Record.rotItems ops fi its (s.rotItemFace ops fi it) := rfl
    rw [hrw]
    refine ⟨g₂, by simpa using f₂, by rw [l₂, l₁]; simp; ring, ⟨more ++ more₂, by simp; omega, by
      rw [hp₂, hp, List.append_assoc]⟩, ?_⟩
    exact hst₁.trans hfi (fun h hh => (hg.below.forms h hh).1) hst₂

/-- **A cup placed after some groups inserts its two groups.** -/
theorem cupFace (hg : s.GState K Kt letters bank Gen) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters Gen) {fi : ℕ} (hfi : fi < s.faces.length) {A B : List Word}
    (h : s.FaceW K fi (A ++ B)) {P : ℕ} (hP : P < s.program.length) :
    (s.cupFace P fi (A.map List.length).sum).GState K Kt letters bank Gen ∧
      (s.cupFace P fi (A.map List.length).sum).FaceW K fi
        (A ++ [s.program.word P, WordNode.dualWord (s.program.word P)] ++ B) ∧
      (s.cupFace P fi (A.map List.length).sum).exprs.length = s.exprs.length + 2 ∧
      (s.cupFace P fi (A.map List.length).sum).program = s.program ∧
      s.FaceStep (s.cupFace P fi (A.map List.length).sum) fi := by
  obtain ⟨fm, hfo, S, G, hc, hm, hW, hG⟩ := h
  obtain ⟨GA, GB, rfl, hA, hB⟩ := List.map_eq_append_iff.mp hW.symm
  have hpos : (A.map List.length).sum = (itemsWord s.program GA.flatten).length := by
    rw [itemsWord_flatten_map, hA, List.length_flatten]
  rw [hpos]
  have hne : ∀ it ∈ GA.flatten, it.word s.program ≠ [] := by
    intro it hit
    obtain ⟨l, hl, hx⟩ := List.mem_flatten.mp hit
    exact (hG l (List.mem_append_left _ hl) it hx).2
  have hc' : s.exprLegs K fm.node = some ([], GA.flatten ++ GB.flatten) := by rw [hc, List.flatten_append]
  have hm' : s.exprLegs K fm.map = some (S, GA.flatten ++ GB.flatten) := by rw [hm, List.flatten_append]
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hg.cupFace_step hdim PL M hfi hfo hP hc' hm' hne
  refine ⟨h₁, ⟨_, h₂, S, GA ++ [[Item.node P false], [Item.node P true]] ++ GB, ?_, ?_, ?_, ?_⟩, h₅, h₆,
    Record.FaceStep.of_swap (cupFace_swap hfi hfo P _)⟩
  · rw [h₃]; simp
  · rw [h₄]; simp
  · rw [h₆, List.map_append, List.map_append, hA, hB]
    simp only [List.map_cons, List.map_nil, itemsWord_single]
    rfl
  · rw [h₆]
    intro l hl x hx
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hl
    rcases hl with (hl | rfl | rfl) | hl
    · exact hG l (List.mem_append_left _ hl) x hx
    · simp only [List.mem_singleton] at hx; subst hx
      exact ⟨hP, by simpa [Item.word] using hg.ne P hP⟩
    · simp only [List.mem_singleton] at hx; subst hx
      exact ⟨hP, by simpa [Item.word, WordNode.dualWord] using hg.ne P hP⟩
    · exact hG l (List.mem_append_right _ hl) x hx

/-- **The other faces are untouched** by a step on the face `fi`. -/
theorem frame {s' : Record} (hg : s.GState K Kt letters bank Gen) (hg' : s'.GState K Kt letters bank Gen)
    {fi : ℕ} (hst : s.FaceStep s' fi) (hfi : fi < s.faces.length) {fj : ℕ} (hj : fj ≠ fi)
    (hfj : fj < s.faces.length) {W : List Word} (h : s.FaceW K fj W) : s'.FaceW K fj W := by
  obtain ⟨fm, hfo, S, G, hc, hm, hW, hG⟩ := h
  obtain ⟨hmem, hnode⟩ := Record.formOfNode_mem_node hfo
  have hcon : s'.contentOf fj = s.contentOf fj := by
    have e := hst.faces
    unfold Record.contentOf
    rw [e, List.getD_eq_getElem _ _ (by simpa using hfj), List.getD_eq_getElem _ _ hfj, List.getElem_modify_ne _ _
      (Ne.symm hj)]
  have hne : fm.node ≠ s.contentOf fi := by
    rw [hnode]
    simp only [Record.contentOf]
    rw [List.getD_eq_getElem _ _ hfj, List.getD_eq_getElem _ _ hfi]
    intro e
    have := (List.Nodup.getElem_inj_iff hg.contentsFree.1 (i := fj) (j := fi) (hi := by simpa using hfj)
      (hj := by simpa using hfi)).mp (by simpa using e)
    exact hj this
  have hmem' := hst.forms fm hmem hne
  have hext := hst.ext
  obtain ⟨more, hmore⟩ := hext.program
  have hon := itemsOn_of_wellTyped hg.old.typed
  refine ⟨fm, ?_, S, G, ?_, ?_, ?_, ?_⟩
  · rw [hcon, ← hnode]; exact Record.FaceAt.formOfNode_of_mem hg'.formsNodup.1 hmem'
  · rw [exprLegs_extend hg.old.detached hext hg.old.backward hg.old.below hon _ (hg.sound fm hmem).1, hc]
  · rw [exprLegs_extend hg.old.detached hext hg.old.backward hg.old.below hon _ (hg.sound fm hmem).2.1, hm]
  · rw [hmore, hW, map_itemsWord_append_prog fun l hl x hx => (hG l hl x hx).1]
  · rw [hmore]; exact items_append_prog hG

/-- **Neighbouring groups merged.** -/
theorem coarsen {fi : ℕ} {B : List (List Word)} (h : s.FaceW K fi B.flatten) : s.FaceW K fi (B.map List.flatten) := by
  obtain ⟨fm, hfo, S, G, hc, hm, hW, hG⟩ := h
  -- regroup the groups of items along the blocks
  have key : ∀ (B : List (List Word)) (G : List (List Item)), B.flatten = G.map (itemsWord s.program) →
      ∃ H : List (List (List Item)), G = H.flatten ∧ B.map List.flatten = H.map fun h => itemsWord s.program h.flatten := by
    intro B
    induction B with
    | nil => intro G hG; exact ⟨[], by simpa using hG.symm, rfl⟩
    | cons b B ih =>
      intro G hG
      rw [List.flatten_cons] at hG
      obtain ⟨Gb, GB, rfl, hb, hB⟩ := List.map_eq_append_iff.mp hG.symm
      obtain ⟨H, rfl, hH⟩ := ih GB hB.symm
      refine ⟨Gb :: H, rfl, ?_⟩
      simp only [List.map_cons, hH, itemsWord_flatten_map, hb]
  obtain ⟨H, rfl, hH⟩ := key B G hW
  refine ⟨fm, hfo, S, H.map List.flatten, by rw [hc, List.flatten_flatten], by rw [hm, List.flatten_flatten],
    by rw [hH, List.map_map]; rfl, fun l hl x hx => ?_⟩
  obtain ⟨h', hh', rfl⟩ := List.mem_map.mp hl
  obtain ⟨l', hl', hx'⟩ := List.mem_flatten.mp hx
  exact hG l' (List.mem_flatten.mpr ⟨h', hh', hl'⟩) x hx'

/-- **A closing against a string spelt by two neighbouring groups takes them out.** -/
theorem sbClose (hg : s.GState K Kt letters bank Gen) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters Gen) {fi : ℕ} (hfi : fi < s.faces.length) {N C : List Word} {p : ℕ}
    (hp : p < s.program.length) (dual : Bool)
    (h : s.FaceW K fi (N ++ [closeWord s.program p dual, WordNode.dualWord (closeWord s.program p dual)] ++ C)) :
    (s.sbClose fi (N.map List.length).sum p dual).GState K Kt letters bank Gen ∧
      (s.sbClose fi (N.map List.length).sum p dual).FaceW K fi (N ++ C) ∧
      (s.sbClose fi (N.map List.length).sum p dual).exprs.length = s.exprs.length + 2 ∧
      (∃ more : WordProgram, more.length ≤ 1 ∧ (s.sbClose fi (N.map List.length).sum p dual).program = s.program ++ more) ∧
      s.FaceStep (s.sbClose fi (N.map List.length).sum p dual) fi := by
  obtain ⟨fm, hfo, S, G, hc, hm, hW, hG⟩ := h
  have hW' : G.map (itemsWord s.program) =
      N ++ ([closeWord s.program p dual, WordNode.dualWord (closeWord s.program p dual)] ++ C) := by
    rw [← hW, List.append_assoc]
  obtain ⟨GN, GR, rfl, hN, hR⟩ := List.map_eq_append_iff.mp hW'
  obtain ⟨GUF, GC, rfl, hUF, hC⟩ := List.map_eq_append_iff.mp hR
  obtain ⟨gU, gF, rfl⟩ : ∃ gU gF, GUF = [gU, gF] := by
    rcases GUF with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp at hUF ⊢
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hUF
  have hpos : (N.map List.length).sum = (itemsWord s.program GN.flatten).length := by
    rw [itemsWord_flatten_map, ← hN, List.length_flatten]
  rw [hpos]
  have hc' : s.exprLegs K fm.node = some ([], GN.flatten ++ (gU ++ gF) ++ GC.flatten) := by
    rw [hc]; simp [List.flatten_append]
  have hm' : s.exprLegs K fm.map = some (S, GN.flatten ++ (gU ++ gF) ++ GC.flatten) := by
    rw [hm]; simp [List.flatten_append]
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hg.sbClose_step hdim PL M hfi hfo hp dual hc' hm' rfl hUF.1 hUF.2
  have hsw := sbClose_swap hfi hfo (itemsWord s.program GN.flatten).length p dual
  obtain ⟨more, hmore⟩ := hsw.program
  have hml : more.length ≤ 1 := by
    have e : (s.sbClose fi (itemsWord s.program GN.flatten).length p dual).program =
        s.program ++ (if dual then [WordNode.dual p] else []) := by
      cases dual
      · unfold Record.sbClose; simp only [Bool.false_eq_true, ite_false]; rw [hfo]
        simp [Record.setForm, Record.setContent, Record.pushExprs_program]
      · unfold Record.sbClose
        simp only [ite_true]
        have hf₀ : ({ s with program := s.program ++ [WordNode.dual p] } : Record).formOfNode
            (({ s with program := s.program ++ [WordNode.dual p] } : Record).contentOf fi) = some fm := hfo
        rw [hf₀]
        simp [Record.setForm, Record.setContent, Record.pushExprs_program]
    rw [e] at hmore
    have := List.append_cancel_left hmore
    rw [← this]; cases dual <;> simp
  have hin : ∀ l ∈ GN ++ GC, ∀ x ∈ l, x.InProgram s.program := fun l hl x hx =>
    (hG l (by simp at hl ⊢; tauto) x hx).1
  refine ⟨h₁, ⟨_, h₂, S, GN ++ GC, by rw [h₃, List.flatten_append], by rw [h₄, List.flatten_append], ?_, ?_⟩, h₅,
    ⟨more, hml, hmore⟩, Record.FaceStep.of_swap hsw⟩
  · rw [hmore, map_itemsWord_append_prog hin, List.map_append, hN, hC]
  · rw [hmore]
    intro l hl
    exact items_append_prog hG l (by simp at hl ⊢; tauto)

/-- **The juxtaposition of the content of the face `1` with that of the face `0`, the face `0` taken out**, puts the
groups of the first before those of the second, at the face `0`. -/
theorem juxt (hg : s.GState K Kt letters bank Gen) (hdim : K.A.dim = Kt.dim)
    (ops : KitFormOps K Kt letters bank Gen) (M : MapClosure K.A.dim letters Gen)
    (hbl : ∀ σ b, bank σ b → (K.wire b).1 ∈ letters) (h2 : 2 ≤ s.faces.length) {W₁ W₂ : List Word}
    (h₁ : s.FaceW K 1 W₁) (h₂ : s.FaceW K 0 W₂) :
    ((s.mgJuxt ops 1 0).dropFace 0).GState K Kt letters bank Gen ∧
      ((s.mgJuxt ops 1 0).dropFace 0).FaceW K 0 (W₁ ++ W₂) ∧
      ((s.mgJuxt ops 1 0).dropFace 0).exprs.length = s.exprs.length + 5 ∧
      (∃ more : WordProgram, ((s.mgJuxt ops 1 0).dropFace 0).program = s.program ++ more) ∧
      ((s.mgJuxt ops 1 0).dropFace 0).faces = (s.faces.modify 1 fun f => (f.1, f.2.1, s.exprs.length + 4)).eraseIdx 0 := by
  obtain ⟨f₁, hfo₁, S₁, G₁, hc₁, hm₁, hW₁, hG₁⟩ := h₁
  obtain ⟨f₂, hfo₂, S₂, G₂, hc₂, hm₂, hW₂, hG₂⟩ := h₂
  obtain ⟨hmem₁, -⟩ := Record.formOfNode_mem_node hfo₁
  obtain ⟨hmem₂, -⟩ := Record.formOfNode_mem_node hfo₂
  obtain ⟨tO, tL, ⟨S', tM⟩, tT⟩ := juxtStep_typed ops hg.old (hg.sound f₁ hmem₁) (hg.sound f₂ hmem₂)
    (hg.banks f₁ hmem₁).1 (hg.banks f₁ hmem₁).2 (hg.banks f₂ hmem₂).1 (hg.banks f₂ hmem₂).2 hc₁ hm₁ hc₂ hm₂
  have hJ : s.mgJuxt ops 1 0 = { (wlpJuxtStep ops s f₁ f₂).1 with
      faces := (wlpJuxtStep ops s f₁ f₂).1.faces.modify 1 fun f => (f.1, f.2.1, s.exprs.length + 4)
      forms := ((wlpJuxtStep ops s f₁ f₂).1.forms.filter fun h => h.node ≠ f₂.node).map fun h =>
        if h.node = f₁.node then mgJForm ops s f₁ f₂ else h } := by
    unfold Record.mgJuxt; rw [hfo₁, hfo₂]; rfl
  have hO : OldExprs K (s.mgJuxt ops 1 0) := by
    rw [hJ]; exact ⟨tO.backward, tO.below, fun i hi => tO.typed i hi, tO.detached⟩
  have hL : (s.mgJuxt ops 1 0).exprLegs K (s.exprs.length + 4) = some ([], G₁.flatten ++ G₂.flatten) := by
    rw [hJ]; exact tL
  have hM : ∃ S', (s.mgJuxt ops 1 0).exprLegs K (s.exprs.length + 3) = some (S', G₁.flatten ++ G₂.flatten) :=
    ⟨S', by rw [hJ]; exact tM⟩
  have hT : (s.mgJuxt ops 1 0).ExprTypedFrom K s.exprs.length := by
    rw [hJ]; intro i hi hn; exact tT i hi hn
  obtain ⟨g', hlen, hprog, hfaces, hforms⟩ := hg.mgJuxt_step hdim ops M hbl (by omega) (by omega) (by omega) hfo₁ hfo₂
    hO hL hM hT
  have hp : (s.mgJuxt ops 1 0).program = s.program ++ wlpWireNodes K (wlpOptWires
      (ops.gatherR f₁.right f₁.left f₂.right f₂.left) (ops.gatherL f₁.right f₁.left f₂.right f₂.left) ++
      (wlpOptWires f₁.right f₁.left ++ wlpOptWires f₂.right f₂.left)) := by
    rw [hJ]; simp [wlpJuxtStep, Record.pushExprs_program]
  set R := (s.mgJuxt ops 1 0).dropFace 0
  have hRp : R.program = s.program ++ _ := hprog.trans hp
  have hcon : R.contentOf 0 = s.exprs.length + 4 := by
    unfold Record.contentOf; rw [hfaces, List.eraseIdx_zero]
    rw [List.getD_eq_getElem _ _ (by simp; omega)]
    simp only [List.getElem_tail]
    rw [List.getElem_modify_eq]
  have hmemJ : mgJForm ops s f₁ f₂ ∈ R.forms := by
    rw [hforms]
    refine List.mem_map.mpr ⟨f₁, List.mem_filter.mpr ⟨hmem₁, ?_⟩, by simp⟩
    have hne : s.contentOf 1 ≠ s.contentOf 0 := by
      unfold Record.contentOf
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      intro e
      have := (List.Nodup.getElem_inj_iff hg.contentsFree.1 (i := 1) (j := 0) (hi := by simp; omega)
        (hj := by simp; omega)).mp (by simpa using e)
      omega
    obtain ⟨-, e₁⟩ := Record.formOfNode_mem_node hfo₁
    obtain ⟨-, e₂⟩ := Record.formOfNode_mem_node hfo₂
    simp only [decide_eq_true_eq]
    rw [e₁, e₂]; exact hne
  have hin : ∀ l ∈ G₁ ++ G₂, ∀ x ∈ l, x.InProgram s.program ∧ x.word s.program ≠ [] := by
    intro l hl; rcases List.mem_append.mp hl with hl | hl
    · exact hG₁ l hl
    · exact hG₂ l hl
  refine ⟨g', ⟨mgJForm ops s f₁ f₂, ?_, S', G₁ ++ G₂, ?_, ?_, ?_, ?_⟩, hlen, ⟨_, hRp⟩, hfaces⟩
  · rw [hcon]; exact Record.FaceAt.formOfNode_of_mem g'.formsNodup.1 hmemJ
  · rw [List.flatten_append]; exact hL
  · rw [List.flatten_append]
    show (s.mgJuxt ops 1 0).exprLegs K (s.exprs.length + 3) = _
    rw [hJ]; exact tM
  · rw [hRp, map_itemsWord_append_prog fun l hl x hx => (hin l hl x hx).1, List.map_append, hW₁, hW₂]
  · rw [hRp]; exact items_append_prog hin

/-- A content depends only on the program, the expressions, the forms and the content node. -/
theorem of_eq {s' : Record} {fi fj : ℕ} {W : List Word} (h : s.FaceW K fi W) (hp : s'.program = s.program)
    (he : s'.exprs = s.exprs) (hf : s'.forms = s.forms) (hc : s'.contentOf fj = s.contentOf fi) : s'.FaceW K fj W := by
  obtain ⟨fm, hfo, S, G, h₁, h₂, h₃, h₄⟩ := h
  have hl : ∀ i, s'.exprLegs K i = s.exprLegs K i := fun i => by unfold Record.exprLegs; rw [hp, he]
  refine ⟨fm, ?_, S, G, by rw [hl]; exact h₁, by rw [hl]; exact h₂, by rw [hp]; exact h₃, by rw [hp]; exact h₄⟩
  rw [hc]; unfold Record.formOfNode at hfo ⊢; rw [hf]; exact hfo

theorem itemWord_length' (r : Record) (it : RItem) : (r.itemWord it).length = (r.program.word it.node).length := by
  unfold Record.itemWord crossWord
  dsimp only
  split <;> (try split) <;> simp [WordNode.dualWord]

theorem map_words_of_lengths {ws : WordProgram} {F : RItem → Word} :
    ∀ {L : List RItem} {G : List (List Item)},
      List.Forall₂ (fun it l => (itemsWord ws l).length = (ws.word it.node).length) L G →
      (∀ it ∈ L, (F it).length = (ws.word it.node).length) →
      (G.map (itemsWord ws)).flatten = L.flatMap F → G.map (itemsWord ws) = L.map F
  | [], [], .nil, _, _ => rfl
  | it :: L, l :: G, .cons h hr, hF, he => by
    simp only [List.map_cons, List.flatten_cons, List.flatMap_cons] at he ⊢
    obtain ⟨e₁, e₂⟩ := List.append_inj he (by rw [h, hF it List.mem_cons_self])
    rw [e₁, map_words_of_lengths hr (fun x hx => hF x (List.mem_cons_of_mem _ hx)) e₂]

/-- **The content of a face of a record of the run reads the strings of the items of its reading**, on any record with
a longer program, the same expressions and forms, and the same content at the face `fi`. -/
theorem of_runInv {r : Record} (hI : RunInv K r) (hF : r.FormsSound K Kt) (hK : K.DetachedLocal) {f : List ℕ × List (List RItem) × ℕ}
    (hf : f ∈ r.faces) {s : Record} (hp : ∃ more, s.program = r.program ++ more) (he : s.exprs = r.exprs)
    (hfo : s.forms = r.forms) {fi : ℕ} (hc : s.contentOf fi = f.2.2) :
    s.FaceW K fi ((Record.faceReading f).map r.itemWord) := by
  obtain ⟨fm, hfm, hn⟩ := hF.2 f hf
  obtain ⟨its, hl, hF₂⟩ := hI.contentItems f hf
  obtain ⟨src, tgt, h₁, h₂⟩ := hI.formItems fm hfm
  rw [hn, hl] at h₁
  simp only [Option.some.injEq, Prod.mk.injEq] at h₁
  obtain ⟨-, rfl⟩ := h₁
  have hlt : f.2.2 < r.exprs.length := by rw [← hn]; exact (hF.1 fm hfm).1
  obtain ⟨cs, ct, hce, -, hct, hcon'⟩ := hI.typed f.2.2 hlt
  rw [hl] at hce
  simp only [Option.some.injEq, Prod.mk.injEq] at hce
  obtain ⟨rfl, rfl⟩ := hce
  have hword := hI.contentWord f hf
  rw [← hct, itemsWord_flatten_map] at hword
  have hW : its.map (itemsWord r.program) = (Record.faceReading f).map r.itemWord :=
    map_words_of_lengths hF₂ (fun it _ => itemWord_length' r it) hword
  have hext : r.Extends s := ⟨hp, ⟨[], by rw [he, List.append_nil]⟩⟩
  have hon := itemsOn_of_wellTyped hI.typed
  obtain ⟨more, hmore⟩ := hp
  have hin : ∀ l ∈ its, ∀ x ∈ l, x.InProgram r.program := fun l hl' x hx =>
    hcon' x (List.mem_append_right _ (List.mem_flatten.mpr ⟨l, hl', hx⟩))
  refine ⟨fm, ?_, src, its, ?_, ?_, ?_, ?_⟩
  · rw [hc, ← hn]; refine Record.FaceAt.formOfNode_of_mem (r := s) (by rw [hfo]; exact hI.formsNodup.1) ?_
    rw [hfo]; exact hfm
  · rw [exprLegs_extend hK hext hI.backward hI.exprsBelow hon _ (by rw [hn]; exact hlt), hn, hl]
  · rw [exprLegs_extend hK hext hI.backward hI.exprsBelow hon _ (hF.1 fm hfm).2.1, h₂]
  · rw [hmore, map_itemsWord_append_prog hin, hW]
  · rw [hmore]
    intro l hl' x hx
    have hx' := hin l hl' x hx
    exact ⟨hx'.append more, by rw [Item.word_append _ _ x hx']; exact item_word_ne' hI.wordsNonempty hx'⟩

end Record.FaceW

end SymPlGH.Paper.Section14Record
