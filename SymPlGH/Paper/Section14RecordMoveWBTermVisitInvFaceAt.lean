module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvOps

/-!
# The unshaded bigon on records: the items of a content read along a reading (proof of Lemma 14.23, `Boxes`)

`Record.FaceAt s fi L W`: the content of the face `fi` has a form found for it, and its target items and those of its
map are, group by group, the items of the reading `L`, each group spelling the word `W` of its item. A rotation by
the first item moves the first group to the end (`FaceAt.rotItemFace`), a cup placed after a prefix of the reading
inserts two groups (`FaceAt.cupFace`), and the other faces are untouched (`FaceAt.frame`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The items of the content of the face `fi` read along the reading `L`**, each group spelling `W` of its item. -/
def Record.FaceAt (K : RecordKit) (s : Record) (fi : ℕ) (L : List RItem) (W : RItem → Word) : Prop :=
  ∃ fm, s.formOfNode (s.contentOf fi) = some fm ∧ ∃ (S : List Item) (G : List (List Item)),
    s.exprLegs K fm.node = some ([], G.flatten) ∧ s.exprLegs K fm.map = some (S, G.flatten) ∧
    List.Forall₂ (fun it l => itemsWord s.program l = W it) L G ∧
    ∀ l ∈ G, ∀ x ∈ l, x.InProgram s.program ∧ x.word s.program ≠ []

theorem forall₂_app {α β : Type} {R : α → β → Prop} : ∀ {a b : List α} {c d : List β},
    List.Forall₂ R a c → List.Forall₂ R b d → List.Forall₂ R (a ++ b) (c ++ d)
  | [], _, [], _, .nil, h => h
  | _ :: _, _, _ :: _, _, .cons h hr, h' => .cons h (forall₂_app hr h')

theorem forall₂_words_append {ws more : WordProgram} {W : RItem → Word} :
    ∀ {L : List RItem} {G : List (List Item)}, List.Forall₂ (fun it l => itemsWord ws l = W it) L G →
      (∀ l ∈ G, ∀ x ∈ l, x.InProgram ws) → List.Forall₂ (fun it l => itemsWord (ws ++ more) l = W it) L G
  | [], [], .nil, _ => .nil
  | _ :: _, l :: _, .cons h hr, hin => .cons (by
      rw [itemsWord_append_prog _ _ _ fun x hx => hin l List.mem_cons_self x hx]; exact h)
      (forall₂_words_append hr fun l' hl' => hin l' (List.mem_cons_of_mem _ hl'))

theorem items_append_prog {ws more : WordProgram} {G : List (List Item)}
    (h : ∀ l ∈ G, ∀ x ∈ l, x.InProgram ws ∧ x.word ws ≠ []) :
    ∀ l ∈ G, ∀ x ∈ l, x.InProgram (ws ++ more) ∧ x.word (ws ++ more) ≠ [] := by
  intro l hl x hx
  obtain ⟨h₁, h₂⟩ := h l hl x hx
  exact ⟨h₁.append more, by rw [Item.word_append _ _ x h₁]; exact h₂⟩

namespace Record.FaceAt

variable {s : Record} {W : RItem → Word}

/-- **A rotation by the first item moves the first group of the reading to its end.** -/
theorem rotItemFace (hg : s.GState K Kt letters bank Gen) (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim)
    (PL : PassLaws Kt letters) (ops : KitFormOps K Kt letters bank Gen) (hrot : ops.rotInv = true)
    (M : MapClosure K.A.dim letters Gen) (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) {fi : ℕ}
    (hfi : fi < s.faces.length) {x : RItem} {L : List RItem} (h : s.FaceAt K fi (x :: L) W) {it : Item}
    (hin : it.InProgram s.program) (hwire : ∀ a, it = .wire a → a.1 ∈ letters) (hw : it.word s.program = W x) :
    (s.rotItemFace ops fi it).GState K Kt letters bank Gen ∧ (s.rotItemFace ops fi it).FaceAt K fi (L ++ [x]) W ∧
      (s.rotItemFace ops fi it).exprs.length = s.exprs.length + 5 ∧
      (∃ more : WordProgram, more.length ≤ 1 ∧ (s.rotItemFace ops fi it).program = s.program ++ more) ∧
      (s.rotItemFace ops fi it).faces = s.faces.modify fi (fun f => (f.1, f.2.1, s.exprs.length + 4)) := by
  obtain ⟨fm, hfo, S, G, hc, hm, hF, hG⟩ := h
  cases hF with
  | cons hx hF' =>
    rename_i g G'
    have hc' : s.exprLegs K fm.node = some ([], g ++ G'.flatten) := by rw [hc]; rfl
    have hm' : s.exprLegs K fm.map = some (S, g ++ G'.flatten) := by rw [hm]; rfl
    obtain ⟨h₁, h₂, h₃, ⟨S', h₄⟩, h₅, ⟨more, hmore, h₆⟩, h₇⟩ := hg.rotItemFace_step hK hdim PL ops hrot M hbl hfi hfo
      hin hwire hc' hm' (hx.trans hw.symm) (fun y hy => (hG g List.mem_cons_self y hy).2)
    have hin' : ∀ l ∈ g :: G', ∀ y ∈ l, y.InProgram s.program := fun l hl y hy => (hG l hl y hy).1
    refine ⟨h₁, ⟨_, h₂, S', G' ++ [g], ?_, ?_, ?_, ?_⟩, h₅, ⟨more, hmore, h₆⟩, h₇⟩
    · simp only [rotItemForm]; rw [h₃]; simp
    · simp only [rotItemForm]; rw [h₄]; simp
    · rw [h₆]
      have := forall₂_words_append (more := more) (List.Forall₂.cons hx hF') hin'
      cases this with
      | cons a b => exact forall₂_app b (List.Forall₂.cons a .nil)
    · rw [h₆]
      intro l hl
      have hl' : l ∈ g :: G' := by
        simp only [List.mem_append, List.mem_singleton] at hl
        rcases hl with hl | rfl
        · exact List.mem_cons_of_mem _ hl
        · exact List.mem_cons_self
      exact items_append_prog hG l hl'

theorem forall₂_groups_split {α β : Type} {R : α → β → Prop} : ∀ {A B : List α} {G : List β},
    List.Forall₂ R (A ++ B) G → ∃ GA GB, G = GA ++ GB ∧ List.Forall₂ R A GA ∧ List.Forall₂ R B GB
  | [], _, G, h => ⟨[], G, rfl, .nil, h⟩
  | a :: A, B, g :: G, .cons h hr => by
    obtain ⟨GA, GB, rfl, h₁, h₂⟩ := forall₂_groups_split hr
    exact ⟨g :: GA, GB, rfl, .cons h h₁, h₂⟩

theorem itemsWord_flatten (ws : WordProgram) : ∀ G : List (List Item),
    itemsWord ws G.flatten = (G.map (itemsWord ws)).flatten
  | [] => rfl
  | l :: G => by simp only [List.flatten_cons, List.map_cons, itemsWord_app, itemsWord_flatten ws G]

theorem length_itemsWord_of_forall₂ {ws : WordProgram} {W : RItem → Word} :
    ∀ {A : List RItem} {GA : List (List Item)}, List.Forall₂ (fun it l => itemsWord ws l = W it) A GA →
      (itemsWord ws GA.flatten).length = (A.map fun a => (W a).length).sum
  | [], [], .nil => rfl
  | a :: A, l :: GA, .cons h hr => by
    simp only [List.flatten_cons, itemsWord_app, List.length_append, h, List.map_cons, List.sum_cons,
      length_itemsWord_of_forall₂ hr]

/-- **A cup placed after a prefix of the reading inserts its two items.** -/
theorem cupFace (hg : s.GState K Kt letters bank Gen) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters Gen) {fi : ℕ} (hfi : fi < s.faces.length) {A B : List RItem}
    (h : s.FaceAt K fi (A ++ B) W) {P : ℕ} (hP : P < s.program.length) {c₁ c₂ : RItem}
    (hc₁ : W c₁ = s.program.word P) (hc₂ : W c₂ = WordNode.dualWord (s.program.word P)) :
    (s.cupFace P fi (A.map fun a => (W a).length).sum).GState K Kt letters bank Gen ∧
      (s.cupFace P fi (A.map fun a => (W a).length).sum).FaceAt K fi (A ++ [c₁, c₂] ++ B) W ∧
      (s.cupFace P fi (A.map fun a => (W a).length).sum).exprs.length = s.exprs.length + 2 ∧
      (s.cupFace P fi (A.map fun a => (W a).length).sum).program = s.program ∧
      (s.cupFace P fi (A.map fun a => (W a).length).sum).faces =
        s.faces.modify fi (fun f => (f.1, f.2.1, s.exprs.length + 1)) := by
  obtain ⟨fm, hfo, S, G, hc, hm, hF, hG⟩ := h
  obtain ⟨GA, GB, rfl, hA, hB⟩ := forall₂_groups_split hF
  have hpos := length_itemsWord_of_forall₂ hA
  rw [← hpos]
  have hne : ∀ it ∈ GA.flatten, it.word s.program ≠ [] := by
    intro it hit
    obtain ⟨l, hl, hx⟩ := List.mem_flatten.mp hit
    exact (hG l (List.mem_append_left _ hl) it hx).2
  have hc' : s.exprLegs K fm.node = some ([], GA.flatten ++ GB.flatten) := by rw [hc, List.flatten_append]
  have hm' : s.exprLegs K fm.map = some (S, GA.flatten ++ GB.flatten) := by rw [hm, List.flatten_append]
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hg.cupFace_step hdim PL M hfi hfo hP hc' hm' hne
  refine ⟨h₁, ⟨_, h₂, S, GA ++ [[Item.node P false], [Item.node P true]] ++ GB, ?_, ?_, ?_, ?_⟩, h₅, h₆, h₇⟩
  · rw [h₃]; simp
  · rw [h₄]; simp
  · rw [h₆]
    exact forall₂_app (forall₂_app hA (.cons (by simp [itemsWord, Item.word, hc₁])
      (.cons (by simp [itemsWord, Item.word, hc₂]) .nil))) hB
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

/-- The form found for the node of a form, when the forms are of distinct nodes. -/
theorem formOfNode_of_mem {r : Record} (hnd : (r.forms.map BVForm.node).Nodup) {h : BVForm} (hh : h ∈ r.forms) :
    r.formOfNode h.node = some h := by
  unfold Record.formOfNode
  cases hf : r.forms.find? (fun g => decide (g.node = h.node)) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (by simp) (hf h hh)
  | some g =>
    have hg := List.mem_of_find?_eq_some hf
    have e : g.node = h.node := by simpa using List.find?_some hf
    rw [List.inj_on_of_nodup_map hnd hg hh e]

/-- **The other faces are untouched** by a step on the face `fi` that extends the record, changes only the content
of `fi` and keeps the forms of the other nodes. -/
theorem frame {s' : Record} (hg : s.GState K Kt letters bank Gen) (hg' : s'.GState K Kt letters bank Gen)
    (hext : s.Extends s') {fi c : ℕ} (hfi : fi < s.faces.length)
    (hfa : s'.faces = s.faces.modify fi (fun f => (f.1, f.2.1, c)))
    (hforms : ∀ h ∈ s.forms, h.node ≠ s.contentOf fi → h ∈ s'.forms) {fj : ℕ} (hj : fj ≠ fi)
    (hfj : fj < s.faces.length) {L : List RItem} (h : s.FaceAt K fj L W) : s'.FaceAt K fj L W := by
  obtain ⟨fm, hfo, S, G, hc, hm, hF, hG⟩ := h
  obtain ⟨hmem, hnode⟩ := Record.formOfNode_mem_node hfo
  have hcon : s'.contentOf fj = s.contentOf fj := by
    simp only [Record.contentOf, hfa]
    rw [List.getD_eq_getElem _ _ (by simpa using hfj), List.getD_eq_getElem _ _ hfj, List.getElem_modify_ne _ _
      (Ne.symm hj)]
  have hne : fm.node ≠ s.contentOf fi := by
    rw [hnode]
    simp only [Record.contentOf]
    rw [List.getD_eq_getElem _ _ hfj, List.getD_eq_getElem _ _ hfi]
    intro e
    have := (List.Nodup.getElem_inj_iff hg.contentsFree.1 (i := fj) (j := fi) (hi := by simpa using hfj)
      (hj := by simpa using hfi)).mp (by simpa using e)
    exact hj this
  have hmem' := hforms fm hmem hne
  obtain ⟨more, hmore⟩ := hext.program
  have hon := itemsOn_of_wellTyped hg.old.typed
  refine ⟨fm, ?_, S, G, ?_, ?_, ?_, ?_⟩
  · rw [hcon, ← hnode]; exact formOfNode_of_mem hg'.formsNodup.1 hmem'
  · rw [exprLegs_extend hg.old.detached hext hg.old.backward hg.old.below hon _ (hg.sound fm hmem).1, hc]
  · rw [exprLegs_extend hg.old.detached hext hg.old.backward hg.old.below hon _ (hg.sound fm hmem).2.1, hm]
  · rw [hmore]; exact forall₂_words_append hF fun l hl x hx => (hG l hl x hx).1
  · rw [hmore]; exact items_append_prog hG

end Record.FaceAt

end SymPlGH.Paper.Section14Record
