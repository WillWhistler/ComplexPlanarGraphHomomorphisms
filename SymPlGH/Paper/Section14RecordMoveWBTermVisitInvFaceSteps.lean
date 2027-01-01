module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvFaceAt

/-!
# The unshaded bigon on records: the rotations of a content by items (proof of Lemma 14.23, `Boxes`)

A step on the face `fi` (`Record.FaceStep`) extends the record, changes only the content of `fi`, to an old node or a
new one, and keeps the forms of the other nodes; steps compose. The rotations of a content by the items of a prefix of
its reading (`Record.rotItems`) move that prefix to the end of the reading (`FaceAt.rotItems`), five expression nodes
and at most one program node for each item.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **A step on the face `fi`.** -/
structure Record.FaceStep (s s' : Record) (fi : ℕ) : Prop where
  ext : s.Extends s'
  faces : s'.faces = s.faces.modify fi (fun f => (f.1, f.2.1, s'.contentOf fi))
  forms : ∀ h ∈ s.forms, h.node ≠ s.contentOf fi → h ∈ s'.forms
  content : s'.contentOf fi = s.contentOf fi ∨ s.exprs.length ≤ s'.contentOf fi

theorem modify_modify_content (l : List (List ℕ × List (List RItem) × ℕ)) (fi a b : ℕ) :
    (l.modify fi (fun f => (f.1, f.2.1, a))).modify fi (fun f => (f.1, f.2.1, b)) =
      l.modify fi (fun f => (f.1, f.2.1, b)) := by
  apply List.ext_getElem (by simp)
  intro j h₁ h₂
  simp only [List.getElem_modify]
  split <;> rfl

namespace Record.FaceStep

variable {s s' s'' : Record} {fi : ℕ}

theorem refl (s : Record) (fi : ℕ) (hfi : fi < s.faces.length) : s.FaceStep s fi := by
  refine ⟨⟨⟨[], by simp⟩, ⟨[], by simp⟩⟩, ?_, fun h hh _ => hh, Or.inl rfl⟩
  apply List.ext_getElem (by simp)
  intro j h₁ h₂
  simp only [List.getElem_modify]
  split
  · next e => subst e; simp only [Record.contentOf]; rw [List.getD_eq_getElem _ _ hfi]
  · rfl

theorem of_faces {s s' : Record} {fi c : ℕ} (hfi : fi < s.faces.length)
    (h : s'.faces = s.faces.modify fi (fun f => (f.1, f.2.1, c))) : s'.contentOf fi = c := by
  simp only [Record.contentOf, h]
  rw [List.getD_eq_getElem _ _ (by simpa using hfi), List.getElem_modify_eq]

theorem trans (hfi : fi < s.faces.length) (hlt : ∀ h ∈ s.forms, h.node < s.exprs.length)
    (h₁ : s.FaceStep s' fi) (h₂ : s'.FaceStep s'' fi) : s.FaceStep s'' fi := by
  obtain ⟨⟨m₁, e₁⟩, ⟨n₁, f₁⟩⟩ := h₁.ext
  obtain ⟨⟨m₂, e₂⟩, ⟨n₂, f₂⟩⟩ := h₂.ext
  have hl : s.exprs.length ≤ s'.exprs.length := by rw [f₁]; simp
  refine ⟨⟨⟨m₁ ++ m₂, by rw [e₂, e₁, List.append_assoc]⟩, ⟨n₁ ++ n₂, by rw [f₂, f₁, List.append_assoc]⟩⟩, ?_,
    fun h hh hne => h₂.forms h (h₁.forms h hh hne) ?_, ?_⟩
  · rw [h₂.faces, h₁.faces, modify_modify_content]
  · have := hlt h hh
    rcases h₁.content with e | e
    · rw [e]; exact hne
    · omega
  · rcases h₂.content with e | e
    · rw [e]; exact h₁.content
    · right; omega

theorem of_swap {fm fm' : BVForm} {new : List ENode} (h : s.FaceSwap s' fi fm fm' new) : s.FaceStep s' fi := by
  have hc : s'.contentOf fi = fm'.node := of_faces h.face h.faces
  refine ⟨h.extends_, by rw [hc]; exact h.faces, fun g hg hne => ?_, Or.inr (by rw [hc]; exact h.node_new.1)⟩
  rw [h.forms]
  exact List.mem_map.mpr ⟨g, hg, by rw [if_neg (by rw [← h.content]; exact hne)]⟩

end Record.FaceStep

namespace Record.FaceAt

variable {W : RItem → Word}

/-- **The rotations by the items of a prefix of the reading move it to the end.** -/
theorem rotItems (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (hrot : ops.rotInv = true) (M : MapClosure K.A.dim letters Gen)
    (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) {fi : ℕ} :
    ∀ (xs : List RItem) (its : List Item) (s : Record) (L : List RItem), s.GState K Kt letters bank Gen →
      fi < s.faces.length → s.FaceAt K fi (xs ++ L) W →
      List.Forall₂ (fun x it => it.InProgram s.program ∧ (∀ a, it = .wire a → a.1 ∈ letters) ∧
        it.word s.program = W x) xs its →
      (Record.rotItems ops fi its s).GState K Kt letters bank Gen ∧
        (Record.rotItems ops fi its s).FaceAt K fi (L ++ xs) W ∧
        (Record.rotItems ops fi its s).exprs.length = s.exprs.length + 5 * its.length ∧
        (∃ more : WordProgram, more.length ≤ its.length ∧ (Record.rotItems ops fi its s).program = s.program ++ more) ∧
        s.FaceStep (Record.rotItems ops fi its s) fi
  | [], [], s, L, hg, hfi, h, .nil => by
    refine ⟨hg, by simpa [Record.rotItems] using h, by simp [Record.rotItems], ⟨[], by simp, by simp [Record.rotItems]⟩,
      Record.FaceStep.refl s fi hfi⟩
  | x :: xs, it :: its, s, L, hg, hfi, h, .cons ⟨hin, hwire, hw⟩ hr => by
    have h' : s.FaceAt K fi (x :: (xs ++ L)) W := by simpa using h
    obtain ⟨g₁, f₁, l₁, ⟨more, hmore, hp⟩, hfa⟩ := rotItemFace hg hK hdim PL ops hrot M hbl hfi h' hin hwire hw
    obtain ⟨_, _, _, _, hsw, -⟩ := rotItemFace_swap ops hfi
      (show s.formOfNode (s.contentOf fi) = some _ from (Classical.choose_spec h').1) it
    have hfi₁ : fi < (s.rotItemFace ops fi it).faces.length := by rw [hfa]; simpa using hfi
    have hr' : List.Forall₂ (fun y jt => jt.InProgram (s.rotItemFace ops fi it).program ∧
        (∀ a, jt = .wire a → a.1 ∈ letters) ∧ jt.word (s.rotItemFace ops fi it).program = W y) xs its := by
      refine hr.imp fun y jt ⟨a, b, c⟩ => ⟨?_, b, ?_⟩
      · rw [hp]; exact a.append more
      · rw [hp, Item.word_append _ _ jt a]; exact c
    obtain ⟨g₂, f₂, l₂, ⟨more₂, hmore₂, hp₂⟩, hst₂⟩ := rotItems hK hdim PL ops hrot M hbl xs its (s.rotItemFace ops fi it) (L ++ [x]) g₁ hfi₁
      (by simpa using f₁) hr'
    have hrw : Record.rotItems ops fi (it :: its) s = Record.rotItems ops fi its (s.rotItemFace ops fi it) := rfl
    rw [hrw]
    refine ⟨g₂, by simpa using f₂, by rw [l₂, l₁]; simp; ring, ⟨more ++ more₂, by simp; omega, by
      rw [hp₂, hp, List.append_assoc]⟩, ?_⟩
    exact (Record.FaceStep.of_swap hsw).trans hfi (fun h hh => (hg.below.forms h hh).1) hst₂

end Record.FaceAt

end SymPlGH.Paper.Section14Record
