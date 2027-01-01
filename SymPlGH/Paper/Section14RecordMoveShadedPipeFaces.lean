module

public import SymPlGH.Paper.Section14RecordMoveShadedForms

/-!
# The faces of the merged content of the shaded bigon (Lemma 14.9(a), proof of Lemma 14.23, `Boxes`)

Every operation of the pipeline of the merged content (`Record.sbPipe`) replaces the content of one face and keeps
the faces otherwise (`Record.ContentSwap`). After the juxtaposition the first face is taken out, so the record of the
pipeline has the second face across the bigon, holding the merged content, then the other faces of the record
(`Record.sbPipe_faces`). The contents of the faces of the record after the move are those of the pipeline, in another
order (`Record.sbF_contents_perm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The faces of `s'` are those of `s` with the content of the face `fi` replaced.** -/
def Record.ContentSwap (s s' : Record) (fi : ℕ) : Prop :=
  ∃ c : ℕ, s'.faces = s.faces.modify fi fun f => (f.1, f.2.1, c)

theorem modify_content_modify_content (l : List (List ℕ × List (List RItem) × ℕ)) (fi a b : ℕ) :
    (l.modify fi (fun f => (f.1, f.2.1, a))).modify fi (fun f => (f.1, f.2.1, b)) =
      l.modify fi (fun f => (f.1, f.2.1, b)) := by
  apply List.ext_getElem (by simp)
  intro j h₁ h₂
  simp only [List.getElem_modify]
  split <;> rfl

namespace Record.ContentSwap

theorem swap_refl (s : Record) (fi : ℕ) : s.ContentSwap s fi := by
  refine ⟨s.contentOf fi, ?_⟩
  apply List.ext_getElem (by simp)
  intro j h₁ h₂
  simp only [List.getElem_modify]
  split
  · next e => subst e; simp only [Record.contentOf]; rw [List.getD_eq_getElem _ _ h₁]
  · rfl

theorem swap_of_faces {s s' : Record} (fi : ℕ) (h : s'.faces = s.faces) : s.ContentSwap s' fi := by
  obtain ⟨c, hc⟩ := swap_refl s fi
  exact ⟨c, h.trans hc⟩

theorem swap_trans {s s' s'' : Record} {fi : ℕ} (h₁ : s.ContentSwap s' fi) (h₂ : s'.ContentSwap s'' fi) :
    s.ContentSwap s'' fi := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  exact ⟨b, by rw [hb, ha, modify_content_modify_content]⟩

theorem swap_setContent (s : Record) (fi c : ℕ) : s.ContentSwap (s.setContent fi c) fi := ⟨c, rfl⟩

theorem swap_pushExprs (s : Record) (fi : ℕ) (es : List ENode) : s.ContentSwap (s.pushExprs es) fi :=
  swap_of_faces fi (pushExprs_faces s es)

theorem swap_pushWord (s : Record) (fi : ℕ) (w : WordNode ℕ ℕ) : s.ContentSwap (s.pushWord w) fi := swap_of_faces fi rfl

theorem swap_rotFace (ops : KitFormOps K Kt letters bank Gen) (s : Record) (fi p k : ℕ) :
    s.ContentSwap (s.rotFace ops fi p k) fi := by
  unfold Record.rotFace
  split
  · exact swap_refl s fi
  · exact ⟨s.exprs.length + 4, by
      show ((s.pushExprs _).setContent fi _).faces = _
      simp only [Record.setContent, pushExprs_faces]⟩

theorem swap_cupFace (s : Record) (P fi pos : ℕ) : s.ContentSwap (s.cupFace P fi pos) fi := by
  unfold Record.cupFace
  split
  · exact swap_refl s fi
  · exact ⟨s.exprs.length + 1, by
      show ((s.pushExprs _).setContent fi _).faces = _
      simp only [Record.setContent, pushExprs_faces]⟩

theorem swap_rotItemFace (ops : KitFormOps K Kt letters bank Gen) (s : Record) (fi : ℕ) (it : Item) :
    s.ContentSwap (s.rotItemFace ops fi it) fi := by
  rcases it with ⟨p, b⟩ | a
  · cases b
    · exact (swap_pushWord s fi _).swap_trans (swap_rotFace ops _ fi _ _)
    · exact swap_rotFace ops s fi _ _
  · exact (swap_pushWord s fi _).swap_trans (swap_rotFace ops _ fi _ _)

theorem swap_rotItems (ops : KitFormOps K Kt letters bank Gen) (fi : ℕ) :
    ∀ (its : List Item) (s : Record), s.ContentSwap (Record.rotItems ops fi its s) fi
  | [], s => swap_refl s fi
  | it :: its, s => (swap_rotItemFace ops s fi it).swap_trans (swap_rotItems ops fi its _)

theorem swap_sbCupsP (fi : ℕ) (ws : WordProgram) :
    ∀ (l : List ℕ) (pos : ℕ) (s : Record), s.ContentSwap (Record.sbCupsP fi ws l pos s) fi
  | [], _, s => swap_refl s fi
  | _ :: l, pos, s => (swap_cupFace s _ fi pos).swap_trans (swap_sbCupsP fi ws l _ _)

theorem swap_sbWrapF (ops : KitFormOps K Kt letters bank Gen) (s : Record) (fi : ℕ) (l : List ℕ)
    (o : Option ℕ) : s.ContentSwap (Record.sbWrapF ops fi l o s) fi := by
  cases o with
  | none => exact swap_refl s fi
  | some p => exact (swap_sbCupsP fi s.program l 0 s).swap_trans (swap_rotItems ops fi _ _)

theorem swap_sbClose (s : Record) (fi pos p : ℕ) (dual : Bool) : s.ContentSwap (s.sbClose fi pos p dual) fi := by
  have key : ∀ (r₀ : Record) (p₀ : ℕ), r₀.faces = s.faces → s.ContentSwap
      (match r₀.formOfNode (r₀.contentOf fi) with
        | some fm =>
          ((r₀.pushExprs [.close fm.map pos p₀, .close fm.node pos p₀]).setContent fi (r₀.exprs.length + 1)).setForm
            fm.node ⟨r₀.exprs.length + 1, fm.right, fm.left, r₀.exprs.length⟩
        | none => r₀) fi := by
    intro r₀ p₀ h
    split
    · exact ⟨r₀.exprs.length + 1, by
        show ((r₀.pushExprs _).setContent fi _).faces = _
        simp only [Record.setContent, pushExprs_faces, h]⟩
    · exact swap_of_faces fi h
  unfold Record.sbClose
  cases dual
  · exact key s p rfl
  · exact key _ _ rfl

theorem swap_sbCloses (ws : WordProgram) (fi : ℕ) :
    ∀ (l : List (ℕ × ℕ × Bool)) (its : List RItem) (s : Record), s.ContentSwap (Record.sbCloses ws fi l its s) fi
  | [], _, s => swap_refl s fi
  | (_, p, _) :: rest, _, s => (swap_sbClose s fi _ p _).swap_trans (swap_sbCloses ws fi rest _ _)

theorem swap_sbJuxt (ops : KitFormOps K Kt letters bank Gen) (s : Record) (fB fD : ℕ) :
    s.ContentSwap (s.sbJuxt ops fB fD) fB := by
  unfold Record.sbJuxt
  split
  · exact ⟨_, by
      show (Record.pushExprs _ _).faces.modify fB _ = _
      rw [pushExprs_faces]⟩
  · exact swap_refl s fB

end Record.ContentSwap

theorem modify_zero_content (a : List ℕ × List (List RItem) × ℕ) (l : List (List ℕ × List (List RItem) × ℕ))
    (c : ℕ) : (a :: l).modify 0 (fun f => (f.1, f.2.1, c)) = (a.1, a.2.1, c) :: l := by
  simp

theorem modify_one_content (a b : List ℕ × List (List RItem) × ℕ) (l : List (List ℕ × List (List RItem) × ℕ))
    (c : ℕ) : (a :: b :: l).modify 1 (fun f => (f.1, f.2.1, c)) = a :: (b.1, b.2.1, c) :: l := by
  simp

namespace Record

variable (r : Record) (d : ℕ) (ops : KitFormOps K Kt letters bank Gen)

/-- **The faces of the pipeline of the merged content**: the second face across the bigon, holding the merged
content, then the other faces of the record. -/
theorem sbPipe_faces : (r.sbPipe d ops).faces =
    ((r.sbF₂ d).1, (r.sbF₂ d).2.1, (r.sbPipe d ops).contentOf 0) :: r.sbRestFaces d := by
  set F₁ := r.sbF₁ d
  set F₂ := r.sbF₂ d
  set R := r.sbRestFaces d
  set s₀ := r.sbScratch d
  have h₀ : s₀.faces = F₁ :: F₂ :: R := rfl
  set s₁ := Record.rotItems ops 0 ((r.sbRot₁ d).map r.itemOf) s₀
  obtain ⟨c₁, e₁⟩ := ContentSwap.swap_rotItems ops 0 ((r.sbRot₁ d).map r.itemOf) s₀
  rw [h₀, modify_zero_content] at e₁
  set s₂ := Record.rotItems ops 1 ((r.sbRot₂ d).map r.itemOf) s₁
  obtain ⟨c₂, e₂⟩ := ContentSwap.swap_rotItems ops 1 ((r.sbRot₂ d).map r.itemOf) s₁
  rw [e₁, modify_one_content] at e₂
  set s₃ := sbWrapF ops 0 (r.sbLeftPieces d)
    (r.sbParts d).sLL.1 s₂
  obtain ⟨c₃, e₃⟩ := ContentSwap.swap_sbWrapF ops s₂ 0
    (r.sbLeftPieces d) (r.sbParts d).sLL.1
  rw [e₂, modify_zero_content] at e₃
  set s₄ := sbWrapF ops 1 (r.sbIPieces d) (r.sbParts d).sI.1 s₃
  obtain ⟨c₄, e₄⟩ := ContentSwap.swap_sbWrapF ops s₃ 1 (r.sbIPieces d) (r.sbParts d).sI.1
  rw [e₃, modify_one_content] at e₄
  obtain ⟨c₅, e₅⟩ := ContentSwap.swap_sbJuxt ops s₄ 1 0
  rw [e₄, modify_one_content] at e₅
  set s₅ := (s₄.sbJuxt ops 1 0).dropFace 0
  have h₅ : s₅.faces = (F₂.1, F₂.2.1, c₅) :: R := by
    show (s₄.sbJuxt ops 1 0).faces.eraseIdx 0 = _
    rw [e₅]; rfl
  set s₆ := Record.rotItems ops 0
    ((match (r.sbParts d).sI.1 with | some p => [Item.node p true] | none => []) ++ (r.sbRest₂ d).map r.itemOf) s₅
  obtain ⟨c₆, e₆⟩ := ContentSwap.swap_rotItems ops 0
    ((match (r.sbParts d).sI.1 with | some p => [Item.node p true] | none => []) ++ (r.sbRest₂ d).map r.itemOf) s₅
  rw [h₅, modify_zero_content] at e₆
  obtain ⟨c₇, e₇⟩ := ContentSwap.swap_sbCloses (r.sb d).program 0 (NormStep.stubs (r.sbParts d).steps)
    (r.sbReading₀ d) s₆
  rw [e₆, modify_zero_content] at e₇
  have e : r.sbPipe d ops = Record.sbCloses (r.sb d).program 0 (NormStep.stubs (r.sbParts d).steps)
    (r.sbReading₀ d) s₆ := rfl
  have hc : (r.sbPipe d ops).contentOf 0 = c₇ := by
    simp only [Record.contentOf, e, e₇]; rfl
  rw [hc, e, e₇]

theorem sbOthers_contents : (r.sbOthers d).map (fun f => f.2.2) = (r.sbRestFaces d).map (fun f => f.2.2) := by
  simp only [Record.sbOthers, Record.sbRestFaces, renumberFace, List.map_map, Function.comp_def]

theorem modify_last_content (l : List (List ℕ × List (List RItem) × ℕ)) (a : List ℕ × List (List RItem) × ℕ)
    (c : ℕ) : (l ++ [a]).modify (l ++ [a]).length.pred (fun f => (f.1, f.2.1, c)) = l ++ [(a.1, a.2.1, c)] := by
  apply List.ext_getElem (by simp)
  intro j h₁ h₂
  simp only [List.getElem_modify, List.length_append, List.length_singleton, Nat.pred_eq_sub_one,
    Nat.add_sub_cancel]
  by_cases hj : j < l.length
  · have hne : ¬ (l.length = j) := by omega
    simp only [hne, ↓reduceIte, List.getElem_append_left hj]
  · have : j = l.length := by simp at h₁; omega
    subst this
    simp

/-- **The contents of the faces after the move are those of the pipeline**, in another order. -/
theorem sbF_contents_perm :
    ((r.sbF d ops).faces.map fun f => f.2.2).Perm ((r.sbPipe d ops).faces.map fun f => f.2.2) := by
  rw [sbPipe_faces, List.map_cons, ← sbOthers_contents]
  show (((r.sb d).faces.modify (if r.sbI₁ d = 0 ∨ r.sbI₂ d = 0 then 0 else (r.sb d).faces.length - 1)
    fun f => (f.1, f.2.1, (r.sbPipe d ops).contentOf 0)).map fun f => f.2.2).Perm _
  rw [sb_faces]
  by_cases h : r.sbI₁ d = 0 ∨ r.sbI₂ d = 0
  · simp only [h, ↓reduceIte, modify_zero_content]
    simp only [List.map_cons]
    exact List.Perm.refl _
  · simp only [h, ↓reduceIte]
    have e := modify_last_content (r.sbOthers d) (r.sbMerged d) ((r.sbPipe d ops).contentOf 0)
    rw [Nat.pred_eq_sub_one] at e
    rw [e, List.map_append, List.map_singleton]
    exact List.perm_append_singleton _ _

end Record

end SymPlGH.Paper.Section14Record
