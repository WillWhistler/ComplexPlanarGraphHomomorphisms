module

public import SymPlGH.Paper.Section14RecordNodesShadedStrings
public import SymPlGH.Paper.Section14RecordRotSidesFaces
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedCovered
public import SymPlGH.Paper.Section14RecordMoveShadedForms

/-!
# The duals written by the operations on contents (Lemma 14.39 (b))

The operations on the contents of the faces write to the program only letters and duals of single nodes
(`ProgAdds`): a rotation by an item read forwards the dual of its node (`Record.rotItems_progAdds`), a cup placed
and rotated past a string the dual of the node of the string (`Record.sbWrapF_progAdds`), a juxtaposition the letters
of its bank wires (`Record.sbJuxt_progAdds`), a closing against the dual of a node that dual
(`Record.sbCloses_progAdds`). So the pipeline of the merged content of the shaded bigon writes only duals of the nodes
of the items it rotates past, of the strings it wraps, and of the crossings it closes (`Record.sbPipe_progAdds`); each
reads its node, backwards and turned (`ProgAdds.nodesFrom`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- **The program `ws'` is `ws` followed by letters and by duals of nodes with the property `S`.** -/
def ProgAdds (ws ws' : WordProgram) (S : ℕ → Prop) : Prop :=
  ∃ W : WordProgram, ws' = ws ++ W ∧ ∀ w ∈ W, (∀ a b, w ≠ .cat a b) ∧ ∀ a, w = .dual a → S a

namespace ProgAdds

variable {ws ws' ws'' : WordProgram} {S S' : ℕ → Prop}

theorem refl (ws : WordProgram) : ProgAdds ws ws S := ⟨[], by simp, by simp⟩

theorem of_eq (h : ws' = ws) : ProgAdds ws ws' S := h ▸ refl ws

theorem trans (h₁ : ProgAdds ws ws' S) (h₂ : ProgAdds ws' ws'' S) : ProgAdds ws ws'' S := by
  obtain ⟨W₁, rfl, h₁⟩ := h₁
  obtain ⟨W₂, rfl, h₂⟩ := h₂
  refine ⟨W₁ ++ W₂, by simp, fun w hw => ?_⟩
  rcases List.mem_append.1 hw with hw | hw
  · exact h₁ w hw
  · exact h₂ w hw

theorem mono (h : ProgAdds ws ws' S) (hS : ∀ a, S a → S' a) : ProgAdds ws ws' S' := by
  obtain ⟨W, rfl, h⟩ := h
  exact ⟨W, rfl, fun w hw => ⟨(h w hw).1, fun a ha => hS a ((h w hw).2 a ha)⟩⟩

theorem dual (ws : WordProgram) (a : ℕ) (ha : S a) : ProgAdds ws (ws ++ [.dual a]) S :=
  ⟨[.dual a], rfl, by simp [ha]⟩

theorem letter (ws : WordProgram) (c : ℕ) (o : Bool) : ProgAdds ws (ws ++ [.letter c o]) S :=
  ⟨[.letter c o], rfl, by simp⟩

theorem isPrefix (h : ProgAdds ws ws' S) : ws <+: ws' := by
  obtain ⟨W, rfl, -⟩ := h
  exact List.prefix_append _ _

/-- **The duals written read their nodes, backwards and turned**: every concatenation and every dual written is a
dual of a node with `S`, and reads a list with `P` when each such node has a reading whose dual has `P`. -/
theorem nodesFrom {F : WordProgram} {N : ℕ} {P : List (ℕ × Bool) → Prop} (h : ProgAdds ws ws' S)
    (hF : ws' <+: F)
    (hS : ∀ a, S a → ∃ La, WReads F N a La ∧ P (wlpDualPairs La)) :
    NodesFrom F N ws.length ws'.length P := by
  obtain ⟨W, rfl, hW⟩ := h
  obtain ⟨m, rfl⟩ := hF
  intro q hq₁ hq₂ hcd
  have hi : q - ws.length < W.length := by simp at hq₂; omega
  have e : (ws ++ W ++ m).getD q .empty = W[q - ws.length] := by
    rw [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_right hq₁,
      List.getElem?_append_left hi]
    simp [List.getElem?_eq_getElem hi]
  have hw := hW _ (List.getElem_mem hi)
  rcases hcd with ⟨a, b, hab⟩ | ⟨a, ha⟩
  · rw [e] at hab; exact absurd hab (hw.1 a b)
  · rw [e] at ha
    obtain ⟨La, hLa, hP⟩ := hS a (hw.2 a ha)
    exact ⟨_, .inr ⟨a, La, by rw [e]; exact ha, hLa, rfl⟩, hP⟩

end ProgAdds

/-! ## The operations on the contents -/

section Ops

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **A rotation by an item** writes at most the dual of its node, or a letter. -/
theorem Record.rotItemFace_progAdds (s : Record) (fi : ℕ) (it : Item) :
    ProgAdds s.program (s.rotItemFace ops fi it).program fun a => ∃ b, it = .node a b := by
  cases it with
  | node p b =>
    cases b
    · simp only [Record.rotItemFace, program_rotFace]
      exact ProgAdds.dual _ p ⟨false, rfl⟩
    · simp only [Record.rotItemFace, program_rotFace]; exact ProgAdds.refl _
  | wire a =>
    simp only [Record.rotItemFace, program_rotFace]
    exact ProgAdds.letter _ _ _

/-- **A rotation by a list of items** writes at most the duals of their nodes, and letters. -/
theorem Record.rotItems_progAdds (fi : ℕ) :
    ∀ (its : List Item) (s : Record),
      ProgAdds s.program (Record.rotItems ops fi its s).program fun a => ∃ b, Item.node a b ∈ its
  | [], s => ProgAdds.refl _
  | it :: its, s => by
    rw [Record.rotItems]
    refine ((Record.rotItemFace_progAdds ops s fi it).mono fun a ⟨b, hb⟩ => ⟨b, by simp [hb]⟩).trans ?_
    exact (Record.rotItems_progAdds fi its _).mono fun a ⟨b, hb⟩ => ⟨b, List.mem_cons_of_mem _ hb⟩

/-- **A cup placed piece by piece and rotated past its string** writes at most the dual of the node of the string. -/
theorem Record.sbWrapF_progAdds (fi : ℕ) (pn : List ℕ) (o : Option ℕ) (s : Record) :
    ProgAdds s.program (Record.sbWrapF ops fi pn o s).program fun a => o = some a := by
  cases o with
  | none => exact ProgAdds.refl _
  | some p =>
    show ProgAdds s.program (Record.rotItems ops fi [.node p false] _).program _
    have h := Record.rotItems_progAdds ops fi [.node p false] (Record.sbCupsP fi s.program pn 0 s)
    rw [Record.sbCupsP_program] at h
    exact h.mono fun a ⟨b, hb⟩ => by simp at hb; rw [hb.1]

/-- **A juxtaposition** writes only letters. -/
theorem Record.sbJuxt_progAdds (s : Record) (fB fD : ℕ) {S : ℕ → Prop} :
    ProgAdds s.program (s.sbJuxt ops fB fD).program S := by
  unfold Record.sbJuxt
  split
  · refine ⟨_, by simp only [Record.pushExprs_program]; rfl, fun w hw => ?_⟩
    simp only [Record.sbWireNodes, List.mem_map] at hw
    obtain ⟨b, -, rfl⟩ := hw
    exact ⟨fun a b h => (by cases h), fun a h => (by cases h)⟩
  · exact ProgAdds.refl _

/-- **A closing** writes at most the dual of the node it closes against. -/
theorem Record.sbClose_progAdds (s : Record) (fi pos p : ℕ) (dual : Bool) :
    ProgAdds s.program (s.sbClose fi pos p dual).program fun a => a = p := by
  cases dual
  · exact ProgAdds.of_eq (sbClose_match_program s fi pos p)
  · have h : (s.sbClose fi pos p true).program = s.program ++ [.dual p] :=
      sbClose_match_program ({ s with program := s.program ++ [.dual p] } : Record) fi pos _
    rw [h]; exact ProgAdds.dual _ p rfl

/-- **The closings of the removed crossings** write at most the duals of their nodes. -/
theorem Record.sbCloses_progAdds (ws : WordProgram) (fi : ℕ) :
    ∀ (st : List (ℕ × ℕ × Bool)) (its : List RItem) (s : Record),
      ProgAdds s.program (Record.sbCloses ws fi st its s).program fun a => ∃ e ∈ st, e.2.1 = a
  | [], _, s => ProgAdds.refl _
  | (key, p, inv) :: rest, its, s => by
    simp only [Record.sbCloses]
    refine ((Record.sbClose_progAdds s fi (sbItemsLen ws (its.takeWhile fun it => decide (it.key ≠ key))) p
      (!inv)).mono fun a ha => ⟨(key, p, inv), by simp, ha.symm⟩).trans ?_
    exact (Record.sbCloses_progAdds ws fi rest _ _).mono fun a ⟨e, he, h⟩ => ⟨e, List.mem_cons_of_mem _ he, h⟩

theorem Record.dropFace_program (s : Record) (fi : ℕ) : (s.dropFace fi).program = s.program := rfl

/-- **The pipeline of the merged content of the shaded bigon** writes only letters and the duals of the nodes of the
items it rotates past, of the strings it wraps, and of the removed crossings it closes. -/
theorem Record.sbPipe_progAdds (r : Record) (d : ℕ) :
    ProgAdds (r.sb d).program (r.sbPipe d ops).program fun a =>
      (∃ it ∈ r.sbRot₁ d, it.node = a) ∨ (∃ it ∈ r.sbRot₂ d, it.node = a) ∨ (r.sbParts d).sLL.1 = some a ∨
        (r.sbParts d).sI.1 = some a ∨ (∃ it ∈ r.sbRest₂ d, it.node = a) ∨
        ∃ e ∈ NormStep.stubs (r.sbParts d).steps, e.2.1 = a := by
  have hit : ∀ (l : List RItem) (a : ℕ) (b : Bool), Item.node a b ∈ l.map r.itemOf → ∃ it ∈ l, it.node = a := by
    intro l a b h
    obtain ⟨it, hit, e⟩ := List.mem_map.1 h
    refine ⟨it, hit, ?_⟩
    unfold Record.itemOf at e
    split at e <;> simp only [Item.node.injEq] at e <;> exact e.1
  set S : ℕ → Prop := fun a =>
      (∃ it ∈ r.sbRot₁ d, it.node = a) ∨ (∃ it ∈ r.sbRot₂ d, it.node = a) ∨ (r.sbParts d).sLL.1 = some a ∨
        (r.sbParts d).sI.1 = some a ∨ (∃ it ∈ r.sbRest₂ d, it.node = a) ∨
        ∃ e ∈ NormStep.stubs (r.sbParts d).steps, e.2.1 = a with hS
  set r₁ := Record.rotItems ops 0 ((r.sbRot₁ d).map r.itemOf) (r.sbScratch d) with hr₁
  set r₂ := Record.rotItems ops 1 ((r.sbRot₂ d).map r.itemOf) r₁ with hr₂
  set r₃ := Record.sbWrapF ops 0 (r.sbLeftPieces d) (r.sbParts d).sLL.1 r₂ with hr₃
  set r₄ := Record.sbWrapF ops 1 (r.sbIPieces d) (r.sbParts d).sI.1 r₃ with hr₄
  set r₅ := (r₄.sbJuxt ops 1 0).dropFace 0 with hr₅
  set its₆ := (match (r.sbParts d).sI.1 with | some p => [Item.node p true] | none => []) ++
    (r.sbRest₂ d).map r.itemOf with hits₆
  set r₆ := Record.rotItems ops 0 its₆ r₅ with hr₆
  have e : r.sbPipe d ops = Record.sbCloses (r.sb d).program 0 (NormStep.stubs (r.sbParts d).steps)
      (r.sbReading₀ d) r₆ := rfl
  rw [e]
  have h₁ : ProgAdds (r.sb d).program r₁.program S :=
    (Record.rotItems_progAdds ops 0 _ (r.sbScratch d)).mono fun a ⟨b, hb⟩ => .inl (hit _ a b hb)
  have h₂ : ProgAdds r₁.program r₂.program S :=
    (Record.rotItems_progAdds ops 1 _ r₁).mono fun a ⟨b, hb⟩ => .inr (.inl (hit _ a b hb))
  have h₃ : ProgAdds r₂.program r₃.program S :=
    (Record.sbWrapF_progAdds ops 0 _ _ r₂).mono fun a ha => .inr (.inr (.inl ha))
  have h₄ : ProgAdds r₃.program r₄.program S :=
    (Record.sbWrapF_progAdds ops 1 _ _ r₃).mono fun a ha => .inr (.inr (.inr (.inl ha)))
  have h₅ : ProgAdds r₄.program r₅.program S := Record.sbJuxt_progAdds ops r₄ 1 0
  have h₆ : ProgAdds r₅.program r₆.program S := by
    refine (Record.rotItems_progAdds ops 0 its₆ r₅).mono ?_
    rintro a ⟨b, hb⟩
    rcases List.mem_append.1 hb with hb | hb
    · cases hs : (r.sbParts d).sI.1 with
      | none => rw [hs] at hb; simp at hb
      | some p => rw [hs] at hb; simp at hb; exact .inr (.inr (.inr (.inl (by rw [hs, hb.1]))))
    · exact .inr (.inr (.inr (.inr (.inl (hit _ a b hb)))))
  have h₇ : ProgAdds r₆.program (Record.sbCloses (r.sb d).program 0 (NormStep.stubs (r.sbParts d).steps)
      (r.sbReading₀ d) r₆).program S :=
    (Record.sbCloses_progAdds _ 0 _ _ r₆).mono fun a ha => .inr (.inr (.inr (.inr (.inr ha))))
  exact h₁.trans (h₂.trans (h₃.trans (h₄.trans (h₅.trans (h₆.trans h₇)))))

/-- **The program of the shaded bigon with its forms** is that of the shaded bigon followed by the duals of the
pipeline. -/
theorem Record.sbF_progAdds (r : Record) (d : ℕ) :
    ProgAdds (r.sb d).program (r.sbF d ops).program fun a =>
      (∃ it ∈ r.sbRot₁ d, it.node = a) ∨ (∃ it ∈ r.sbRot₂ d, it.node = a) ∨ (r.sbParts d).sLL.1 = some a ∨
        (r.sbParts d).sI.1 = some a ∨ (∃ it ∈ r.sbRest₂ d, it.node = a) ∨
        ∃ e ∈ NormStep.stubs (r.sbParts d).steps, e.2.1 = a :=
  Record.sbPipe_progAdds ops r d

end Ops

end SymPlGH.Paper.Section14Record
