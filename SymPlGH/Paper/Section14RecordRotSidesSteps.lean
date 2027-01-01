module

public import SymPlGH.Paper.Section14RecordRotSidesFaces

/-!
# Steps of the moves that keep the sides of the maps of the rotations (Section 14.10)

`Record.RotGrow r r'`: the program of `r'` is that of `r` with nodes appended, and `r'` has sides for the maps of its
rotations when `r` has. It is reflexive and transitive. A step that appends program nodes and expressions without
maps of rotations has it (`Record.RotGrow.plain`), and so do the placings of cups (`Record.cupFace_rotGrow`,
`Record.cupsAt_rotGrow`); the rotations of a content have it when the nodes they turn across lie on the program
(`Record.rotFace_rotGrow`, `Record.rotItems_rotGrow`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- **Appending program nodes and expressions without maps of rotations keeps the sides of the maps of the
rotations.** -/
theorem rotSides_extend_plain {r r' : Record} (h : r.RotSides) {more : WordProgram}
    (hp : r'.program = r.program ++ more) {new : List ENode} (he : r'.exprs = r.exprs ++ new)
    (hnew : ∀ e ∈ new, ∀ tR tL j k, e ≠ .rotMap tR tL j k) : r'.RotSides :=
  rotSides_extend h hp he fun _ tR tL j k hi =>
    absurd rfl (hnew _ (List.mem_of_getElem? hi) tR tL j k)

/-- **A step that grows the program and keeps the sides of the maps of the rotations.** -/
def Record.RotGrow (r r' : Record) : Prop :=
  (∃ more, r'.program = r.program ++ more) ∧ (r.RotSides → r'.RotSides)

namespace Record.RotGrow

theorem refl (r : Record) : r.RotGrow r := ⟨⟨[], by simp⟩, id⟩

theorem trans {r r' r'' : Record} (h : r.RotGrow r') (h' : r'.RotGrow r'') : r.RotGrow r'' := by
  obtain ⟨⟨m, hm⟩, f⟩ := h
  obtain ⟨⟨m', hm'⟩, f'⟩ := h'
  exact ⟨⟨m ++ m', by rw [hm', hm, List.append_assoc]⟩, f' ∘ f⟩

theorem length_le {r r' : Record} (h : r.RotGrow r') : r.program.length ≤ r'.program.length := by
  obtain ⟨⟨m, hm⟩, -⟩ := h
  rw [hm, List.length_append]; omega

theorem of_eq {r r' : Record} (hp : r'.program = r.program) (he : r'.exprs = r.exprs) : r.RotGrow r' :=
  ⟨⟨[], by simp [hp]⟩, Record.rotSides_congr hp he⟩

theorem plain {r r' : Record} {more : WordProgram} (hp : r'.program = r.program ++ more) {new : List ENode}
    (he : r'.exprs = r.exprs ++ new) (hnew : ∀ e ∈ new, ∀ tR tL j k, e ≠ .rotMap tR tL j k) : r.RotGrow r' :=
  ⟨⟨more, hp⟩, fun h => rotSides_extend_plain h hp he hnew⟩

end Record.RotGrow

namespace Record

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

theorem pushExprs_rotGrow (r : Record) (es : List ENode) (hes : ∀ e ∈ es, ∀ tR tL j k, e ≠ .rotMap tR tL j k) :
    r.RotGrow (r.pushExprs es) :=
  RotGrow.plain (more := []) (by rw [Record.pushExprs_program, List.append_nil]) (Record.pushExprs_exprs r es) hes

theorem setContent_rotGrow (r : Record) (fi c : ℕ) : r.RotGrow (r.setContent fi c) := RotGrow.of_eq rfl rfl

theorem setForm_rotGrow (r : Record) (c : ℕ) (g : BVForm) : r.RotGrow (r.setForm c g) := RotGrow.of_eq rfl rfl

theorem pushWord_rotGrow (r : Record) (n : WordNode ℕ ℕ) : r.RotGrow (r.pushWord n) :=
  RotGrow.plain (more := [n]) rfl (new := []) (by simp [Record.pushWord]) (by simp)

/-- **A placed cup keeps the sides of the maps of the rotations.** -/
theorem cupFace_rotGrow (r : Record) (P fi pos : ℕ) : r.RotGrow (r.cupFace P fi pos) := by
  unfold Record.cupFace
  split
  · exact RotGrow.refl r
  · exact ((r.pushExprs_rotGrow _ (by simp)).trans (setContent_rotGrow _ _ _)).trans (setForm_rotGrow _ _ _)

theorem cupsAt_rotGrow (P fi : ℕ) : ∀ (ps : List ℕ) (r : Record), r.RotGrow (Record.cupsAt P fi ps r)
  | [], r => RotGrow.refl r
  | pos :: ps, r => (r.cupFace_rotGrow P fi pos).trans (cupsAt_rotGrow P fi ps _)

/-- **A rotation of a content across a node of the program by the length of its string.** -/
theorem rotFace_rotGrow (ops : KitFormOps K Kt letters bank Gen) (hinv : ops.rotInv = true) (r : Record)
    (fi : ℕ) {p k : ℕ} (hpl : p < r.program.length) (hk : (r.program.word p).length = k) :
    r.RotGrow (r.rotFace ops fi p k) :=
  ⟨⟨[], by rw [program_rotFace, List.append_nil]⟩, fun h => rotFace_rotSides ops hinv h fi hpl hk⟩

/-- **A rotation of a content by items whose nodes lie on the program.** -/
theorem rotItems_rotGrow (ops : KitFormOps K Kt letters bank Gen) (hinv : ops.rotInv = true) (fi : ℕ)
    (its : List Item) (r : Record) (hits : ∀ p b, Item.node p b ∈ its → p < r.program.length) :
    r.RotGrow (Record.rotItems ops fi its r) :=
  ⟨Record.rotItems_program ops fi its r, fun h => Record.rotItems_rotSides ops hinv fi its h hits⟩

end Record

end SymPlGH.Paper.Section14Record
