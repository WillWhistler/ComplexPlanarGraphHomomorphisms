module

public import SymPlGH.Paper.Section14RecordRunSizeParts
public import SymPlGH.Paper.Section14RecordMoveScalarsGrow
public import SymPlGH.Paper.Section14RecordProgramOpsM2TokensCoreMain
public import SymPlGH.Paper.Section14RecordProgramRotItems

/-!
# The numbers written by the steps on the contents of faces (proof of Lemma 14.23)

A step on a record that appends nodes to its program and to its expressions and writes no more forms grows the record
(`Grows L P`): the new nodes of its expressions satisfy `P` once the program of the result has at most `L` nodes. Such
steps compose (`Grows.trans`). For the bounds of Lemma 14.23 the new nodes have their free numbers at most `X` and
their detached trees at most `A` nodes (`ENode.SizeOK`); the rotations, the cups, the juxtapositions and the closings
grow the records so, when `X` bounds the wires and the scalars of the kit, `2^L` times the letters at which they act
(`rotFace_grows`, `cupFace_grows`, `sbJuxt_grows`, `sbClose_grows`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- **A node of the expressions within the bounds of Lemma 14.23**: its free numbers at most `X`, its detached tree
of at most `A` nodes. -/
def ENode.SizeOK (X A : ℕ) (e : ENode) : Prop := e.FreeLe X ∧ ∀ t w, e = .detached t w → t.nodes ≤ A

/-- **The step from `s` to `s'` grows the record**: it appends to the program and to the expressions, writes no more
forms, and the new nodes of the expressions satisfy `P` once the program of `s'` has at most `L` nodes. -/
def Grows (L : ℕ) (P : ENode → Prop) (s s' : Record) : Prop :=
  (∃ m, s'.program = s.program ++ m) ∧ s'.forms.length ≤ s.forms.length ∧
    ∃ l, s'.exprs = s.exprs ++ l ∧ (s'.program.length ≤ L → ∀ e ∈ l, P e)

namespace Grows

variable {L : ℕ} {P : ENode → Prop} {s₁ s₂ s₃ : Record}

theorem refl (L : ℕ) (P : ENode → Prop) (s : Record) : Grows L P s s :=
  ⟨⟨[], by simp⟩, le_rfl, [], by simp, fun _ e he => by simp at he⟩

theorem trans (h₁ : Grows L P s₁ s₂) (h₂ : Grows L P s₂ s₃) : Grows L P s₁ s₃ := by
  obtain ⟨⟨m₁, p₁⟩, f₁, l₁, e₁, q₁⟩ := h₁
  obtain ⟨⟨m₂, p₂⟩, f₂, l₂, e₂, q₂⟩ := h₂
  refine ⟨⟨m₁ ++ m₂, by rw [p₂, p₁, List.append_assoc]⟩, f₂.trans f₁, l₁ ++ l₂, by rw [e₂, e₁, List.append_assoc],
    fun hL e he => ?_⟩
  have hL₂ : s₂.program.length ≤ L := by
    have := congrArg List.length p₂
    simp only [List.length_append] at this
    omega
  rcases List.mem_append.1 he with he | he
  · exact q₁ hL₂ e he
  · exact q₂ hL e he

/-- The last step first. -/
theorem back (h₂ : Grows L P s₂ s₃) (h₁ : Grows L P s₁ s₂) : Grows L P s₁ s₃ := h₁.trans h₂

theorem program_length_le (h : Grows L P s₁ s₂) : s₁.program.length ≤ s₂.program.length := by
  obtain ⟨⟨m, p⟩, -⟩ := h
  rw [p, List.length_append]; omega

/-- A step that keeps the program, the expressions and the number of forms. -/
theorem of_eq (hp : s₂.program = s₁.program) (he : s₂.exprs = s₁.exprs)
    (hf : s₂.forms.length ≤ s₁.forms.length) : Grows L P s₁ s₂ :=
  ⟨⟨[], by simp [hp]⟩, hf, [], by simp [he], fun _ e h => by simp at h⟩

/-- Nodes appended to the program. -/
theorem push_program (s : Record) (m : WordProgram) : Grows L P s { s with program := s.program ++ m } :=
  ⟨⟨m, rfl⟩, le_rfl, [], by simp, fun _ e h => by simp at h⟩

/-- Nodes appended to the expressions. -/
theorem pushExprs (s : Record) {l : List ENode} (h : s.program.length ≤ L → ∀ e ∈ l, P e) :
    Grows L P s (s.pushExprs l) := by
  refine ⟨⟨[], by simp [Record.pushExprs_program]⟩, by simp [Record.pushExprs_eq], l, by rw [Record.pushExprs_eq],
    fun hL => h (by rwa [Record.pushExprs_program] at hL)⟩

theorem congr_right (hp : s₃.program = s₂.program) (he : s₃.exprs = s₂.exprs)
    (hf : s₃.forms.length ≤ s₂.forms.length) (g : Grows L P s₁ s₂) : Grows L P s₁ s₃ :=
  g.trans (of_eq hp he hf)

theorem congr_left (hp : s₂.program = s₁.program) (he : s₂.exprs = s₁.exprs)
    (hf : s₂.forms.length ≤ s₁.forms.length) (g : Grows L P s₂ s₃) : Grows L P s₁ s₃ :=
  (of_eq hp he hf).trans g

theorem mono {Q : ENode → Prop} (g : Grows L P s₁ s₂) (h : ∀ e, P e → Q e) : Grows L Q s₁ s₂ := by
  obtain ⟨p, f, l, e, q⟩ := g
  exact ⟨p, f, l, e, fun hL x hx => h x (q hL x hx)⟩

end Grows

theorem setForm_forms_length (r : Record) (c : ℕ) (g : BVForm) : (r.setForm c g).forms.length = r.forms.length := by
  simp [Record.setForm]

/-! ## Rotations -/

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) {X A L : ℕ}

theorem rotateNodes_sizeOK (hW : ∀ s Q b, ops.rotWire s Q b ≤ X) (hR : ∀ R L Q, ops.rotConst R L Q ≤ X)
    (r : Record) (fm : BVForm) (p k : ℕ) (hk : k ≤ X) : ∀ e ∈ rotateNodes ops r fm p k, e.SizeOK X A := by
  have side : ∀ (s : Bool) (o : Option ℕ), (rotSideNode ops s (r.program.word p) p o).SizeOK X A := by
    intro s o
    cases o with
    | none => exact ⟨trivial, fun t w h => by simp [rotSideNode] at h⟩
    | some b => exact ⟨by simp [rotSideNode, ENode.FreeLe, hW], fun t w h => by simp [rotSideNode] at h⟩
  intro e he
  simp only [rotateNodes, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact side _ _
  · exact side _ _
  · exact ⟨hk, fun t w h => by simp at h⟩
  · exact ⟨hR _ _ _, fun t w h => by simp at h⟩
  · exact ⟨hk, fun t w h => by simp at h⟩

theorem rotFace_grows (hW : ∀ s Q b, ops.rotWire s Q b ≤ X) (hR : ∀ R L Q, ops.rotConst R L Q ≤ X) (r : Record)
    (fi p k : ℕ) (hk : r.program.length ≤ L → k ≤ X) : Grows L (ENode.SizeOK X A) r (r.rotFace ops fi p k) := by
  unfold Record.rotFace
  split
  · exact Grows.refl L _ r
  · next fm _ =>
      exact Grows.trans (s₂ := r.pushExprs (rotateNodes ops r fm p k))
        (Grows.pushExprs r fun hL => rotateNodes_sizeOK ops hW hR r _ p k (hk hL))
        (Grows.of_eq rfl rfl (by simp [Record.setForm, Record.setContent]))

theorem rotItemFace_grows (hW : ∀ s Q b, ops.rotWire s Q b ≤ X) (hR : ∀ R L Q, ops.rotConst R L Q ≤ X)
    (hX : 2 ^ L ≤ X) (r : Record) (fi : ℕ) (it : Item) :
    Grows L (ENode.SizeOK X A) r (r.rotItemFace ops fi it) := by
  have hw : ∀ q, r.program.length ≤ L → (r.program.word q).length ≤ X := fun q hL =>
    (word_length_le_pow _ _).trans ((Nat.pow_le_pow_right (by norm_num) hL).trans hX)
  rcases it with ⟨p, _ | _⟩ | a
  · exact (Grows.push_program r [.dual p]).trans (rotFace_grows ops hW hR _ fi _ _ fun hL =>
      hw p (le_trans (by simp) hL))
  · exact rotFace_grows ops hW hR r fi p _ (hw p)
  · exact (Grows.push_program r [.letter a.1 (!a.2)]).trans (rotFace_grows ops hW hR _ fi _ _ fun _ =>
      le_trans (Nat.one_le_two_pow) hX)

theorem rotItems_grows (hW : ∀ s Q b, ops.rotWire s Q b ≤ X) (hR : ∀ R L Q, ops.rotConst R L Q ≤ X)
    (hX : 2 ^ L ≤ X) (fi : ℕ) : ∀ (its : List Item) (r : Record),
      Grows L (ENode.SizeOK X A) r (Record.rotItems ops fi its r)
  | [], r => Grows.refl L _ r
  | it :: its, r => (rotItemFace_grows ops hW hR hX r fi it).trans (rotItems_grows hW hR hX fi its _)

end SymPlGH.Paper.Section14Record
