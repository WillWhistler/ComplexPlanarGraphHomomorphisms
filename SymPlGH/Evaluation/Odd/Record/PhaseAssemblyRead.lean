module

public import SymPlGH.Evaluation.Odd.Record.PhaseAssemblyGated
public import SymPlGH.Evaluation.Odd.Record.ReadShape
public import SymPlGH.Evaluation.Odd.Record.ReadPassFixed

/-!
# The entry program on the records with a reader on every letter

See Section 15.

The compiled record carries a reader on every letter (`ReadRecordCompilationProgram`), so the entry
program is asked only on expressions `readAll t ≫ c` (`Bend.ReadRecordShape`). The shaped inputs of
these expressions are those whose tree state is read at every position (`ShapedInput.IsRead`,
`ShapedInput.isRead_of_shape`); at them every position carries a reader slot
(`ShapedInput.IsRead.readSlot`), the selecting reader at every position fixes the tree state
(`ShapedInput.IsRead.readFixed`: `P_U u = u` at every position), and the word of pieces is the piece of
every letter at the slot of its last reader (`ShapedInput.IsRead.treeSel_eq`). The gated tree program,
the identity of the coefficient with the entry and the program of Lemma 15.24 are needed only at these
inputs (`recordReadEntryProgram_of_phase'`, `recordReadEntryExistsV_of_phase'`). On a domain of shaped
inputs they are `TreeEncoding.CorrectReadOn`, `PhaseTreesValidReadOn` and `PhaseTreesGatedReadOn`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open SymPlGH.Evaluation.Odd.Phase (PhysTreeInput PhysTreeValid physTreeInputBits PhysPhaseProgram
  physTreeCoefficient)
open Bend

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **A shaped input read at every position** (for Lemma 15.24): its tree state is a tree state without
grows followed by a reader at every position of its word. -/
def ShapedInput.IsRead (x : ShapedInput R) : Prop :=
  ∃ t₀ : Expr R.signature [] x.word, IsFlatTreeState t₀ ∧ x.tree = readAll t₀

/-- **A shaped input whose expression is read at every letter is read at every position.** -/
theorem ShapedInput.isRead_of_shape (x : ShapedInput R) (h : ReadRecordShape x.expr) : x.IsRead := by
  obtain ⟨w, t, c, he, ht, -⟩ := h
  obtain ⟨word, tree, caps, isTree, isCaps, rootLabel, treeLabels, capLabels⟩ := x
  simp only [ShapedInput.expr, Expr.comp.injEq] at he
  obtain ⟨rfl, h1, -⟩ := he
  exact ⟨t, ht, eq_of_heq h1⟩

namespace ShapedInput.IsRead

/-- **Every position of the tree state of a shaped input read at every position carries a reader
slot** (Section 15). -/
theorem readSlot {x : ShapedInput R} (hx : x.IsRead) (q : ℕ) (hq : q < x.word.length) :
    ∃ i, R.readSlot (treeVertices R.slotAct x.tree x.treeLabels) q = some i ∧
      i < R.readerCount x.word[q] := by
  revert hq
  obtain ⟨word, tree, caps, isTree, isCaps, rootLabel, treeLabels, capLabels⟩ := x
  unfold ShapedInput.IsRead at hx
  dsimp only at hx ⊢
  obtain ⟨t₀, ht₀, he⟩ := hx
  subst he
  intro hq
  exact R.readSlot_readAll ht₀ treeLabels q hq

/-- **The selected word of a shaped input read at every position**: at every position the piece of
its letter at the slot of its last reader. -/
theorem treeSel_eq {x : ShapedInput R} (hx : x.IsRead) {p : ℕ}
    (pieceAt : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin p) :
    ∃ sl : (q : Fin x.word.length) → Fin (R.readerCount x.word[q]),
      (∀ q : Fin x.word.length, R.readSlot (treeVertices R.slotAct x.tree x.treeLabels) q = some (sl q).val) ∧
      treeSel R.slotAct (R.pieceOfTable pieceAt) x.tree x.treeLabels =
        List.ofFn fun q => pieceAt x.word[q] (some (sl q)) := by
  obtain ⟨word, tree, caps, isTree, isCaps, rootLabel, treeLabels, capLabels⟩ := x
  unfold ShapedInput.IsRead at hx
  dsimp only at hx ⊢
  obtain ⟨t₀, ht₀, he⟩ := hx
  subst he
  exact R.treeSel_readAll pieceAt ht₀ treeLabels

end ShapedInput.IsRead

/-! ## The entry program from the gated tree program on read inputs -/

/-- **The coefficient of the two trees is the entry at the read inputs** (Section 15). -/
def TreeEncoding.CorrectRead {P : PhaseRecipe R laws} (E : TreeEncoding P) : Prop :=
  ∀ x : ShapedInput R, x.gate → x.IsRead →
    physTreeCoefficient (F := E.frame) E.T P.conj' E.reading (E.raw x) =
      P.ι (R.recordOf laws x.expr x.labels)

/-- **The tree inputs of gated read shaped inputs are well formed.** -/
def PhaseTreesValidRead {P : PhaseRecipe R laws} (E : TreeEncoding P) : Prop :=
  ∀ x : ShapedInput R, x.gate → x.IsRead → PhysTreeValid (F := E.frame) E.T P.spinors (E.raw x)

/-- **The gated tree program on the records read at every letter** (Lemma 15.24 with its first
step): on the token word of an expression of the shape `ReadRecordShape` and a tuple, it returns
`none` only where the entry vanishes, and otherwise the tree input of a shaped input passing the gate
whose token word and labels are the input. -/
def PhaseTreesGatedRead (P : PhaseRecipe R laws) {d : ℕ} (code : R.Perms ↪ Fin d) (E : TreeEncoding P) :
    Prop :=
  ∃ program : Program (List ExprToken × List (Fin d))
      (Option (PhysTreeInput (F := E.frame) E.T P.spinors.size))
      (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d)))
      (optionBitEncoding (physTreeInputBits (F := E.frame) E.T P.spinors.size)),
    ∀ (e : Expr R.signature [] []), ReadRecordShape e → ∀ z : Fin (Expr.arity e) → Fin d,
      (program.run (e.tokens, List.ofFn z) = none →
        Expr.tupleRecord code (R.recordOf laws e) z = 0) ∧
      (∀ raw, program.run (e.tokens, List.ofFn z) = some raw → ∃ x : ShapedInput R, x.gate ∧
        ∃ z' : Fin (Expr.arity x.expr) → Fin d, (e.tokens, List.ofFn z) = (x.expr.tokens, List.ofFn z') ∧
          Expr.decode code x.expr (List.ofFn z') = some (x.labels, []) ∧ raw = E.raw x)

/-! ### On a domain of shaped inputs -/

/-- **The coefficient of the two trees is the entry at the read inputs of a domain** (for Lemma 15.24). -/
def TreeEncoding.CorrectReadOn {P : PhaseRecipe R laws} (E : TreeEncoding P) (D : ShapedInput R → Prop) : Prop :=
  ∀ x : ShapedInput R, D x → x.gate → x.IsRead →
    physTreeCoefficient (F := E.frame) E.T P.conj' E.reading (E.raw x) =
      P.ι (R.recordOf laws x.expr x.labels)

/-- **The tree inputs of gated read shaped inputs of a domain are well formed.** -/
def PhaseTreesValidReadOn {P : PhaseRecipe R laws} (E : TreeEncoding P) (D : ShapedInput R → Prop) : Prop :=
  ∀ x : ShapedInput R, D x → x.gate → x.IsRead → PhysTreeValid (F := E.frame) E.T P.spinors (E.raw x)

/-- **The gated tree program on the records of a domain read at every letter** (Lemma 15.24 with its
first step): on the token word of an expression of the shape `ReadRecordShape` whose shaped inputs lie in the
domain `D`, and a tuple, it returns `none` only where the entry vanishes, and otherwise the tree input of a
shaped input of the domain passing the gate whose token word and labels are the input. -/
def PhaseTreesGatedReadOn (P : PhaseRecipe R laws) {d : ℕ} (code : R.Perms ↪ Fin d) (E : TreeEncoding P)
    (D : ShapedInput R → Prop) : Prop :=
  ∃ program : Program (List ExprToken × List (Fin d))
      (Option (PhysTreeInput (F := E.frame) E.T P.spinors.size))
      (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d)))
      (optionBitEncoding (physTreeInputBits (F := E.frame) E.T P.spinors.size)),
    ∀ (e : Expr R.signature [] []), ReadRecordShape e → (∀ x : ShapedInput R, x.expr = e → D x) →
      ∀ z : Fin (Expr.arity e) → Fin d,
      (program.run (e.tokens, List.ofFn z) = none →
        Expr.tupleRecord code (R.recordOf laws e) z = 0) ∧
      (∀ raw, program.run (e.tokens, List.ofFn z) = some raw → ∃ x : ShapedInput R, D x ∧ x.gate ∧
        ∃ z' : Fin (Expr.arity x.expr) → Fin d, (e.tokens, List.ofFn z) = (x.expr.tokens, List.ofFn z') ∧
          Expr.decode code x.expr (List.ofFn z') = some (x.labels, []) ∧ raw = E.raw x)

/-- A gated tree program on the flat shape of a domain is one on the records of the domain read at every
letter. -/
theorem PhaseTreesGatedOn.to_read_on {P : PhaseRecipe R laws} {d : ℕ} {code : R.Perms ↪ Fin d}
    {E : TreeEncoding P} {D : ShapedInput R → Prop} (h : PhaseTreesGatedOn P code E D) :
    PhaseTreesGatedReadOn P code E D := by
  obtain ⟨program, hp⟩ := h
  exact ⟨program, fun e he hD z => hp e he.flat hD z⟩

end SymPlGH.Evaluation.Odd.Record
