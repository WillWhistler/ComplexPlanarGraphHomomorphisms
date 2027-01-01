module

public import SymPlGH.Paper.Section14CompositePorts
public import SymPlGH.Paper.Section14RecordPlusCloseNode
public import SymPlGH.Paper.Section14RecordMoveM2InvExprs

/-!
# The sources of the nodes with discs, read in a final record (Section 14.10, Lemma 14.43, 'A port is bounded')

The source of a node of the expressions is a string of items (`Record.exprLegs`). A node whose source is a string of
at most four displacement wires (`WireSrc`) has a bounded port, and so has every node with a disc when every node is
of that kind or is **loose**: a transport, an identity, a tensor product or a juxtaposition with a loose factor, or a
placed cup, a closing, a fixed scalar or a bending of a loose node (`Record.Loose`), none of which has a disc (`Record.Loose.disc_none`). So `Record.SourcesBounded` holds when every node of a well-typed record
is of one of the two kinds (`Record.sourcesBounded_of_srcOK`).

The nodes are checked in a final record `R` that extends the record in which they were written
(`Record.Through`): a record of the run reaches the end of the construction by appending nodes to its expressions
and to its program, and every estimate on a node is read in that final record (`Record.Through.step`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

/-! ## Estimates read in a final record -/

/-- **An estimate holds through the extensions** of a record: at every node of the record, read in every record that
extends it. -/
def Record.Through (Q : Record → ℕ → Prop) (r : Record) : Prop :=
  ∀ R, r.Extends R → ∀ j, j < r.exprs.length → Q R j

theorem extends_refl (r : Record) : r.Extends r := ⟨⟨[], by simp⟩, ⟨[], by simp⟩⟩

theorem extends_trans {r r' r'' : Record} (h : r.Extends r') (h' : r'.Extends r'') : r.Extends r'' := by
  obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := h
  obtain ⟨⟨m', hm'⟩, ⟨n', hn'⟩⟩ := h'
  exact ⟨⟨m ++ m', by rw [hm', hm, List.append_assoc]⟩, ⟨n ++ n', by rw [hn', hn, List.append_assoc]⟩⟩

theorem lt_of_getElem?_some {α : Type} {l : List α} {j : ℕ} {x : α} (h : l[j]? = some x) : j < l.length :=
  (List.getElem?_eq_some_iff.mp h).1

theorem getElem_of_getElem?_some {α : Type} {l : List α} {j : ℕ} {x : α} (h : l[j]? = some x) :
    l[j]'(lt_of_getElem?_some h) = x :=
  (List.getElem?_eq_some_iff.mp h).2

theorem Record.Through.step {Q : Record → ℕ → Prop} {r s : Record} (hr : Record.Through Q r) (h : r.Extends s)
    (new : ∀ R, s.Extends R → ∀ j, r.exprs.length ≤ j → j < s.exprs.length → Q R j) : Record.Through Q s := by
  intro R hR j hj
  by_cases e : j < r.exprs.length
  · exact hr R (extends_trans h hR) j e
  · exact new R hR j (Nat.le_of_not_lt e) hj

theorem Record.Through.self {Q : Record → ℕ → Prop} {r : Record} (h : Record.Through Q r) :
    ∀ j, j < r.exprs.length → Q r j :=
  h r (extends_refl r)

theorem extends_getElem? {r R : Record} (h : r.Extends R) {j : ℕ} (hj : j < r.exprs.length) :
    R.exprs[j]? = r.exprs[j]? := by
  obtain ⟨new, hn⟩ := h.exprs
  rw [hn, List.getElem?_append_left hj]

theorem extends_word {r R : Record} (h : r.Extends R) {p : ℕ} (hp : p < r.program.length) :
    R.program.word p = r.program.word p := by
  obtain ⟨more, hm⟩ := h.program; rw [hm]; exact WordProgram.word_append _ _ hp

/-! ## Sources of displacement wires -/

/-- **A source of at most `n` displacement wires**: the word of the items has at most `n` letters, each a
displacement wire of the kit. -/
def WireSrc (K : RecordKit) (ws : WordProgram) (n : ℕ) (S : List Item) : Prop :=
  (itemsWord ws S).length ≤ n ∧ ∀ a ∈ itemsWord ws S, ∃ w, a = K.wire w

theorem wireSrc_nil (K : RecordKit) (ws : WordProgram) (n : ℕ) : WireSrc K ws n [] := by
  simp [WireSrc, itemsWord]

theorem WireSrc.mono {K : RecordKit} {ws : WordProgram} {n m : ℕ} {S : List Item} (h : WireSrc K ws n S)
    (hnm : n ≤ m) : WireSrc K ws m S := ⟨h.1.trans hnm, h.2⟩

theorem WireSrc.append {K : RecordKit} {ws : WordProgram} {n m : ℕ} {S S' : List Item} (h : WireSrc K ws n S)
    (h' : WireSrc K ws m S') : WireSrc K ws (n + m) (S ++ S') := by
  refine ⟨?_, fun a ha => ?_⟩
  · have h1 := h.1; have h2 := h'.1
    simp only [itemsWord, List.flatMap_append, List.length_append] at h1 h2 ⊢; omega
  · simp only [itemsWord, List.flatMap_append, List.mem_append] at ha
    exact ha.elim (h.2 a) (h'.2 a)

theorem WireSrc.of_append_right {K : RecordKit} {ws : WordProgram} {n : ℕ} {S S' : List Item}
    (h : WireSrc K ws n (S ++ S')) : WireSrc K ws n S' := by
  refine ⟨?_, fun a ha => h.2 a ?_⟩
  · have := h.1; simp only [itemsWord, List.flatMap_append, List.length_append] at this ⊢; omega
  · simp only [itemsWord, List.flatMap_append, List.mem_append]; exact Or.inr ha

theorem WireSrc.of_append_left {K : RecordKit} {ws : WordProgram} {n : ℕ} {S S' : List Item}
    (h : WireSrc K ws n (S ++ S')) : WireSrc K ws n S := by
  refine ⟨?_, fun a ha => h.2 a ?_⟩
  · have := h.1; simp only [itemsWord, List.flatMap_append, List.length_append] at this ⊢; omega
  · simp only [itemsWord, List.flatMap_append, List.mem_append]; exact Or.inl ha

/-- A source is a string of displacement wires when its word is. -/
theorem wireSrc_of_word {K : RecordKit} {ws : WordProgram} {n : ℕ} {S : List Item} {w : List ℕ}
    (h : itemsWord ws S = w.map K.wire) (hn : w.length ≤ n) : WireSrc K ws n S := by
  refine ⟨by rw [h, List.length_map]; exact hn, fun a ha => ?_⟩
  rw [h, List.mem_map] at ha
  obtain ⟨b, -, rfl⟩ := ha
  exact ⟨b, rfl⟩

theorem WireSrc.congr_word {K : RecordKit} {ws ws' : WordProgram} {n : ℕ} {S : List Item}
    (h : WireSrc K ws n S) (e : itemsWord ws' S = itemsWord ws S) : WireSrc K ws' n S := by
  rw [WireSrc, e]; exact h

/-! ## Loose nodes -/

/-- **A loose node**: a transport, an identity, a tensor product or a juxtaposition with a loose factor, or a placed
cup, a closing, a fixed scalar or a bending of a loose node. A loose node has no disc. -/
inductive Record.Loose (r : Record) : ℕ → Prop
  | transport {j p w : ℕ} {inv : Bool} : r.exprs[j]? = some (.transport p w inv) → Record.Loose r j
  | ident {j p : ℕ} : r.exprs[j]? = some (.ident p) → Record.Loose r j
  | left {j a b : ℕ} : r.exprs[j]? = some (.mtensor a b) → Record.Loose r a → Record.Loose r j
  | right {j a b : ℕ} : r.exprs[j]? = some (.mtensor a b) → Record.Loose r b → Record.Loose r j
  | juxtLeft {j a b : ℕ} : r.exprs[j]? = some (.juxt a b) → Record.Loose r a → Record.Loose r j
  | juxtRight {j a b : ℕ} : r.exprs[j]? = some (.juxt a b) → Record.Loose r b → Record.Loose r j
  | placeCup {j p a i : ℕ} : r.exprs[j]? = some (.placeCup p a i) → Record.Loose r a → Record.Loose r j
  | close {j a i p : ℕ} : r.exprs[j]? = some (.close a i p) → Record.Loose r a → Record.Loose r j
  | scalar {j c a : ℕ} : r.exprs[j]? = some (.scalar c a) → Record.Loose r a → Record.Loose r j
  | bend {j a k : ℕ} : r.exprs[j]? = some (.bend a k) → Record.Loose r a → Record.Loose r j

theorem Record.Loose.extend {r R : Record} (h : r.Extends R) {j : ℕ} (hl : Record.Loose r j) : Record.Loose R j := by
  induction hl with
  | transport e => exact .transport (by rw [← e]; exact extends_getElem? h (lt_of_getElem?_some e))
  | ident e => exact .ident (by rw [← e]; exact extends_getElem? h (lt_of_getElem?_some e))
  | left e _ ih => exact .left (by rw [← e]; exact extends_getElem? h (lt_of_getElem?_some e)) ih
  | right e _ ih => exact .right (by rw [← e]; exact extends_getElem? h (lt_of_getElem?_some e)) ih
  | juxtLeft e _ ih => exact .juxtLeft (by rw [← e]; exact extends_getElem? h (lt_of_getElem?_some e)) ih
  | juxtRight e _ ih => exact .juxtRight (by rw [← e]; exact extends_getElem? h (lt_of_getElem?_some e)) ih
  | placeCup e _ ih => exact .placeCup (by rw [← e]; exact extends_getElem? h (lt_of_getElem?_some e)) ih
  | close e _ ih => exact .close (by rw [← e]; exact extends_getElem? h (lt_of_getElem?_some e)) ih
  | scalar e _ ih => exact .scalar (by rw [← e]; exact extends_getElem? h (lt_of_getElem?_some e)) ih
  | bend e _ ih => exact .bend (by rw [← e]; exact extends_getElem? h (lt_of_getElem?_some e)) ih

/-- **A node is checked**: it is loose, or its source is a string of at most four displacement wires. -/
def Record.SrcOK (K : RecordKit) (r : Record) (j : ℕ) : Prop :=
  Record.Loose r j ∨ ∀ S T, r.exprLegs K j = some (S, T) → WireSrc K r.program 4 S

section Discs

variable {P : PlusData} (Cat : PlusCatalogue P) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit)

/-- **A loose node has no disc.** -/
theorem Record.Loose.disc_none {r : Record} {j : ℕ} (hl : Record.Loose r j) :
    (Record.partsAt Cat leg K r j).disc = none := by
  induction hl with
  | @transport j p w inv e =>
      have hj : j < r.exprs.length := lt_of_getElem?_some e
      rw [partsAt_eq Cat leg K r j hj, getElem_of_getElem?_some e]
      rfl
  | @ident j p e =>
      have hj : j < r.exprs.length := lt_of_getElem?_some e
      rw [partsAt_eq Cat leg K r j hj, getElem_of_getElem?_some e]
      rfl
  | @left j a b e _ ih =>
      have hj : j < r.exprs.length := lt_of_getElem?_some e
      rw [partsAt_eq Cat leg K r j hj, getElem_of_getElem?_some e]
      simp only [nodeParts]
      split_ifs <;> simp [ih]
  | @right j a b e _ ih =>
      have hj : j < r.exprs.length := lt_of_getElem?_some e
      rw [partsAt_eq Cat leg K r j hj, getElem_of_getElem?_some e]
      simp only [nodeParts]
      split_ifs <;> simp [ih]
  | @juxtLeft j a b e _ ih =>
      have hj : j < r.exprs.length := lt_of_getElem?_some e
      rw [partsAt_eq Cat leg K r j hj, getElem_of_getElem?_some e]
      simp only [nodeParts]
      split_ifs <;> simp [ih]
  | @juxtRight j a b e _ ih =>
      have hj : j < r.exprs.length := lt_of_getElem?_some e
      rw [partsAt_eq Cat leg K r j hj, getElem_of_getElem?_some e]
      simp only [nodeParts]
      split_ifs <;> simp [ih]
  | @placeCup j p a i e _ ih =>
      have hj : j < r.exprs.length := lt_of_getElem?_some e
      rw [partsAt_eq Cat leg K r j hj, getElem_of_getElem?_some e]
      simp only [nodeParts]
      split
      · split_ifs <;> simp [ih]
      · rfl
  | @close j a i p e _ ih =>
      have hj : j < r.exprs.length := lt_of_getElem?_some e
      rw [partsAt_eq Cat leg K r j hj, getElem_of_getElem?_some e]
      simp only [nodeParts]
      split
      · next da cd h1 h2 => split_ifs at h1 <;> simp [ih] at h1
      · rfl
  | @scalar j c a e _ ih =>
      have hj : j < r.exprs.length := lt_of_getElem?_some e
      rw [partsAt_eq Cat leg K r j hj, getElem_of_getElem?_some e]
      simp only [nodeParts]
      split_ifs <;> simp [ih]
  | @bend j a k e _ ih =>
      have hj : j < r.exprs.length := lt_of_getElem?_some e
      rw [partsAt_eq Cat leg K r j hj, getElem_of_getElem?_some e]
      simp only [nodeParts]
      split
      · next da cd h1 h2 => split_ifs at h1 <;> simp [ih] at h1
      · rfl

/-- **A port of displacement wires is bounded.** -/
theorem portWires_of_wireSrc {ws : WordProgram} {S : List Item} (hS : WireSrc K ws 4 S)
    (hin : ∀ it ∈ S, it.InProgram ws) : PortWires Cat K (discLetters Cat ws S) := by
  have e : discLetters Cat ws S = ((itemsWord ws S).map Cat.wl).flatten := by
    unfold discLetters PlusCatalogue.pws
    rw [PlusCatalogue.portWords_ports S hin, PlusCatalogue.flatW]
    induction itemsWord ws S <;> simp_all
  classical
  refine ⟨(itemsWord ws S).map Cat.wl, e, fun q hq => ?_, ?_, ?_⟩
  · rw [List.mem_map] at hq
    obtain ⟨a, ha, rfl⟩ := hq
    obtain ⟨w, rfl⟩ := hS.2 a ha
    exact Or.inr ⟨w, rfl⟩
  · exact List.countP_le_length.trans (by rw [List.length_map]; exact hS.1)
  · exact List.countP_le_length.trans (by rw [List.length_map]; exact hS.1)

/-- **The sources of the nodes with discs are bounded ports** when every node is checked and the items lie in the
program. -/
theorem Record.sourcesBounded_of_srcOK {r : Record} (hok : ∀ j, j < r.exprs.length → Record.SrcOK K r j)
    (hin : ∀ j S T, r.exprLegs K j = some (S, T) → ∀ it ∈ S, it.InProgram r.program) :
    Record.SourcesBounded Cat leg K r := by
  intro j S T hL hd
  obtain ⟨Δ, hΔ⟩ := Option.isSome_iff_exists.mp hd
  have hj := Record.lt_of_partsAt_disc Cat leg K r hΔ
  rcases hok j hj with hl | hw
  · rw [hl.disc_none Cat leg K] at hΔ; cases hΔ
  · exact portWires_of_wireSrc Cat K (hw S T hL) (hin j S T hL)

end Discs

end SymPlGH.Paper.Section14Composite
