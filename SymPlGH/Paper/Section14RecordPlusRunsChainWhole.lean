module

public import SymPlGH.Paper.Section14RecordPlusRunsChain
public import SymPlGH.Paper.Section14RecordPlusRunsClosed

/-!
# The ribbons as chains on the diagram of a record (Lemma 14.40, (R3), after every operation)

On the diagram of a record (`Section14RecordPlusRunsWhole`) an **occurrence** of a node `q` of the program
(`WBlock`) is an occurrence in a port of a leaf of the content of a face, or an occurrence of the string of `q` in the
string of the node of an item of a tree (a side of a crossing, the string of a readout leaf). A **step**
(`Record.WStep`) joins two occurrences letter by letter by one piece of the diagram: a step of a chain inside the
content of one face (`ChainStep`: the two sides of a crossing, or a band at one composite); the target of the content
of a face and one item of its reading; the near and the far side of one crossing of a tree; a bend of a readout leaf.

`Record.WRibbonsChain`: any two occurrences of a node that is not a shared leaf are joined by a chain of steps. At a
closed record it is `Record.RibbonsChain` (`wRibbonsChain_closed`). `wRibbonsChain_of_maps`: an operation keeps the
chains of the old nodes when it maps the occurrences of the new record to occurrences of the old one, each step into a
chain, and back, every occurrence chained to the image of its image.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

/-- **An occurrence of a node in the diagram**: in the content of the face `f`, or in the string of the node of the
item with key `κ`, side code `c`, at the offset `off`, read reversed when `rev`. -/
inductive WBlock
  | content (f : ℕ) (B : OccBlock)
  | side (key code off : ℕ) (rev : Bool)
  deriving DecidableEq

/-- **The letter `p` of an occurrence of the node `q` in the diagram.** -/
def Record.wLetter (r : Record) (q : ℕ) : WBlock → ℕ → WPos
  | .content f B, p => .content f (blockLetter (Cat.plusProgram r.program) (Cat.flatAddr r.program q) B p)
  | .side κ c off rev, p => .side κ c (if rev then off + Record.itemLen Cat r q - 1 - p else off + p)

/-- **An occurrence of the node `q` in the diagram.** -/
def Record.WBlockAt (r : Record) (q : ℕ) : WBlock → Prop
  | .content f B => f < r.faces.length ∧
      OccAt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r f)) (Cat.flatAddr r.program q) B
  | .side κ c off rev =>
      ((∃ p', (κ, p') ∈ Record.crossingItems r ∧ c < 2) ∨ (∃ p' d, (κ, p', d) ∈ Record.readoutItems r ∧ c = 2)) ∧
      ∃ p', ((κ, p') ∈ Record.crossingItems r ∨ ∃ d, (κ, p', d) ∈ Record.readoutItems r) ∧
        (off, rev) ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
          (Cat.flatAddr r.program p', Record.sideDual r κ c)

/-- **A step of a chain of occurrences of `q` in the diagram**: a step inside the content of one face; or, letter by
letter, the target of the content of a face and one item of its reading, the two sides of one crossing of a tree, or
a bend of one readout leaf. -/
def Record.WStep (r : Record) (q : ℕ) : WBlock → WBlock → Prop
  | .content f B, .content f' B' => f = f' ∧
      ChainStep (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r f)) (Cat.flatAddr r.program q)
        B B'
  | .content f B, .side κ c off rev => ∀ p < Record.itemLen Cat r q,
      Record.WJoin Cat K r (Record.wLetter Cat r q (.content f B) p) (Record.wLetter Cat r q (.side κ c off rev) p)
  | .side κ c off rev, .side κ' c' off' rev' => ∀ p < Record.itemLen Cat r q,
      Record.WJoin Cat K r (Record.wLetter Cat r q (.side κ c off rev) p) (Record.wLetter Cat r q (.side κ' c' off' rev') p)
  | _, _ => False

/-- **Two occurrences of `q` joined by a chain of steps in the diagram.** -/
def Record.WChainLinked (r : Record) (q : ℕ) : WBlock → WBlock → Prop :=
  Relation.EqvGen fun B B' => Record.WBlockAt Cat K r q B ∧ Record.WBlockAt Cat K r q B' ∧ Record.WStep Cat K r q B B'

/-- **The ribbons as chains on the diagram** (Lemma 14.40, (R3), as printed, after every operation): any two
occurrences of a node of the program that is not a shared leaf are joined by a chain of steps. -/
def Record.WRibbonsChain (r : Record) : Prop :=
  ∀ q < r.program.length, ¬ Record.SharedLeaf K r q → (∃ p x, Record.WOcc Cat K r q p x) → ∀ B B', Record.WBlockAt Cat K r q B → Record.WBlockAt Cat K r q B' →
    Record.WChainLinked Cat K r q B B'

/-! ## At a closed record -/

section Closed

variable {Cat K} {r : Record} {root : ℕ} (hc : r.IsClosed root)
include hc

/-- The occurrence of `D⁺` of an occurrence of the diagram of a closed record. -/
def wBlockProj : WBlock → OccBlock
  | .content _ B => B
  | .side _ _ _ _ => ⟨0, 0, 0, false⟩

theorem wBlockAt_closed {q : ℕ} {B : WBlock} (h : Record.WBlockAt Cat K r q B) :
    B = .content 0 (wBlockProj B) ∧
      OccAt (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 (Cat.flatAddr r.program q) (wBlockProj B) := by
  cases B with
  | content f B =>
      obtain ⟨hf, ho⟩ := h
      have h0 : f = 0 := by rw [closed_faces_length hc] at hf; omega
      subst h0
      rw [closed_content hc 0 hf] at ho
      exact ⟨rfl, ho⟩
  | side κ c off rev =>
      obtain ⟨⟨p', hp, -⟩ | ⟨p', d, hp, -⟩, -⟩ := h
      · rw [closed_crossingItems hc] at hp; simp at hp
      · rw [closed_readoutItems hc] at hp; simp at hp

theorem wBlockAt_of_closed {q : ℕ} {B : OccBlock}
    (h : OccAt (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 (Cat.flatAddr r.program q) B) :
    Record.WBlockAt Cat K r q (.content 0 B) :=
  ⟨by rw [closed_faces_length hc]; omega, by rw [closed_content hc 0 (by rw [closed_faces_length hc]; omega)]; exact h⟩

theorem wChainLinked_closed {q : ℕ} {B B' : WBlock} (h : Record.WChainLinked Cat K r q B B') :
    ChainLinked (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2 (Cat.flatAddr r.program q)
      (wBlockProj B) (wBlockProj B') := by
  induction h with
  | rel B B' h =>
      obtain ⟨hB, hB', hs⟩ := h
      obtain ⟨e1, o1⟩ := wBlockAt_closed hc hB
      obtain ⟨e2, o2⟩ := wBlockAt_closed hc hB'
      rw [e1, e2] at hs
      obtain ⟨-, hs⟩ := hs
      rw [closed_content hc 0 (by rw [closed_faces_length hc]; omega)] at hs
      exact Relation.EqvGen.rel _ _ ⟨o1, o2, hs⟩
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- **At a closed record the chains of the diagram are the chains of `D⁺`.** -/
theorem wRibbonsChain_closed (h : Record.WRibbonsChain Cat K r) : Record.RibbonsChain Cat K r := by
  intro q hq hsh hL B B' hB hB'
  exact wChainLinked_closed hc (h q hq hsh
    ⟨0, _, wOcc_closed hc ((occLetter_iff _ _ _ _ _).mpr ⟨hL, B, hB, rfl⟩)⟩ _ _
    (wBlockAt_of_closed hc hB) (wBlockAt_of_closed hc hB'))

end Closed

/-! ## An operation -/

/-- **The chains of two diagrams from the local change** (for one node `q`): given a map `back` of the occurrences of
`q` in `r'` to occurrences in `r` that takes every step of `r'` into a chain of `r`, and a map `fwd` back that takes
every step of `r` into a chain of `r'`, every occurrence of `r'` chained to the image of its image, two occurrences of
`r'` whose images are chained in `r` are chained in `r'`. -/
theorem wChainLinked_of_maps {r r' : Record} {q : ℕ} (back fwd : WBlock → WBlock)
    (hf : ∀ B B', Record.WBlockAt Cat K r q B → Record.WBlockAt Cat K r q B' → Record.WStep Cat K r q B B' →
      Record.WChainLinked Cat K r' q (fwd B) (fwd B'))
    (hbf : ∀ B, Record.WBlockAt Cat K r' q B → Record.WChainLinked Cat K r' q B (fwd (back B)))
    {B₁ B₂ : WBlock} (h₁ : Record.WBlockAt Cat K r' q B₁) (h₂ : Record.WBlockAt Cat K r' q B₂)
    (h : Record.WChainLinked Cat K r q (back B₁) (back B₂)) : Record.WChainLinked Cat K r' q B₁ B₂ := by
  have hgen : ∀ A A', Record.WChainLinked Cat K r q A A' →
      Record.WChainLinked Cat K r' q (fwd A) (fwd A') := by
    intro A A' hA
    induction hA with
    | rel A A' hs => exact hf A A' hs.1 hs.2.1 hs.2.2
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  exact Relation.EqvGen.trans _ _ _ (hbf B₁ h₁)
    (Relation.EqvGen.trans _ _ _ (hgen _ _ h) (Relation.EqvGen.symm _ _ (hbf B₂ h₂)))


end SymPlGH.Paper.Section14Record
