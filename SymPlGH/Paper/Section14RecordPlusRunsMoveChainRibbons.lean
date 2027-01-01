module

public import SymPlGH.Paper.Section14RecordPlusRunsChainWhole
public import SymPlGH.Paper.Section14RecordPlusWords

/-!
# Letter ribbons from chains of occurrences in the diagram of a record

An occurrence letter of a node is the letter of an occurrence of the node (`block_of_wOcc`), and the letters of two
occurrences joined by a chain lie on one run (`link_of_wChain`). So the ribbons of a node follow from its chains
(`ribbons_of_chains`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

theorem block_of_wOcc {r : Record} {q p : ℕ} (hq : q < r.program.length)
    {x : WPos} (hx : Record.WOcc Cat K r q p x) :
    p < Record.itemLen Cat r q ∧
      ∃ B, Record.WBlockAt Cat K r q B ∧ x = Record.wLetter Cat r q B p := by
  cases x with
  | content f x =>
    obtain ⟨hf, hx⟩ := hx
    obtain ⟨hp, B, hB, hEq⟩ := (occLetter_iff _ _ _ _ _).mp hx
    rw [Cat.word_flatAddr _ _ hq] at hp
    exact ⟨hp, .content f B, ⟨hf, hB⟩, congrArg (WPos.content f) hEq⟩
  | side k c i =>
    obtain ⟨hp, hkc, j, hj, ⟨o, b⟩, ho, he⟩ := hx
    exact ⟨hp, .side k c o b, ⟨hkc, j, hj, ho⟩, congrArg (WPos.side k c) he⟩

theorem link_of_wChain {r : Record} {q p : ℕ} (hq : q < r.program.length)
    (hp : p < Record.itemLen Cat r q) {B C : WBlock}
    (h : Record.WChainLinked Cat K r q B C) :
    Record.WLinked Cat K r (Record.wLetter Cat r q B p) (Record.wLetter Cat r q C p) := by
  have hp' : p < ((Cat.plusProgram r.program).word (Cat.flatAddr r.program q)).length := by
    rw [Cat.word_flatAddr _ _ hq]
    exact hp
  induction h with
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih ij => exact Relation.EqvGen.trans _ _ _ ih ij
  | rel B C hs =>
    obtain ⟨hb, _, hs⟩ := hs
    cases B with
    | side k c o b =>
      cases C with
      | content => exact False.elim hs
      | side => exact Relation.EqvGen.rel _ _ (hs p hp)
    | content f u =>
      cases C with
      | side => exact Relation.EqvGen.rel _ _ (hs p hp)
      | content g v =>
        obtain ⟨hfg, hstep⟩ := hs
        subst g
        have hf : f < r.faces.length := hb.1
        have lift : ∀ a b, RunLinked (Cat.plusProgram r.program)
            (Record.nodeTagged Cat K r (Record.faceContent r f)) a b →
            Record.WLinked Cat K r (.content f a) (.content f b) := by
          intro a b hab
          induction hab with
          | rel _ _ h => exact Relation.EqvGen.rel _ _ ⟨rfl, hf, h⟩
          | refl => exact Relation.EqvGen.refl _
          | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
          | trans _ _ _ _ _ ih ij => exact Relation.EqvGen.trans _ _ _ ih ij
        exact lift _ _ (runLinked_of_step _ hstep hp')

/-- **The ribbons of a node follow from its chains.** -/
theorem ribbons_of_chains {r : Record} {q : ℕ} (hq : q < r.program.length)
    (hch : ∀ B C, Record.WBlockAt Cat K r q B → Record.WBlockAt Cat K r q C → Record.WChainLinked Cat K r q B C)
    (p : ℕ) {x y : WPos} (hx : Record.WOcc Cat K r q p x) (hy : Record.WOcc Cat K r q p y) :
    Record.WLinked Cat K r x y := by
  obtain ⟨hp, B, hB, rfl⟩ := block_of_wOcc Cat K hq hx
  obtain ⟨-, C, hC, rfl⟩ := block_of_wOcc Cat K hq hy
  exact link_of_wChain Cat K hq hp (hch B C hB hC)

end SymPlGH.Paper.Section14Record
