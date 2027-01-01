module

public import SymPlGH.Even.Direct.DecoWordLetters
public import SymPlGH.Even.Direct.CompactShared
/-!
# The letters of the words of the nodes of the compact program

Lemma 14.23 (the standalone nodes of the positions with sharing placed after the program).

A node of the program keeps its word in the compact program; so when every letter node of the program carries the
name and the label of a letter node of a program `Q`, so does every letter of the word of a node of the program in the
compact program (`named_word_compactProg_prefix`, from `named_mem_word`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}

/-- **The letters of the word of a node of the program in the compact program** carry the names and labels of letter
nodes of `Q`, when every letter node of the program does. -/
theorem named_word_compactProg_prefix (S : SharedPositions R) (P Q : DecoProgram)
    (hP : ∀ t : Letter × (ℕ × ℕ), DecoNode.letter t ∈ P → ∃ o, DecoNode.letter ((t.1.1, o), t.2) ∈ Q)
    {i : ℕ} (hi : i < P.length) : ∀ d ∈ (compactProg S P).word i, NamedIn Q d := by
  intro d hd
  unfold compactProg at hd
  rw [DecoProgram.word_append _ _ hi] at hd
  obtain ⟨o, ho⟩ := named_mem_word P i hd
  exact hP _ ho

end SymPlGH.Record.Direct
