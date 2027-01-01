module

public import SymPlGH.Even.Direct.Cut.CutTranslateLetters
public import SymPlGH.Even.Direct.FnBases
public import SymPlGH.Even.Direct.Cut.CutFinal
/-!
# The letters of the decorated words are letter nodes

Lemma 14.23 (the decorated word program; a letter at the entrance carries its
start variable, a turn takes the genuine dual, a join concatenates).

The expansion of a decorated word program is made of its letter nodes: concatenations join words, duals flip the
orientations and decorations add decorations, so every letter of an expansion carries the name and the label of a
letter node of the program (`named_mem_word`, `named_mem_decoWordAt`). So the letter at an end of the cut graph is the
default letter of name `0` at the label `(0, 0)`, or carries the name and label of a letter node of the decorated
program of the state (`endLetter_named`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-- **A decorated letter named by a letter node of a program**: some letter node carries its name and its label. -/
def NamedIn (P : DecoProgram) (d : DecoLetter) : Prop := ∃ o, DecoNode.letter ((d.1.1, o), d.2.1) ∈ P

/-- The words read from a program of named nodes consist of named letters. -/
theorem named_wordsFrom (P : DecoProgram) : ∀ (ps : DecoProgram) (acc : List DecoWord), (∀ n ∈ ps, n ∈ P) →
    (∀ w ∈ acc, ∀ d ∈ w, NamedIn P d) → ∀ w ∈ DecoProgram.wordsFrom acc ps, ∀ d ∈ w, NamedIn P d
  | [], acc, _, h => h
  | n :: rest, acc, hps, h => by
      refine named_wordsFrom P rest _ (fun m hm => hps m (List.mem_cons_of_mem _ hm)) ?_
      have hget : ∀ i, ∀ d ∈ acc.getD i [], NamedIn P d := fun i d hd => by
        rw [List.getD_eq_getElem?_getD] at hd
        cases hi : acc[i]? with
        | none => rw [hi] at hd; simp at hd
        | some w => rw [hi, Option.getD_some] at hd; exact h w (List.mem_of_getElem? hi) d hd
      intro w hw d hd
      rcases List.mem_append.mp hw with hw | hw
      · exact h w hw d hd
      · simp only [List.mem_singleton] at hw
        subst hw
        have hn := hps n List.mem_cons_self
        cases n with
        | empty => simp [DecoNode.read] at hd
        | letter p =>
            simp only [DecoNode.read, List.mem_singleton] at hd
            subst hd
            exact ⟨p.1.2, hn⟩
        | cat l r =>
            simp only [DecoNode.read, List.mem_append] at hd
            rcases hd with hd | hd
            · exact hget l d hd
            · exact hget r d hd
        | dual i =>
            simp only [DecoNode.read, List.mem_map, List.mem_reverse] at hd
            obtain ⟨d', hd', rfl⟩ := hd
            exact hget i d' hd'
        | deco g i =>
            simp only [DecoNode.read, List.mem_map] at hd
            obtain ⟨d', hd', rfl⟩ := hd
            exact hget i d' hd'

/-- **Every letter of an expansion carries the name and the label of a letter node of the program.** -/
theorem named_mem_word (P : DecoProgram) (i : ℕ) {d : DecoLetter} (hd : d ∈ P.word i) : NamedIn P d := by
  unfold DecoProgram.word at hd
  rw [List.getD_eq_getElem?_getD] at hd
  cases hi : (DecoProgram.wordsFrom [] P)[i]? with
  | none => rw [hi] at hd; simp at hd
  | some w =>
      rw [hi, Option.getD_some] at hd
      exact named_wordsFrom P P [] (fun n hn => hn) (fun w hw => by simp at hw) w (List.mem_of_getElem? hi) d hd

namespace CutGraph

end CutGraph

end SymPlGH.Record.Direct
