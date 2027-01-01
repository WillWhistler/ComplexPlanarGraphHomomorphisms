module

public import SymPlGH.Even.Direct.RecordDecorated
public import SymPlGH.Even.Direct.RecordCompressed
public import SymPlGH.Even.Direct.Compile.CompileWordCaps

/-!
# The letters of the labels

Lemmas 14.34 and 14.37. The letter of a label is the name of the letter of the first letter node
of a decorated program carrying the label, read forward (`labelNodeLetter`), `(0, false)` at a label no letter node
carries; a label carried by a letter node is carried by a letter node with the name of the letter of the label, in
some orientation (`letter_labelNodeLetter_mem`), and every letter of a word of the program is the letter of a letter
node with its label, read forward or as its dual (`exists_letterNode_of_mem_word`). The default start reader of a label
is its letter (`labelDefault`): the rails are summed letters and their labels carry no start.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section LabelLetters

/-- The name of the letter of a letter node carrying the label `lab`. -/
def nodeLetterAt (lab : ℕ × ℕ) : DecoNode → Option ℕ
  | .letter p => if p.2 = lab then some p.1.1 else none
  | _ => none

/-- **The letter of a label**: the name of the letter of the first letter node of the program carrying the label, read
forward, `(0, false)` at a label no letter node carries (Lemma 14.34, the letters of one label having one sort,
`LabelSorts`). -/
def labelNodeLetter (P : DecoProgram) (lab : ℕ × ℕ) : Letter := ((P.findSome? (nodeLetterAt lab)).getD 0, false)

/-- **A label carried by a letter node is carried by a letter node with the name of the letter of the label**, in some
orientation. -/
theorem letter_labelNodeLetter_mem {P : DecoProgram} {p : Letter × (ℕ × ℕ)} (hp : DecoNode.letter p ∈ P) :
    ∃ o, DecoNode.letter (((labelNodeLetter P p.2).1, o), p.2) ∈ P := by
  have hsome : (P.findSome? (nodeLetterAt p.2)).isSome = true :=
    List.findSome?_isSome_iff.mpr ⟨_, hp, by simp [nodeLetterAt]⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨n, hn, hfn⟩ := List.exists_of_findSome?_eq_some hx
  have hl : (labelNodeLetter P p.2).1 = x := by
    unfold labelNodeLetter
    rw [hx]
    rfl
  rw [hl]
  rcases n with _ | p' | ⟨_, _⟩ | _ | ⟨_, _⟩
  · simp [nodeLetterAt] at hfn
  · dsimp only [nodeLetterAt] at hfn
    split_ifs at hfn with h
    obtain rfl := Option.some.inj hfn
    refine ⟨p'.1.2, ?_⟩
    rw [← h]
    exact hn
  · simp [nodeLetterAt] at hfn
  · simp [nodeLetterAt] at hfn
  · simp [nodeLetterAt] at hfn

/-- A letter node of a program is the word of its address. -/
theorem exists_word_of_letter_mem {P : DecoProgram} {p : Letter × (ℕ × ℕ)} (hp : DecoNode.letter p ∈ P) :
    ∃ k, P.word k = [(p.1, p.2, [])] := by
  obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp hp
  refine ⟨k, ?_⟩
  rw [DecoProgram.word_eq_node, DecoProgram.node, List.getD_eq_getElem _ _ hk, he]
  rfl

/-- **Every letter of a word of a program is the letter of a letter node, read forward or as its dual, with its
label** (the decorations of the path aside). -/
theorem exists_letterNode_of_mem_word (P : DecoProgram) : ∀ (i : ℕ) (t : DecoLetter), t ∈ P.word i →
    ∃ p, DecoNode.letter p ∈ P ∧ (t.1 = p.1 ∨ t.1 = dualLetter p.1) ∧ t.2.1 = p.2 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro t ht
  rw [DecoProgram.word_eq_node] at ht
  rcases hn : P.node i with _ | p | ⟨l, r⟩ | j | ⟨g, j⟩
  · rw [hn] at ht
    simp [DecoNode.read] at ht
  · rw [hn] at ht
    simp only [DecoNode.read, List.mem_singleton] at ht
    subst ht
    refine ⟨p, ?_, Or.inl rfl, rfl⟩
    have hi : i < P.length := by
      by_contra h
      rw [DecoProgram.node, List.getD_eq_default _ _ (by omega)] at hn
      exact DecoNode.noConfusion hn
    rw [DecoProgram.node, List.getD_eq_getElem _ _ hi] at hn
    rw [← hn]
    exact List.getElem_mem hi
  · rw [hn] at ht
    simp only [DecoNode.read, List.mem_append] at ht
    rcases ht with ht | ht
    · split_ifs at ht with hl
      · exact ih l hl t ht
      · simp at ht
    · split_ifs at ht with hr
      · exact ih r hr t ht
      · simp at ht
  · rw [hn] at ht
    simp only [DecoNode.read, List.mem_map, List.mem_reverse] at ht
    obtain ⟨t', ht', rfl⟩ := ht
    split_ifs at ht' with hj
    · obtain ⟨p, hp, h1, h2⟩ := ih j hj t' ht'
      refine ⟨p, hp, ?_, h2⟩
      change dualLetter t'.1 = p.1 ∨ dualLetter t'.1 = dualLetter p.1
      rcases h1 with h1 | h1
      · exact Or.inr (by rw [h1])
      · exact Or.inl (by rw [h1]; simp [dualLetter])
    · simp at ht'
  · rw [hn] at ht
    simp only [DecoNode.read, List.mem_map] at ht
    obtain ⟨t', ht', rfl⟩ := ht
    split_ifs at ht' with hj
    · exact ih j hj t' ht'
    · simp at ht'

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} (X : CompressedExpansion R₀.signature)

/-- **The default start reader of a label** (Lemma 14.37: the rails are summed letters and their labels carry no
start): the letter of the label. -/
def labelDefault (P : DecoProgram) (lab : ℕ × ℕ) : Fin R₀.letters := X.letterOf (labelNodeLetter P lab)

end LabelLetters

end SymPlGH.Record.Direct
