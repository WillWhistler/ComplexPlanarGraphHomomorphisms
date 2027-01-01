module

public import SymPlGH.Even.Direct.RecordDecorated
public import SymPlGH.Even.Direct.RecordCompressed

/-!
# The sort of a label of a decorated word program

Lemma 14.34: every letter of a decorated word
program carries the start variable of its strand,
and a word ribbon is one line strand, so the letters of one label have one sort. `labelSort X P` reads the
sort of a label off the first letter of `P` carrying it (the letter `(0, false)` for a label no letter
carries); `LabelSorts X P` says that every letter of `P` has the sort of its label, which holds exactly
when letters of equal labels have equal sorts (`labelSorts_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- The letters of a decorated word program, in the order of the addresses. -/
def DecoProgram.letters (P : DecoProgram) : DecoWord := (List.range P.length).flatMap P.word

/-- A letter of a program is a letter of one of its words. -/
theorem DecoProgram.mem_letters {P : DecoProgram} {t : DecoLetter} : t ∈ P.letters ↔ ∃ i, t ∈ P.word i := by
  constructor
  · intro h
    obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp h
    exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    by_cases hl : i < P.length
    · exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hl, hi⟩
    · rw [DecoProgram.word_of_length_le P (Nat.le_of_not_lt hl)] at hi
      simp at hi

/-- **The sort of a label**: the sort of the first letter of the program carrying the label (Lemma 14.34). -/
def labelSort (X : CompressedExpansion R.signature) (P : DecoProgram) (lab : ℕ × ℕ) : R.sorts :=
  R.letterSort (X.letterOf (((P.letters.find? fun t => t.2.1 = lab).map Prod.fst).getD (0, false)))

/-- **Every letter of the program has the sort of its label** (Lemma 14.34). -/
def LabelSorts (X : CompressedExpansion R.signature) (P : DecoProgram) : Prop :=
  ∀ i, ∀ t ∈ P.word i, R.letterSort (X.letterOf t.1) = labelSort X P t.2.1

/-- **Every letter has the sort of its label exactly when letters of equal labels have equal sorts.** -/
theorem labelSorts_iff (X : CompressedExpansion R.signature) (P : DecoProgram) :
    LabelSorts X P ↔ ∀ i t, t ∈ P.word i → ∀ i' t', t' ∈ P.word i' → t.2.1 = t'.2.1 →
      R.letterSort (X.letterOf t.1) = R.letterSort (X.letterOf t'.1) := by
  constructor
  · intro h i t ht i' t' ht' e
    rw [h i t ht, h i' t' ht', e]
  · intro h i t ht
    have hmem : t ∈ P.letters := DecoProgram.mem_letters.mpr ⟨i, ht⟩
    obtain ⟨t₀, hf⟩ : ∃ t₀, P.letters.find? (fun s => s.2.1 = t.2.1) = some t₀ := by
      cases hc : P.letters.find? (fun s => s.2.1 = t.2.1) with
      | none =>
        have := List.find?_eq_none.mp hc t hmem
        simp at this
      | some t₀ => exact ⟨t₀, rfl⟩
    have hl : t₀.2.1 = t.2.1 := by simpa using List.find?_some hf
    obtain ⟨i₀, h₀⟩ := DecoProgram.mem_letters.mp (List.mem_of_find?_eq_some hf)
    unfold labelSort
    rw [hf]
    exact h i t ht i₀ t₀ h₀ hl.symm

end SymPlGH.Record.Direct
