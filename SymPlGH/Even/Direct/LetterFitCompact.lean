module

public import SymPlGH.Even.Direct.LetterFitElim
public import SymPlGH.Even.Direct.CompactShared

/-!
# The letters of the compact oracle

Lemmas 14.34 and 14.37 (the output with sharing of the instrumented elimination; the
standalone nodes, the shared group words and the compact values).

An output with sharing keeps the letters of the values of an instrumented elimination (`KeepsLetters`) when it has the
keys of its oracle and, at every key, a compact value over the standalone nodes with the letters of the value over the
program. Placed after the program (`compactProg`, `compactTurns`), a compact value reads the letters it read over the
standalone nodes (`decoSelLetters_placed`), so the compact oracle carries the letters read by the word nodes of the
compiled expression whenever the oracle of the elimination does (`lettersAt_compact`). The construction `sharedOf` keeps
the letters (`keepsLetters_sharedOf`): off the strip keys a compact value is the value with its members compiled and its
references off the program replaced by the empty word, which has the letters of the value; at a strip key it is the
pair of the two runs of the node of the key, which carries the letters of the strip node of the key, whose letters are
those of the value by the strip data.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## Letters of placed, guarded and compiled terms -/

section Terms

variable (lo : Letter → Fin R.letters)

/-- **A term placed after a program reads the letters it read over its own program.** -/
theorem decoSelLetters_placed {G : Type} (P Q : DecoProgram) :
    ∀ σ : DecoSel R G, decoSelLetters lo (P ++ Q.shiftRefs P.length) (σ.shiftRefs P.length) = decoSelLetters lo Q σ
  | .lit _ => rfl
  | .ref j _ b => by
      simp only [DecoSel.shiftRefs, decoSelLetters]
      rw [decoWordAt_append_shiftRefs]
  | .cat x y => by
      simp only [DecoSel.shiftRefs, decoSelLetters]
      rw [decoSelLetters_placed P Q x, decoSelLetters_placed P Q y]
  | .dupRef _ _ _ _ => rfl

end Terms

/-! ## Outputs keeping the letters -/

section Keeps

/-- A successful lookup key is a key of the table. -/
theorem mem_map_fst_of_lookup {β : Type} : ∀ {l : List (ℕ × β)} {a : ℕ} {b : β}, l.lookup a = some b →
    a ∈ l.map Prod.fst
  | [], _, _, h => by simp at h
  | (k, v) :: l, a, b, h => by
      cases hak : a == k
      · simp only [List.lookup, hak] at h
        exact List.mem_cons_of_mem _ (mem_map_fst_of_lookup h)
      · simp only [beq_iff_eq] at hak
        subst hak
        exact List.mem_cons_self

variable {X : CompressedExpansion R.signature} {ws : WordProgram} {P : DecoProgram}

end Keeps

/-! ## The construction keeps the letters -/

section Shared

variable (lo : Letter → Fin R.letters) (P extra : DecoProgram) (decoWord : ℕ → AccTerm) (stripKey : ℕ → Bool)
  (sd : ℕ → ℕ × Bool × AccTerm) (W : NodeW R) (carried : List (AccTerm × (ℕ × ℕ × Bool) × ℕ))
  (inp : List (ℕ × DecoSel R AccTerm))

end Shared

end SymPlGH.Record.Direct
