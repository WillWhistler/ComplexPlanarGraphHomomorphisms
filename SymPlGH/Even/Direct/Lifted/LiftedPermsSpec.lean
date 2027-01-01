module

public import SymPlGH.Even.Direct.Lifted.LiftedRootTerm
public import SymPlGH.Even.Direct.WordCaps
public import SymPlGH.Even.Direct.StrandAgree

/-!
# The permutations of the words of a node compose

Section 14, read at the lifts of Lemma 14.34.

When the permutations of the two sides of every expression are those of its input and output letters, a word followed
by its dual has permutation `1` under the mate law (`wordPerm_word_dualWord`), so cups and caps have the same
permutation on their two sides; with tables of the same permutation on their two sides and composites typed by
letters, the permutations of the words of a node compose (`permsL_of_letters`, the condition `PermsL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {H : Type} [Group H] (σ : Fin R₀.letters → H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **A word followed by its dual has permutation `1`** under the mate law. -/
theorem wordPerm_word_dualWord (hmate : ∀ x : Letter, σ (X.letterOf (x.1, !x.2)) = (σ (X.letterOf x))⁻¹) :
    ∀ w : Word, wordPerm σ ((w ++ WordNode.dualWord w).map X.letterOf) = 1
  | [] => by simp [WordNode.dualWord]
  | x :: w => by
      have ih := wordPerm_word_dualWord hmate w
      rw [List.map_append, wordPerm_append] at ih
      rw [dualWord_cons, List.cons_append, List.map_cons, wordPerm_cons, List.map_append, List.map_append,
        wordPerm_append, wordPerm_append, mul_assoc (wordPerm σ _) (wordPerm σ (List.map X.letterOf
          (WordNode.dualWord w))), ih, mul_one]
      simp [hmate]

/-- **The tables of a node have the same permutation on their two sides.** -/
def TablesPermL : CExpr R₀.signature → Prop
  | .comp f g => TablesPermL f ∧ TablesPermL g
  | .tensor f g => TablesPermL f ∧ TablesPermL g
  | .table _ s t => wordPerm σ ((portWordAt ws s).map X.letterOf) = wordPerm σ ((portWordAt ws t).map X.letterOf)
  | _ => True

/-- **The permutations of the words of a node compose** (Lemma 14.34) when they are those of its letters, under the
mate law, with tables of the same permutation on their two sides and composites typed by letters. -/
theorem permsL_of_letters (inProgram outP : CExpr R₀.signature → H)
    (hin : ∀ c, inProgram c = wordPerm σ (inLettersC X ws c)) (hout : ∀ c, outP c = wordPerm σ (outLettersC X ws c))
    (hmate : ∀ x : Letter, σ (X.letterOf (x.1, !x.2)) = (σ (X.letterOf x))⁻¹) :
    ∀ c : CExpr R₀.signature, TablesPermL σ X ws c → LetTyped X ws c → PermsL inProgram outP c
  | .occ _, _, _ => trivial
  | .comp f g, ⟨tf, tg⟩, ⟨lf, lg, hfg⟩ =>
      ⟨permsL_of_letters inProgram outP hin hout hmate f tf lf, permsL_of_letters inProgram outP hin hout hmate g tg lg,
        by rw [hin, hin]; rfl, by rw [hout, hout]; rfl, by rw [hin, hout, hfg]⟩
  | .tensor f g, ⟨tf, tg⟩, ⟨lf, lg⟩ =>
      ⟨permsL_of_letters inProgram outP hin hout hmate f tf lf, permsL_of_letters inProgram outP hin hout hmate g tg lg,
        by rw [hin, hin, hin]; simp only [inLettersC, wordPerm_append],
        by rw [hout, hout, hout]; simp only [outLettersC, wordPerm_append]⟩
  | .read _, _, _ => by show inProgram _ = outP _; rw [hin, hout]; rfl
  | .select _, _, _ => by show inProgram _ = outP _; rw [hin, hout]; rfl
  | .identity _, _, _ => by show inProgram _ = outP _; rw [hin, hout]; rfl
  | .table _ _ _, ht, _ => by show inProgram _ = outP _; rw [hin, hout]; exact ht
  | .cup q, _, _ => by
      show inProgram _ = outP _
      rw [hin, hout]
      simp only [inLettersC, outLettersC]
      rw [wordPerm_word_dualWord σ X hmate]
      rfl
  | .cap q, _, _ => by
      show inProgram _ = outP _
      rw [hin, hout]
      simp only [inLettersC, outLettersC]
      have h := wordPerm_word_dualWord σ X hmate (WordNode.dualWord (portWordAt ws q))
      rw [dualWord_dualWord] at h
      rw [h]
      rfl

end SymPlGH.Record.Direct
