module

public import SymPlGH.Even.Direct.Lifted.LiftedPermsSpec
public import SymPlGH.Even.Direct.Elim.ElimCoupon

/-!
# The permutations of the words of a node with untwisted leaves compose

Lemma 14.34. When the permutations of the two sides of every expression are those of its
input and output letters, an expression whose letters compose (`LetTyped`) and whose word nodes and readers are
untwisted (`LeavesUntwisted`, `d_f = 1`) has composing permutations of words (`permsL_of_untwisted`). The reads of the
strand starts keep both, so the expression of a node with its reads has composing permutations when its expression
has them and outputs the word of its row (`permsL_withReads`); in particular a coupon node reading an occurrence
(`permsL_withReads_occExpr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  {inProgram outP : CExpr R₀.signature → H}

/-- **The permutations of the words of an expression compose** when its letters compose and its leaves other than the
occurrences are untwisted. -/
theorem permsL_of_untwisted (hin : ∀ c, inProgram c = wordPerm T.σ (inLettersC X ws c))
    (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c)) :
    ∀ c : CExpr R₀.signature, LetTyped X ws c → LeavesUntwisted T X ws c → PermsL inProgram outP c
  | .occ _, _, _ => trivial
  | .comp f g, ⟨lf, lg, hfg⟩, ⟨uf, ug⟩ =>
      ⟨permsL_of_untwisted hin hout f lf uf, permsL_of_untwisted hin hout g lg ug,
        by rw [hin, hin]; rfl, by rw [hout, hout]; rfl, by rw [hin, hout, hfg]⟩
  | .tensor f g, ⟨lf, lg⟩, ⟨uf, ug⟩ =>
      ⟨permsL_of_untwisted hin hout f lf uf, permsL_of_untwisted hin hout g lg ug,
        by rw [hin, hin, hin]; simp only [inLettersC, wordPerm_append],
        by rw [hout, hout, hout]; simp only [outLettersC, wordPerm_append]⟩
  | .read _, _, hu => by show inProgram _ = outP _; rw [hin, hout]; exact hu.symm
  | .select _, _, hu => by show inProgram _ = outP _; rw [hin, hout]; exact hu.symm
  | .table _ _ _, _, hu => by show inProgram _ = outP _; rw [hin, hout]; exact hu.symm
  | .identity _, _, hu => by show inProgram _ = outP _; rw [hin, hout]; exact hu.symm
  | .cup _, _, hu => by show inProgram _ = outP _; rw [hin, hout]; exact hu.symm
  | .cap _, _, hu => by show inProgram _ = outP _; rw [hin, hout]; exact hu.symm

variable (e0 : ℕ) (addr : ℕ → ℕ) (letter : ℕ × Bool → Fin R₀.letters) (endOf : ℕ → Bool) (row : List (ℕ × Bool))

/-- **The permutations of the words of a node with its reads compose** when they compose by its letters and untwisted
leaves, the node outputs the word of its row and the reads cut the words of their ports. -/
theorem permsL_withReads (hin : ∀ c, inProgram c = wordPerm T.σ (inLettersC X ws c))
    (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c)) (he0 : portWordAt ws (e0, false) = [])
    (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr R₀.signature)
    (hpieces : ∀ st ∈ pieces, readPort endOf st ∈ row → ReadCut X ws addr letter endOf st)
    (hc : outLettersC X ws c = (rowWord ws addr row).map X.letterOf) (hlet : LetTyped X ws c)
    (hu : LeavesUntwisted T X ws c) :
    PermsL inProgram outP (withReads letter endOf e0 addr row pieces c) :=
  permsL_of_untwisted T X ws hin hout _ (letTyped_withReads X ws letter endOf e0 addr row he0 pieces c hpieces hc hlet)
    (leavesUntwisted_withReads T X ws e0 addr letter endOf row pieces c hu)

/-- **The permutations of the words of a coupon node with its reads compose** when the output of its occurrence is
the word of its row. -/
theorem permsL_withReads_occExpr (hin : ∀ c, inProgram c = wordPerm T.σ (inLettersC X ws c))
    (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c)) (he0 : portWordAt ws (e0, false) = [])
    (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (k : Fin R₀.signature.coupons)
    (hpieces : ∀ st ∈ pieces, readPort endOf st ∈ row → ReadCut X ws addr letter endOf st)
    (hk : R₀.signature.output k = (rowWord ws addr row).map X.letterOf) :
    PermsL inProgram outP (withReads letter endOf e0 addr row pieces (occExpr k)) :=
  permsL_withReads T X ws e0 addr letter endOf row hin hout he0 pieces _ hpieces
    (by simp [occExpr, outLettersC, hk]) (by simp [occExpr, LetTyped, outLettersC, inLettersC])
    (leavesUntwisted_occExpr T X ws k)

end SymPlGH.Record.Direct
