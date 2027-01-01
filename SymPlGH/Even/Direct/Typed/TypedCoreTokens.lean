module

public import SymPlGH.Even.Direct.Typed.TypedCoreNodes
public import SymPlGH.Even.Direct.Compile.CompileProgramTokens
public import SymPlGH.Even.Direct.Typed.TypedDecoProgram

/-!
# The tokens of the typed node of a compressed expression

See Section 14. The postfix tokens of the typed node of a compressed expression at a right
lift (`typedCExpr`) are the tokens of the expression, each typed at its own lift (`tokens_typedCExpr`): an occurrence,
a reader, a table coupon and a word node are typed at the right lift of their node, a letter of a selection at its own
left lift, and the other tokens are kept (`typedTok`). The lifts of the tokens propagate from the right lift of the
root (`tokLifts`): a composite keeps the lift for both arms, a tensor product reads its first arm at the right lift
after the output of its second arm, and a selection is read from the left lift of the selected word, each letter at
the lift after the letters before it (`letterLifts`).

The typed node is read over the word program of the typed decorated program: the expansion reads a word program
through its port words (`expandVars_congr`), and erasing the decorations of the typed decorated program gives the words
of the typed word program of the erased program (`word_eraseDecorated_typed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Tokens

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters R R₀.letters H) (lo : Letter → Fin R₀.letters)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (ws : WordProgram) (outP : CExpr R₀.signature → H)

/-- **The lifts of the letters of a word read from a left lift**: every letter at its own left lift, the lift after
the letters before it. -/
def letterLifts : List (Fin R₀.letters) → H → List H
  | [], _ => []
  | a :: w, l => l :: letterLifts w (T.σ a * l)

/-- **The lifts of the tokens of a compressed expression at a right lift**: an occurrence, a reader, a table coupon and
a word node at the right lift, the first token of a selection at the left lift of the selected word and its letters
at their own left lifts from there; a composite keeps the right lift for both arms and its token, and a tensor product
reads its first arm at the right lift after the output of its second arm. -/
def tokLifts : H → CExpr R₀.signature → List H
  | ρ, .select ls => leftLift T.σ ls ρ :: letterLifts T ls (leftLift T.σ ls ρ)
  | ρ, .comp f g => tokLifts ρ f ++ tokLifts ρ g ++ [ρ]
  | ρ, .tensor f g => tokLifts ((outP g)⁻¹ * ρ) f ++ tokLifts ρ g ++ [ρ]
  | ρ, _ => [ρ]

/-- **A token typed at its lift**: an occurrence by its typed coupon, a reader by the typed letter at its left lift, a
table coupon and a word node by the typed ports of their words at the left lifts of the words (a cup at the right
lift), a letter of a selection by the typed letter at the lift (numbers off the coupons and letters read as `0`); the
other tokens are kept. -/
def typedTok (ρ : H) : CToken → CToken
  | (0, k, s, t) => (0, (List.ofFn fun j => (I.coupon ρ j).val).getD k 0, s, t)
  | (1, a, s, t) => (1, (List.ofFn fun j => (T.lo (leftLift T.σ [j] ρ) j).val).getD a 0, s, t)
  | (2, l, s, t) => (2, l, typedPort T lo ws s (leftLift T.σ ((portWordAt ws s).map lo) ρ),
      typedPort T lo ws t (leftLift T.σ ((portWordAt ws t).map lo) ρ))
  | (3, k, w, x) => (3, k, typedPort T lo ws w (leftLift T.σ ((portWordAt ws w).map lo) ρ), x)
  | (4, k, w, x) => (4, k, typedPort T lo ws w ρ, x)
  | (5, k, w, x) => (5, k, typedPort T lo ws w (leftLift T.σ ((portWordAt ws w).map lo) ρ), x)
  | (7, a, s, t) => (7, (List.ofFn fun j => (T.lo ρ j).val).getD a 0, s, t)
  | t => t

omit [Fintype H] in
/-- The lift of a last letter is the permutation of the letters before it applied to the first lift. -/
theorem letterLifts_append_single : ∀ (w : List (Fin R₀.letters)) (a : Fin R₀.letters) (l : H),
    letterLifts T (w ++ [a]) l = letterLifts T w l ++ [wordPerm T.σ w * l]
  | [], _, _ => by simp [letterLifts]
  | b :: w, a, l => by
      simp only [List.cons_append, letterLifts, letterLifts_append_single w a (T.σ b * l), wordPerm_cons, mul_assoc]

end Tokens

/-! ## The word program of the typed decorated program -/

section Words

variable {n : ℕ} {S : CouponSignature n} (X : CompressedExpansion S) {ws ws' : WordProgram}

variable {L : ExactFieldPresentation} {R : RecordDatum L} {H : Type} [Group H] [Fintype H] {T : LiftedLetters R n H}
  {lo : Letter → Fin n} {tl : Letter → H → Letter}

/-- **The erased typed decorated program has the words of the typed program of the erased program** (Lemma 14.34), when
the typed letter of a dual letter at the lift after the letter is the dual of the typed letter: at the empty node `0`
both words are empty, and at the typed copy of a node at a lift both are the typed word of the letters of the node at
the lift. -/
theorem word_eraseDecorated_typed (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) (P : DecoProgram) (a : ℕ) :
    (eraseDecorated (typedDecoProgram T lo tl P)).word a = (typedProgram T lo tl (eraseDecorated P)).word a := by
  rw [← word_eraseDecorated]
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [word_typedDecoProgram_zero, word_typedProgram_zero, List.map_nil]
  · have hN : 0 < Fintype.card H := Fintype.card_pos
    have he : (Fintype.equivFin H (liftOfIdx (H := H) ((a - 1) % Fintype.card H)) : ℕ) =
        (a - 1) % Fintype.card H := by
      unfold liftOfIdx
      rw [dite_eq_left (Nat.mod_lt _ hN)]
      simp
    have hdm := Nat.div_add_mod (a - 1) (Fintype.card H)
    have ha' : typedAddr ((a - 1) / Fintype.card H) (liftOfIdx (H := H) ((a - 1) % Fintype.card H)) = a := by
      unfold typedAddr
      rw [he, Nat.mul_comm]
      omega
    rw [← ha', word_typedDecoProgram, word_typedProgram hmate hdual, map_fst_typedDecoWord hmate hdual,
      word_eraseDecorated]

end Words

end SymPlGH.Record.Direct
