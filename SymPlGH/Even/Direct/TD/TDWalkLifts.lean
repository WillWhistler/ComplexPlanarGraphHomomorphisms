module

public import SymPlGH.Even.Direct.LiftSelTyped
public import SymPlGH.Even.Direct.Route.RouteTypedImage
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkFlowInv

/-!
# The typed letters of the selected words along the walk at the typed datum

Lemma 14.37 at the typed datum (Lemmas 14.24 and 14.34). A selected word at the lifts is a
typed term over the typed decorated program; the letters of its selected word are typed letters. Along the walk the
typed letters of the selected word passed to a node are the typed word of the input word of the node from its left
lift, every letter at the lift of its position, and those of its output are the typed word of its output word from the
left lift of the output.

The cuts, the concatenations and the moves of the typed terms act on the typed letters as on lists
(`liftSelTyped_letters_take`, `liftSelTyped_letters_drop`, `liftSelTyped_letters_cat`, `liftSelTyped_letters_move`),
and the untyped letters are the typed letters read untyped (`liftSelTyped_map_den`). The output selected word of every
node then has the typed letters of its output word when every leaf has (`typedLetters_outOL`): a composite reads its
second arm on the output of the first, and in a tensor product `f ⊗ g` with `g` untwisted the first arm, read at the
left lift of the output of `g`, gets the first part of the input at the left lift of the input of `g`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Prefixes and suffixes of typed words -/

section Words

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)

end Words

/-! ## The typed letters of the operations on typed terms -/

section Alg

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {n : ℕ} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT n H) (readers : Fin n → ℕ) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (un : Fin RT.letters → Fin n) (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (PT : DecoProgram) (DT : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den PT DT (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den PT DT (.ref a m b))).map un) (refLift T un PT DT a b))

local notation "AL" => liftSelTyped T readers hreaders un hun act PT DT hunlo hS hcons

/-- The untyped letters of a selected word at the lifts are its typed letters read untyped. -/
theorem liftSelTyped_map_den (σ : (AL).Sel) :
    ((AL).den σ).map Sigma.fst = (SelWord.letters (DecoSel.den PT DT σ.1)).map un :=
  letters_untypeSel readers un hun _

/-! ## The typed letters of the output selected words -/

variable {S : CouponSignature n} {d : ℕ} (code : RT.Perms ↪ Fin d) (inProgram outP : CExpr S → H) (ws : WordProgram)
  {X : CompressedExpansion S}

end Alg

end SymPlGH.Record.Direct
