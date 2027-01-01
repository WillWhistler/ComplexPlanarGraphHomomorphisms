module

public import SymPlGH.Even.Direct.Elim.ElimTurnsLetters
public import SymPlGH.Even.Direct.TD.TDKeyPairs

/-!
# The letters of a value with members at the lifts at their data

Lemma 14.37 (the position of a letter is the slot image of its start variable under the product of the decorations on
its path from the root of the piece, a decoration composing last), read at the typed datum
(Lemmas 13.25, 13.27 and 14.37: a member is a pair of a slot permutation and a lift, acting on the
global slots as its list).

A value whose members are pairs of `G ⋊ H` is read at the lifts of its letters, piece by piece: every reference at the
lift of its first letter, every explicit letter at its own lift, the second part of a concatenation at the lifts after
the letters of the first; that is, the typed term of the value read through the slot permutations of its members
(`typedSelL`), the twist of a member entering through the typing of the port of its reference at the product of the
lift and the twist (`TypedSelLM`). Every selected letter of a reference is then the letter at the value of its member
times its decorations, and every explicit letter is its own datum (`den_typedSelL_slotAtD_pair`, along `selDataLM`,
from `selOf_typesPort_pair`). A value with members indexed by the group words reads the same data at the values of its
members (`selDataL_map_slotDatumAt`, `typedSelL_iff_typedSelLM`), so the values of two oracles read at the same lifts
are compared through their data.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Members

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {loT : Letter → Fin RT.letters} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (st : ℕ × ℕ → H × Fin R₀.letters) (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (P : DecoProgram)

/-- **A value with members at the lifts is typed at the lifts of its letters** Lemma 14.37: every reference
has the port of its node typed by the product of the lift of its first letter and the twist of its member, the second
part of a concatenation at the lifts after the letters of the first. -/
def TypedSelLM : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H) → List H → Prop
  | .lit _, _ => True
  | .ref j x b, ls => TypesPort T lo st (fun h => (pv h).right) P (j, b) (ls.headD 1 * x.right)
  | .cat x y, ls => TypedSelLM x ls ∧ TypedSelLM y (ls.drop (decoSelLetters lo P x).length)
  | .dupRef _ _ _ _, _ => True

variable (tl) (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)

omit [Fintype H] in
/-- **A value with members indexed by the group words is typed exactly when the value of its member values is.** -/
theorem typedSelL_iff_typedSelLM :
    ∀ (σ : DecoSel R₀ ℕ) (ls : List H),
      TypedSelL T lo st (fun h => (pv h).right) P σ ls ↔ TypedSelLM hτ st pv P (lo := lo) (σ.map pv) ls
  | .lit _, _ => Iff.rfl
  | .ref _ _ _, _ => Iff.rfl
  | .cat x y, ls => by
      simp only [TypedSelL, DecoSel.map, TypedSelLM, decoSelLetters_map, typedSelL_iff_typedSelLM x ls,
        typedSelL_iff_typedSelLM y]
  | .dupRef _ _ _ _, _ => Iff.rfl

end Members

end SymPlGH.Record.Direct
