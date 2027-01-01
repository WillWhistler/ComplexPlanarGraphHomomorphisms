module

public import SymPlGH.Even.Direct.TD.TDKappa
public import SymPlGH.Even.Direct.Route.RouteTypedOracle

/-!
# Members in the semidirect product read at the typed copies

Lemmas 14.34 and 14.37, read in the labelled frame of Lemmas 14.24, 14.34 and 14.37. At
the lifts a member is a pair `(g, t)` of `G ⋊ H`, acting on the global slots as `α_g A_t` (`listHom`), and the pairs
compose in the semidirect product. A reference with such a member, read at the lift of its first letter, reads the
typed copy of its port at that lift with the slot permutation `g` (`memberRef`); the twist `t` enters through the typing
of the port at the product of the lift and `t` (`TypedSelL`), under which every letter reads, as a global slot, the
image of the start of its label under the list of the member times its decorations (`selOf_typesPort_pair`). The
reference reads the typed decorated word of its port (`den_memberRef`) with the typed letters of the port at the lift
(`letters_den_memberRef`), and a label without twist moves what it reads (`den_memberRef_label`). A term with such
members is read reference by reference at the running lift (`denM`), as the typed term of the term read through the slot
permutations of its members.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Read

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (P : DecoProgram)
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} {act : H → RT.Perms → RT.Perms}
  (hact : ∀ t g, τ t * RT.slotSigma g = RT.slotSigma (act t g) * τ t) (hmul : ∀ t u, τ (t * u) = τ t * τ u)

/-- **A reference with a member at the lifts, read at a lift** (Lemmas 14.24, 14.34 and 14.37): the reference to the
typed copy of the port `(i, b)` at the lift `l` of its first letter, with the slot permutation of the member. -/
def memberRef (i : ℕ) (b : Bool) (l : H) (x : RT.Perms ⋊[actHom hact hmul] H) : DecoSel RT RT.Perms :=
  .ref (typedDecoPort T lo P (i, b) l).1 x.left (typedDecoPort T lo P (i, b) l).2

/-- **A reference with a member at the lifts reads the typed decorated word of its port** at the lift, every letter
with the slot permutation of the member; at a key typed by the product of the lift and the twist of the member each
letter reads, as a global slot, the image of the start of its label under the list of the member times its decorations
(`selOf_typesPort_pair`). -/
theorem den_memberRef (D : DecoReading RT) (i : ℕ) (b : Bool) (l : H) (x : RT.Perms ⋊[actHom hact hmul] H) :
    DecoSel.den (typedDecoProgram T lo tl P) D (memberRef T lo P hact hmul i b l x) =
      (typedDecoPortWord T lo tl P i b l).map (D.selOf x.left) := by
  rw [memberRef, DecoSel.den_ref, decoWordAt_typedDecoProgram]

end Read

end SymPlGH.Record.Direct
