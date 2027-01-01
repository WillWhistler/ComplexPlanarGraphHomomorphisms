module

public import SymPlGH.Even.Direct.Elim.ElimFrameTyping
public import SymPlGH.Even.Direct.TD.TDCarriedTyping
public import SymPlGH.Even.Direct.Elim.ElimTyping

/-!
# The runs of the typed datum typed at the twists of the frames

Lemmas 14.24 and 14.37 (a member is a pair of a slot permutation and a lift), on the elimination
of Lemma 14.34.

At the typed datum the lift after a word is the permutation of the word times the lift (`after_rdTD`), so the running
lift of a run is the lift after the segments before it (`runLift_rdTD`). At admissible values every leaf has twist one
and every frame its twist, so the twist of a member is the member read at the leaves at twist one and the frames at
their twists (`right_eval_adm`). The runs of a state typed from the lifts of their ports at the leaves at twist one
(`PortsTypedAt`) are therefore the runs of the two ports of a cap state typed at the typed datum
(`stmtCapRunsTyped_of_portsTyped`) and the segments of the ports of a node typed at the typed datum
(`stmtRowSegsTyped_of_portsTyped`), for a renaming of the ports keeping their segments and the lifts of their ports.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section TD

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (P : DecoProgram) (κ : ℕ → H) (st : ℕ × ℕ → H × Fin R₀.letters)

/-- **The lift after a word at the typed datum** is the permutation of the word times the lift. -/
theorem after_rdTD (w : List (Fin R₀.letters)) (l : H) :
    (rdTD T lo tl loT hτ pv D₀ untyped hcount P κ).after l w = wordPerm T.σ w * l := by
  induction w generalizing l with
  | nil => exact (one_mul l).symm
  | cons a w ih => exact (ih (T.σ a * l)).trans (by rw [wordPerm_cons, mul_assoc])

end TD

end SymPlGH.Record.Direct
