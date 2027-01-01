module

public import SymPlGH.Even.Direct.Route.RouteEnvParts

/-!
# The starts of the reading of the start marks at dual letters

Lemma 14.34, the diagonal rule after Lemma 14.36.

The reading of the start marks at a tuple reads one start at a letter and at a letter of its sort
(`marksReading_start_dualAt`), when the start slot where a label does not decode is the slot `0`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (startSlot)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {d : ℕ} (lo : Letter → Fin R.letters)
  (slot0 : (a : Fin R.letters) → Fin (R.readerCount a))

/-- **The reading of the start marks reads one start at letters of one sort** (Lemma 14.34): the start of a label is
the slot read in the tuple at its mark, at every letter whose readers it indexes, and the slot `0` otherwise. -/
theorem marksReading_start_dualAt [R.PrincipalReaders] (h0 : ∀ a, (slot0 a : ℕ) = 0) (marks : List ((ℕ × ℕ) × ℕ))
    (y : List (Fin d))
    (vals : ℕ → R.Perms) (dualAt : Fin R.letters → Fin R.letters)
    (hsort : ∀ a, R.letterSort (dualAt a) = R.letterSort a) (lab : ℕ × ℕ) (a : Fin R.letters) :
    ((marksReading lo slot0 marks y vals).start lab (dualAt a) : ℕ) =
      (marksReading lo slot0 marks y vals).start lab a := by
  have hab : R.readerCount (dualAt a) = R.readerCount a := by
    simp only [R.readerCount_eq_slots, hsort]
  show (startSlot slot0 ((marks.lookup lab).bind fun v => y[v]?) (dualAt a) : ℕ) =
    startSlot slot0 ((marks.lookup lab).bind fun v => y[v]?) a
  generalize (marks.lookup lab).bind (fun v => y[v]?) = o
  cases o with
  | none => simp only [startSlot, h0]
  | some t =>
    by_cases ht : t.val < R.readerCount a
    · have hb : t.val < R.readerCount (dualAt a) := hab ▸ ht
      simp only [startSlot, ht, hb, dite_true]
    · have hb : ¬ t.val < R.readerCount (dualAt a) := hab ▸ ht
      simp only [startSlot, ht, hb, dite_false, h0]

end SymPlGH.Record.Direct
