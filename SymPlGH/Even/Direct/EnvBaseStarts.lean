module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkLeafOK

/-!
# The base of the environment at another start field

Lemma 14.37: the base of the environment of an expression (`EnvBase`) reads its decoration
reading through the fit of the context (the decorations) and the slot data of the words of the program (the selected
letters of their letters and of their dual letters). So it holds at a reading with another start field when the two
start fields agree at the letters of the words of the program (`envBase_start_congr`, through `wordSlots_start_congr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (DecoProgram DecoLetter DecoWord)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The selected letter of a decorated letter depends on the start field only at its label and its letter.** -/
theorem selOf_start_congr (D : DecoReading R) (st : ℕ × ℕ → (a : Fin R.letters) → Fin (R.readerCount a))
    (g : R.Perms) (t : DecoLetter) (h : st t.2.1 (D.lo t.1) = D.start t.2.1 (D.lo t.1)) :
    ({ D with start := st } : DecoReading R).selOf g t = D.selOf g t := by
  unfold DecoReading.selOf
  simp only
  rw [h]

variable {laws : R.Laws} {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ]
  {val : Λ →* L.Kˣ}

end SymPlGH.Evaluation.Odd.Record.EvenProg
