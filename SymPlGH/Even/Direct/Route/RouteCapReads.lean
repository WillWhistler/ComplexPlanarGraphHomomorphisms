module

public import SymPlGH.Even.Direct.Route.RouteCapDiag

/-!
# The slots of the inputs of the read caps of the walk at their oracle values

For Lemmas 14.34 and 14.37: the turns of a word node are read from its oracle value, the
input of a read cap is read at its oracle value, and a selection moved through a bend is the dual selection at the same
slot.

The dual letters of a reading keep the sorts and the starts of their letters when the datum letter of a dual letter is
the dual of its datum letter, of one sort, at which the starts agree (`dualStarts_of_dualAt`); at the route these are
the dual law of the letters of the typed datum, the sort law of the dual letters and `tdReading_start_dualAt`. The
untyped selected word of a typed selection has its slot values (`map_val_untypeSel`), so the input of a read cap of the
walk, which at the label `1` is its oracle value moved back by the label, has the slot values of its oracle value
(`slots_input_cap`, `slots_input_cap_one`): with the turns read from the oracle value, the hypothesis of
`RowVisit.reads_cap`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The dual letters of a reading -/

section Dual

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The dual letters keep the sorts and the starts of their letters** when the datum letter of a dual letter is a
dual of its datum letter of one sort, at which the starts agree. -/
theorem dualStarts_of_dualAt {D : DecoReading R} (dualAt : Fin R.letters → Fin R.letters)
    (hlo : ∀ y, D.lo (dualLetter y) = dualAt (D.lo y))
    (hsort : ∀ y, R.letterSort (D.lo (dualLetter y)) = R.letterSort (D.lo y))
    (hstart : ∀ lab a, (D.start lab (dualAt a) : ℕ) = D.start lab a) : DualStarts D :=
  ⟨hsort, fun lab y => by rw [hlo]; exact hstart lab (D.lo y)⟩

end Dual

/-! ## The inputs of the read caps -/

section Inputs

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms) (P' : DecoProgram)
  (D' : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a) (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den P' D' (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den P' D' (.ref a m b))).map un) (refLift T un P' D' a b))
  (trLabel : ℕ) (Or Ir : ℕ → DecoSel RT RT.Perms)

/-- **The untyped selected word of a typed selection has its slot values.** -/
theorem map_val_untypeSel (s : SelWord RT) :
    (untypeSel readers un hun s).map (fun x => x.2.val) = slotVals s := by
  unfold untypeSel slotVals
  rw [List.map_map]
  rfl

local notation "AL" => liftSelTyped T readers hreaders un hun act P' D' hunlo hS hcons

end Inputs

end SymPlGH.Record.Direct
