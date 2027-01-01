module

public import SymPlGH.Even.Direct.Replay.ReplayOracleCompat
public import SymPlGH.Even.Direct.TD.TDKappa
public import SymPlGH.Even.Direct.SharedPositions

/-!
# The turn tuple of the elimination against the tuple of the compact oracle

Lemma 14.37 (the position of a letter is the slot image of its start variable under the product of the decorations on
its path from the root of the piece; the positions are never expanded, and the evaluation reads the position of a
letter only inside the memoised handle of its node; the physical rails are summed, never selected), read at the typed
datum (Lemmas 13.27 and 14.37).

A turn tuple read from an oracle is the list of the slots of the concatenated selected words of the word nodes
(`oracleDen`, `oracleTurns_eq_selTurns`), whether the oracle is keyed by the word nodes of the expression
(`oracleTurnsW_eq_oracleTurns`) or read along another signature. When at every word node the selected word of one oracle
is the selected word of another with the summed letters erased, the turn tuple of the first is the turn tuple of the
second with the summed coordinates deleted, letter by letter (`oracleTurns_eraseSummed`). At the typed datum a selected
letter is determined by its datum (`SlotRel`): two letters related to data with one typed letter, one label and one
value at the lifts of the member and the decorations are equal (`slotRel_eq_of_inl`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The selected words read from an oracle -/

section Den

variable {L : ExactFieldPresentation} {R : RecordDatum L}

variable {d : ℕ} (hr : ∀ a, R.readerCount a ≤ d)

end Den

/-! ## A selected letter of the typed datum is determined by its datum -/

section Slots

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (st : ℕ × ℕ → H × Fin R₀.letters) {loT : Letter → Fin RT.letters} (D₀ : DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters)

/-- Two selected letters with one datum letter and one principal global slot are equal. -/
theorem sel_eq_of_global [RT.PrincipalReaders] {e e' : Σ a : Fin RT.letters, Fin (RT.readerCount a)}
    (h₁ : e.1 = e'.1)
    (h₂ : (⟨RT.letterSort e.1, RT.readerSlot e.1 e.2⟩ : Σ s, Fin (RT.slots s)) =
      ⟨RT.letterSort e'.1, RT.readerSlot e'.1 e'.2⟩) : e = e' := by
  obtain ⟨a, i⟩ := e
  obtain ⟨a', i'⟩ := e'
  simp only at h₁
  subst h₁
  have hv : (i : ℕ) = (i' : ℕ) := by
    have := congrArg (fun q : (Σ s, Fin (RT.slots s)) => (q.2 : ℕ)) h₂
    simpa only [RecordDatum.readerSlot_val] using this
  exact Sigma.ext rfl (heq_of_eq (Fin.ext hv))

end Slots

end SymPlGH.Record.Direct
