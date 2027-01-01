module

public import SymPlGH.Even.Direct.Route.RouteTDTransportFamily

/-!
# The currents and the oracle table of the walk on the expansion `D⁺` (Section 14.10, proof of Lemma 14.23)

Two facts of the entry at a tuple that hold for any decorated program: the last current of every port word of the
typed decorated program lies in a list of currents that holds `0` and the names of the typed letters
(`lastCur_typed_mem`), and an oracle table that holds the oracle at every offset holds it at some offset of every
offset (`turns_of_turnsE`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters R n H} {lo : Letter → Fin n} {tl : Letter → H → Letter}

/-- **The last current of every port word of a typed decorated program is a current of the list**, when the list
holds `0` and the names of the typed letters. -/
theorem lastCur_typed_mem (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) {Gl : List ℕ} (h0 : 0 ∈ Gl)
    (htl : ∀ y l, (tl y l).1 ∈ Gl) (P : DecoProgram) :
    ∀ x, x < (typedDecoProgram T lo tl P).length → ∀ b,
      lastCur (pw (eraseDecorated (typedDecoProgram T lo tl P)) x b) ∈ Gl := by
  intro x _ b
  rcases List.mem_cons.mp (lastCur_pw_typedDecoProgram hmate hdual htl P x b) with h | h
  · rw [h]; exact h0
  · exact h

/-- **An oracle table holding the oracle at every offset holds it at some offset.** -/
theorem turns_of_turnsE {RT : RecordDatum L} (o : EvenProg.OTab RT) (Or : ℕ → DecoSel RT RT.Perms)
    (h : ∀ off, EvenProg.otAt o off = (Or off).tokens) : ∀ off, ∃ o', EvenProg.otAt o o' = (Or off).tokens :=
  fun off => ⟨off, h off⟩

end SymPlGH.Paper.Section14Record
