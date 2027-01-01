module

public import SymPlGH.Even.Direct.Route.RouteOkvP

/-!
# The test of the read table at the slots of the last letter of a transport

Lemma 14.36, at the lifts of the letters (Sections 13 and 14). The test of the read
table at a transport (`okvProgram`) reads the slot of the letter of the last current of the source port word at the lift of
the frame. Read at a slot of any number `m` of slots equal to the number of readers of that letter, the test is the
test at the reached columns of the read table at the slot of the letter typed at the right lift moved back by the
permutation of the letter (`OkvLast`, `okvP_run_last`); after the rest of the port word this is the lift of the letter
from the left lift of the word (`okvLast_word`), the form of the transport rows.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open PlanarCounting.Statement (ExactFieldPresentation)

section Last

variable {L : ExactFieldPresentation} {RT R₀ : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  {E : Type} (eE : BitEncoding E) (eH : BitEncoding H) (nb nP : ℕ)
  (reachedT : H → Fin nb → Prop) (okT : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → Fin nb → Fin nP → Prop)
  (xP : Program (E × ℕ) (Option (Fin R₀.letters)) (prodBitEncoding eE NB)
    (optionBitEncoding (finBitEncoding R₀.letters)))

/-- **The read table at a slot of the last letter `xl` at the right lift `ρ`**: the slot `a`, of any range, is a slot
of `xl`, and the read table at that slot of `xl` typed at `ρ` moved back by the permutation of `xl` passes at the
column and the value. -/
def OkvLast (xl : Fin R₀.letters) (ρ : H) {m : ℕ} (col : Fin nb) (a : Fin m) (b : Fin nP) : Prop :=
  ∃ h : a.val < readers xl, okT ⟨T.lo ((T.σ xl)⁻¹ * ρ) xl, finCongr (hreaders _ _).symm ⟨a.val, h⟩⟩ col b

open Classical in
/-- **The test of the read table at the slots of the last letter** (Lemma 14.36): at a token whose last current has
the letter `xl`, read at `m` slots, `m` the number of readers of `xl`, the test passes exactly when the column and the
value are in range, the column is reached at the right lift and the read table at the slot of the last letter passes
(`OkvLast`). -/
theorem okvP_run_last {xl : Fin R₀.letters} {m : ℕ} (hm : m = readers xl) (e : E) (t off : ℕ) (ρ σ : H)
    (col a b : ℕ) (hx : xP.run (e, t) = some xl) :
    (okvProgram T readers hreaders eE eH nb nP reachedT okT xP).run (e, ((t, off, ρ, σ), (col, a, b))) =
      decide (∃ (hc : col < nb) (hb : b < nP), reachedT ρ ⟨col, hc⟩ ∧ ∃ h : a < m,
        OkvLast T readers hreaders nb nP okT xl ρ ⟨col, hc⟩ ⟨a, h⟩ ⟨b, hb⟩) := by
  rw [okvP_run T readers hreaders eE eH nb nP reachedT okT xP e t off ρ σ col a b hx, decide_eq_decide]
  subst hm
  constructor
  · rintro ⟨hc, hb, hR, ha, hok⟩
    exact ⟨hc, hb, hR, ha, by unfold OkvLast; exact ⟨ha, hok⟩⟩
  · rintro ⟨hc, hb, hR, _, h⟩
    unfold OkvLast at h
    obtain ⟨ha, hok⟩ := h
    exact ⟨hc, hb, hR, ha, hok⟩

omit [Fintype H] in
/-- **The read table at the last letter after the rest of the port word** (the form of the transport rows): when the
source port word `w` is `Y₀` followed by the current `N₀`, the lift of the letter of `N₀` is the lift after `Y₀` from
the left lift of `w`. -/
theorem okvLast_word (lo : (ℕ × Bool) → Fin R₀.letters) {w Y₀ : Word} {N₀ : ℕ} (hw : w = Y₀ ++ [(N₀, false)])
    (ρ : H) {m : ℕ} (col : Fin nb) (a : Fin m) (b : Fin nP) :
    OkvLast T readers hreaders nb nP okT (lo (N₀, false)) ρ col a b ↔
      ∃ h : a.val < readers (lo (N₀, false)),
        okT ⟨T.lo (wordPerm T.σ (Y₀.map lo) * leftLift T.σ (w.map lo) ρ) (lo (N₀, false)),
          finCongr (hreaders _ _).symm ⟨a.val, h⟩⟩ col b := by
  rw [OkvLast, hw, List.map_append, List.map_singleton, lift_lastCur]

end Last

end SymPlGH.Record.Direct
