module

public import SymPlGH.Even.Direct.Cut.CutRunTyping
public import SymPlGH.Even.Direct.Replay.ReplaySegments

/-!
# A member typing a port of one undecorated letter

Lemma 14.37 read on sorts.

A port of one letter of a program without decoration nodes is typed at a member exactly when the member puts the letter
at the lift one of the port (`typesPort_iff_putsAtLift`): the member carries the start sort of the letter to the sort
of its typed letter at the lift one (`sort_one_of_typesPort`), the premise `hone` of the elimination of the entries.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {loT : Letter → Fin RT.letters}

/-- **A member typing a port of one undecorated letter carries the start sort of the letter to its sort at the lift
one** Lemma 14.37. -/
theorem sort_one_of_typesPort (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H) {P : DecoProgram} (hP : P.Plain)
    (hsortR : ∀ (l₁ l₂ : H) (a b : Fin R₀.letters) (v : H), RT.letterSort (T.lo l₁ a) = RT.letterSort (T.lo l₂ b) →
      RT.letterSort (T.lo (l₁ * v) a) = RT.letterSort (T.lo (l₂ * v) b))
    (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
    (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) :
    ∀ (j : ℕ) (b : Bool) (u : H) (t' : DecoLetter), decoWordAt P j b = [t'] →
      TypesPort T lo st tw P (j, b) u →
        RT.letterSort (T.lo ((st t'.2.1).1 * u⁻¹) (st t'.2.1).2) = RT.letterSort (T.lo 1 (lo t'.1)) := by
  intro j b u t' hw h
  rw [← one_mul u] at h
  have h0 := (CutGraph.typesPort_iff_putsAtLift (tl := tl) (loT := loT) st tw hsortR hlo hdual hsd hmate P j b 1 u).mp h 0
    (by rw [hw]; simp)
  have hdec : t'.2.2 = [] := by
    have hm : t' ∈ decoWordAt P j b := by rw [hw]; exact List.mem_singleton_self _
    unfold decoWordAt at hm
    split at hm
    · exact ReplayDeco.decos_nil_of_plain hP j t' hm
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hm
      exact ReplayDeco.decos_nil_of_plain hP j s (List.mem_reverse.mp hs)
  simp only [hw, List.getElem_cons_zero, List.take_zero, List.map_nil, hdec, List.prod_nil, mul_one] at h0
  unfold CutGraph.PutsAtLift at h0
  simpa [wordPerm] using h0

end SymPlGH.Record.Direct
