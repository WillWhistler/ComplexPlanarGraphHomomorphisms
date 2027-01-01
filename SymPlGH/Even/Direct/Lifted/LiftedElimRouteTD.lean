module

public import SymPlGH.Even.Direct.Lifted.LiftedElimMoveTD

/-!
# The lifts of the ports at the typed datum

Lemma 14.34: at the typed datum the lift after a word of letters is the lift moved on the
left by the permutation of the word (`after_tdMemberReading`). With the ports read from the left lifts of their words,
the runs of a port ending at a lift `lam` end at `lam`, which is the left lift of the other end of the ribbon read as
a port ending at its own right lift (`portLiftsL_td`), when the output permutations are those of the words and the
runs have the letters of the ports.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

section PortLiftsTD

variable {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  {DT : DecoReading RT} (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)

/-- **The lift after a word at the typed datum** is the lift moved on the left by the permutation of the word. -/
theorem after_tdMemberReading : ∀ (l : H) (w : List (Fin R₀.letters)),
    ((tdMemberReading T lo tl hreaders DT hτ.act hτ.mul pv).after l w : H) = wordPerm T.σ w * l
  | _, [] => by simp only [wordPerm_nil, one_mul]; rfl
  | l, a :: w => by
      show ((tdMemberReading T lo tl hreaders DT hτ.act hτ.mul pv).after (T.σ a * l) w : H) = _
      rw [after_tdMemberReading (T.σ a * l) w, wordPerm_cons, mul_assoc]

variable {outP : CExpr R₀.signature → H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {P : DecoProgram} {segs : ℕ → List (ℕ × Bool)} {addr : ℕ → ℕ}

/-- **The lifts of the two ends of a ribbon at the typed datum** (`PortLiftsL`): the ports read from the left lifts
of their words, when the output permutations are those of the words, the runs have the letters of the ports under the
decorated reading `D₀`, and the letters of the typed reading lie over those of `D₀`. -/
theorem portLiftsL_td (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c)) {D₀ : DecoReading R₀}
    (hD₀ : D₀.lo = lo) (HL₀ : RunLetters X ws P D₀ segs addr) :
    PortLiftsL P (tdMemberReading T lo tl hreaders DT hτ.act hτ.mul pv) outP
      (fun (lam : H) (q : ℕ × Bool) => (permLift (portPermL outP addr q) lam : H)) segs addr := by
  intro lam q ms hl
  have e := HL₀ q (ms.map fun _ => (1 : R₀.Perms)) (by simpa using hl)
  rw [← den_decoMemberReading, MemberReading.den_runSel_reading, letters_readTagged_deco, runTags_map] at e
  have ht : (tdMemberReading T lo tl hreaders DT hτ.act hτ.mul pv).termLetters P (runSel segs q ms) =
      (portWordAt ws (portAt addr q)).map X.letterOf := by
    rw [MemberReading.termLetters_runSel, ← e]
    simp only [MemberReading.tagLetters, List.map_map, Function.comp_def, hD₀]
    rfl
  show ((tdMemberReading T lo tl hreaders DT hτ.act hτ.mul pv).after (permLift (portPermL outP addr q) lam : H)
    ((tdMemberReading T lo tl hreaders DT hτ.act hτ.mul pv).termLetters P (runSel segs q ms)) : H) =
      permLift (portPermL outP addr (q.1, !q.2)) (portPermL outP addr (q.1, !q.2) * lam)
  rw [after_tdMemberReading hτ pv, ht, ← portPermL_eq addr hout]
  simp only [permLift, mul_inv_cancel_left, inv_mul_cancel_left]
  rfl

end PortLiftsTD

end SymPlGH.Record.Direct
