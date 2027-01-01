module

public import SymPlGH.Even.Direct.Route.RouteRetypeRefs

/-!
# The handle at the lifts of the nodes at the blocks of the walk

Lemma 14.37, read in the labelled frame of Lemma 14.24.

A term retyped token by token from a left lift has no stale token at that lift (`staleRef_retypeRef_self`): its
explicit words are typed at their lifts, its references to typed copies read the copies at the lifts of their ports,
and its retyped parts keep their untyped letters. So the input moved in the relifting algebra, which retypes at the lift
of the move, is never retyped again by the handle at the lifts of the nodes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## A retyped term is not stale at its lift -/

section Relift

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (un : Fin RT.letters → Fin R₀.letters) (hun : ∀ x, RT.readerCount x = readers (un x))
  (act : H → RT.Perms → RT.Perms) (PT : DecoProgram) (DT : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (lo : Letter → Fin R₀.letters) (P : DecoProgram)
  (hrtD : ∀ (l : H) (σ : DecoSel RT RT.Perms), EvenProg.NoDupRef σ →
    untypeSel readers un hun (DecoSel.den PT DT (retypeRef T readers hreaders un hun act PT DT lo P l σ)) =
      untypeSel readers un hun (DecoSel.den PT DT σ))

include hunlo hrtD in
/-- **A term retyped from a lift has no stale token there** (Lemma 14.24): every explicit word is typed
at its lifts, every reference to a typed copy reads the copy at the lift of its port, and the retyped first part of a
concatenation keeps its untyped letters, so the second part is read from the same lift. -/
theorem staleRef_retypeRef_self : ∀ (l : H) (σ : DecoSel RT RT.Perms), EvenProg.NoDupRef σ →
    staleRef T readers hreaders un hun PT DT lo P l (retypeRef T readers hreaders un hun act PT DT lo P l σ) = false
  | l, .lit s, _ => by
      unfold retypeRef staleRef
      rw [decide_eq_false_iff_not, not_not, untypeSel_selWord T readers hreaders un hun hunlo]
  | l, .ref a k b, _ => by
      unfold retypeRef
      by_cases ha : a = 0 ∨ PT.len a = 0
      · simp only [ha, ↓reduceIte]
        unfold staleRef
        rcases ha with ha | ha <;> simp [ha]
      · simp only [ha, ↓reduceIte]
        unfold staleRef
        simp [addrLift_typedAddr, typedAddr_div]
  | l, .cat x y, h => by
      unfold retypeRef staleRef
      have e : selPerm T un (DecoSel.den PT DT (retypeRef T readers hreaders un hun act PT DT lo P l x)) =
          selPerm T un (DecoSel.den PT DT x) := by
        rw [selPerm_eq_letters T readers un hun, hrtD l x h.1, ← selPerm_eq_letters T readers un hun]
      rw [staleRef_retypeRef_self l x h.1, Bool.false_or, e]
      exact staleRef_retypeRef_self _ y h.2
  | _, .dupRef _ _ _ _, h => h.elim

end Relift

end SymPlGH.Record.Direct
