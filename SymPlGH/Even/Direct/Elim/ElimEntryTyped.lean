module

public import SymPlGH.Even.Direct.Elim.ElimEntrySorts
public import SymPlGH.Even.Direct.TD.TDCarriedTyping

/-!
# Typed carried entries at the sorts of their variables

Lemmas 13.27 and 14.37, read at the typed datum (Lemma 13.25), on the carried positions of the
recipes of Lemmas 14.34, 14.36 and 14.37.

A carried entry with its lift is typed at the typed datum (`EntryTyped`) when its lift is the running lift, from a lift
`l0`, of the letters before it in its word, and `l0` times the twist of its member types its port. When its word is one
letter, its lift is `l0` itself, so its member carries the start sort of its letter to the sort of the letter at its
lift (`sort_of_typesPort_one`). An entry whose variable reads, at its lift, a typed letter of that sort is then at the
sort of its variable (`entSortAt_of_entryTyped`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

section Typed

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {tl : Letter → H → Letter} {loT : Letter → Fin RT.letters} {A : H → Matrix RT.Reg RT.Reg L.K}
  {act : H → RT.Perms → RT.Perms} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} {hτ : SlotTwist T A act R₀.readerCount hreaders τ}
  {pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H} {D₀ : DecoReading R₀}
  {untyped : Fin RT.letters → Fin R₀.letters} {hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a}
  {P : DecoProgram} {κ : ℕ → H} {st : ℕ × ℕ → H × Fin R₀.letters}

variable (hsortR : ∀ (l₁ l₂ : H) (a b : Fin R₀.letters) (v : H), RT.letterSort (T.lo l₁ a) = RT.letterSort (T.lo l₂ b) →
    RT.letterSort (T.lo (l₁ * v) a) = RT.letterSort (T.lo (l₂ * v) b))
  (hone : ∀ (j : ℕ) (b : Bool) (u : H) (t' : DecoLetter), decoWordAt P j b = [t'] →
    TypesPort T X.letterOf st (fun h => (pv h).right) P (j, b) u →
      RT.letterSort (T.lo ((st t'.2.1).1 * u⁻¹) (st t'.2.1).2) = RT.letterSort (T.lo 1 (X.letterOf t'.1)))

include hsortR hone in
/-- **A typed entry is at the sort of its variable** (Lemmas 13.27 and 14.37): when its member has, read at the leaves
of the occurrences at `ρ` and the frames at `ν`, the twist of its member at the typed datum, its word of one letter is
read at its first letter, and its variable reads, at its lift, a typed letter of the sort of the letter at the lift of
the entry. -/
theorem entSortAt_of_entryTyped {ev : AccTerm → RT.Perms ⋊[actHom hτ.act hτ.mul] H} {c : CExpr R₀.signature}
    {ρ : H} {ν : ℕ → H} {p : (AccTerm × (ℕ × ℕ × Bool) × ℕ) × H}
    (hT : EntryTyped T X.letterOf tl loT hτ pv D₀ untyped hcount P κ st ev p)
    (hev : (ev p.1.1).right = p.1.1.eval (leafTwAt T X ws c ρ) ν)
    (hidx : ∀ t' : DecoLetter, decoWordAt P p.1.2.1.1 p.1.2.1.2.2 = [t'] → p.1.2.1.2.1 = 0)
    (hlift : ∀ t' : DecoLetter, decoWordAt P p.1.2.1.1 p.1.2.1.2.2 = [t'] → ∀ (a : Fin R₀.letters) (l : H),
      (varLifts T X ws c ρ)[p.1.2.2]? = some (some a, l) →
        RT.letterSort (T.lo l a) = RT.letterSort (T.lo p.2 (X.letterOf t'.1))) :
    EntSortAt T X ws st P ν c ρ p.1 := by
  intro a l hl t' ht'
  obtain ⟨l0, hp2, hTP⟩ := hT
  have hp : p.2 = l0 := by
    rw [hp2, hidx t' ht']
    rfl
  have h := sort_of_typesPort_one hsortR hone ht' l0 _ hTP
  rw [hev] at h
  rw [h, hlift t' ht' a l hl, hp]

end Typed

end SymPlGH.Record.Direct
