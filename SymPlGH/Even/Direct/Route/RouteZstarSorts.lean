module

public import SymPlGH.Even.Direct.Route.RouteZstarGate

/-!
# The sorts of the carried entries as lifts

Lemma 13.27: the stored list `L_{λ,μ}(g)` carries the sort `c` to the fixed sort `λ⁻¹μc`, so the sort of an output
variable is known without knowing `g`; and a key is kept when its sort action sends the start sorts to the prescribed
global reader sorts.

The list of a member carries the sort of the typed letter of `a` at the lift `l` to the sort of the typed letter of
`a` at `l` times the inverse of the twist of the member, whatever its slot permutation (`listHom_sort_letter`). So the
carried entries are at their sorts (`CarriedSortsL`) exactly when, at every entry, the start reader of the label of its
letter, moved by the twist of its member, has the sort of the typed letter of the variable at its offset
(`carriedSortsL_of_lifts`); at an entry whose member has twist one and whose start reader is the variable itself the
condition holds (`carriedSort_self`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)

omit [Fintype H] in
/-- **The list of a member carries the sort of a typed letter to the sort of the typed letter at the lift moved by
the inverse of its twist** (Section 14): the slot permutation keeps the sorts, the twist moves them. -/
theorem listHom_sort_letter (g : RT.Perms ⋊[actHom hτ.act hτ.mul] H) (l : H) (a : Fin R₀.letters)
    (x : Σ s, Fin (RT.slots s)) (hx : x.1 = RT.letterSort (T.lo l a)) :
    (listHom hτ.act hτ.mul g x).1 = RT.letterSort (T.lo (l * g.right⁻¹) a) := by
  obtain ⟨s, i⟩ := x
  change s = _ at hx
  subst hx
  rw [listHom_apply, Equiv.Perm.mul_apply]
  change (τ g.right ⟨RT.letterSort (T.lo l a), i⟩).1 = _
  rw [hτ.sortMap_spec, ← inv_inv g.right, hτ.sortMap_letterSort g.right⁻¹⁻¹ l a
    (Fin.cast (RT.readerCount_eq_slots _).symm i), inv_inv]

variable (P : DecoProgram) (st : ℕ × ℕ → H × Fin R₀.letters) (X : CompressedExpansion R₀.signature)
  (ws : WordProgram) (c : CExpr R₀.signature)

omit [Fintype H] in
/-- **The carried entries are at their sorts when the start readers, moved by the twists of the members, have the
sorts of the variables at their offsets** (Section 14). -/
theorem carriedSortsL_of_lifts (es : List (AccTerm × (ℕ × ℕ × Bool) × ℕ))
    (ev : AccTerm → RT.Perms ⋊[actHom hτ.act hτ.mul] H)
    (h : ∀ e ∈ es, ∀ a₀ π, (CExpr.liftOffsets T X ws c)[e.2.2]? = some (some a₀, π) →
      ∀ t', (decoWordAt P e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some t' →
        RT.letterSort (T.lo ((st t'.2.1).1 * (ev e.1).right⁻¹) (st t'.2.1).2) = RT.letterSort (T.lo π a₀)) :
    CarriedSortsL T hτ P st X c ws es ev := by
  intro e he a₀ π ho t' ht' x hx
  rw [listHom_sort_letter T hτ (ev e.1) _ _ x hx]
  exact h e he a₀ π ho t' ht'

end SymPlGH.Record.Direct
